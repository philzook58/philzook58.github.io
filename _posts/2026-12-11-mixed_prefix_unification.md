---
title: Unification Under Mixed Prefix with Ordered Rigid and Meta Vars
date : 2026-12-11
---

It is a fairly ubiquitous phenomenon that you have unification variables with stuff they are allowed to contain and stuff they aren't. These constraints often come from scoping, which in turn is reflected in the notion of context. Variables should not solve to stuff they can't even talk about.

The canonical example of this situation is a generalized unification problem under mixed prefix.

An ordinary unification problem is a theorem proving method for problems of the form `exists x y z ..., t1 = t2 /\ t3 = t4 /\ t5 = t6 ...` A single existential and a conjunction of equalities of terms that may contain those existential variables. This formula considered as a goal can be proven by finding instantiations of the `x,y,z` and the basic syntactic method of doing so is unification.

One natural generalization of this is `forall a b, exists x y z, forall  p q, exists  l m, ..., t1 = t2 /\ t3 = t4 /\ t5 = t6 ...` allowing a mixed prefix. The solution for the existential variable `x y z` maybe refer to `a b` but not to `p q` because `p q` are not in scope for them.

An alternative route is to "skolemize" (herbrandize? raise? whatever I am being vague and intuitive and confused here) such a formula by pulling the quantifiers through each other in order to put it into some kind of normal form. This can be a useful idea <https://www.philipzucker.com/harrop-checkpoint/> , but I'm inclined to consider the concept of variables being allowed to refer to other variables as a primitive concept.

# Ordinary Unification

Ordinary unification takes a system of equations between terms with variables in them and tries to find a solution to the variables in a straightforward way.

I like it in the loopy eager substitution form rather than lazy recursive form. I consider it the most clearly correct and extensible. <https://www.philipzucker.com/unify/>

```python
from dataclasses import dataclass

@dataclass
class App:
    f : str
    args : list[Term]

@dataclass
class Var:
    name : str

type Term = App | Var
type Subst = dict[str, Term] # map from variables to terms

def subst(t : Term, subst : Subst) -> Term:
    def worker(t):
        match t:
            case App(f, args):
                return App(f, [worker(arg) for arg in args])
            case Var(n):
                return subst.get(n, t)
            case _:
                raise ValueError(f"Unexpected term: {t}")
    return worker(t)

def occurs(t : App, name : str) -> bool:
    match t:
        case App(_, args):
            return any(occurs(arg, name) for arg in args)
        case Var(n):
            return n == name
        case _:
            raise ValueError(f"Unexpected term: {t}")

def unify(eqs: list[tuple[Term, Term]]) -> Subst | None:
    todo = eqs.copy()
    s : Subst = {}
    while todo:
        lhs, rhs = todo.pop()
        if lhs == rhs:
            continue
        match lhs, rhs:
            case (Var(n), t) | (t, Var(n)):
                if occurs(t, n):
                    return None
                # eagerly apply the substitution everywhere. You can do this lazily if you like. It's more efficient that way
                # and /or use triangular instead of normalized subst that need a fixed point loop
                s1 = {n: t}
                s = {k: subst(v, s1) for k, v in s.items()}
                s[n] = t
                todo = [(subst(l, s1), subst(r, s1)) for l, r in todo]
            case App(f, args), App(g, args1):
                if f != g or len(args) != len(args1):
                    return None
                todo.extend(zip(args, args1))
            case _:
                raise ValueError(f"Unexpected term pair: {lhs}, {rhs}")
    return s


assert unify([(App("f", []), App("g", []))]) is None
assert unify([(App("f", [Var("x")]), App("f", [Var("y")]))]) == {"x" : Var("y")}

```

# Unify Under Mixed Prefix

I am tempted to immediately go into some philosophical rant about contexts, but it is kind of a distraction. We can immediately implement unification under mixed prefix by modifying the routine and concepts above.

The word "variable" is very nonspecific. There are many very different kinds of variables. Variable mostly only implies some kind of renaming invariance. Here I want at least two kinds of variables, one associated with rigidness (`forall` goals) and one with flexiness (`exists` goals). The whole point of unification is we are trying to solve for the flexy vars.

We need to pass into to `unify` a context (a list of rigid and flex vars) that says the ordering on variables. Later variables (higher index variables) may refer to earlier ones. In a context `[a,?x]` we could have a substitution `?x := a` but in `[?x, a]` we cannot since `?x` cannot refer to `a`.

It's interesting that the occurs check can kind of be folded into the scope checker by using a strict prefix of the context. If a term has any variables that don't appear in the context, we have decided to say it isn't allowed.

`?x, ?y |- ?x = f(?y)` does not have a solution if we are not allowed to flip `?x` and `?y` in the context.
The `scope_strengthen` thing was surprise to me. You can push a meta variable to the front and you are removing the ability for that meta to contain rigid vars. That is allowed. So you need to track the new context and return it, because it is part of the solution.

```python
from dataclasses import dataclass

@dataclass
class App:
    f : str
    args : list[Term]

@dataclass(frozen=True)
class MetaVar: # Alt names: FlexVar, ExistsVar, EVar, UnifVar
    name : str

@dataclass(frozen=True)
class RigidVar: # Alt names: ObjVar, ForAllVar, AVar
    name : str

type Var = MetaVar | RigidVar
type Term = App | Var


def subst(t : Term, subst : dict[str, Term]) -> Term:
    def worker(t):
        match t:
            case App(f, args):
                return App(f, [worker(arg) for arg in args])
            case RigidVar(_):
                return t
            case MetaVar(n):
                return subst.get(n, t)
            case _:
                raise ValueError(f"Unexpected term: {t}")
    return worker(t)

def wellscoped(ctx : list[Var], t : Term) -> bool:
    match t:
        case App(_, args):
            return all(wellscoped(ctx, arg) for arg in args)
        case MetaVar(_) | RigidVar(_):
            return t in ctx
        case _:
            raise ValueError(f"Unexpected term: {t}")

def strengthen(ctx: list[Var], x: MetaVar, t: Term) -> bool:
    # strengthen? weaken? Depends what you mean.
    # permute around variables so that it's possible to set x := t
    # In doing so, some metavars may lose capability 
    # ?x := f(?y), [x,a,y] -> [y,x,a]. Now y can't refer to a
    match t:
        case App(_, args):
            return all(strengthen(ctx, x, arg) for arg in args)
        case RigidVar():
            return ctx.index(t) < ctx.index(x)
        case MetaVar():
            if t == x:
                return False
            if ctx.index(t) > ctx.index(x):
                # shuffle t to be right before x in scope. That's a minimal change to maintain well-scopedness
                # We're mutating ctx which is maybe goofy.
                ctx.remove(t)
                ctx.insert(ctx.index(x), t)
            return True
        case _:
            raise ValueError(t)

def unify(ctx : list[Var], eqs: list[tuple[Term, Term]]) -> tuple[list[Var], dict[str, Term]] | None:
    assert len(set(ctx)) ==  len(ctx) # no duplicate variables in context
    todo = eqs.copy()
    ctx = ctx.copy()
    s = {}
    while todo:
        lhs, rhs = todo.pop()
        if lhs == rhs:
            continue
        match lhs, rhs:
            case MetaVar(_), MetaVar(_):
                if ctx.index(lhs) < ctx.index(rhs):
                    # swap to make lhs the deeper variable (higher index)
                    lhs, rhs = rhs, lhs
            case _, MetaVar(): # orient
                lhs, rhs = rhs, lhs
        match lhs:
            case MetaVar(n):
                if not strengthen(ctx, lhs, rhs):
                    return None
                assert wellscoped(ctx[:ctx.index(lhs)], rhs) # index will raise as it should if can't find lhs
                s1 = {n: rhs}
                s = {k: subst(v, s1) for k, v in s.items()}
                ctx.remove(lhs)
                s[n] = rhs
                todo = [(subst(l, s1), subst(r, s1)) for l, r in todo]
            case RigidVar(_): # can't be solved. 
                return None
            case App(f, args):
                match rhs:
                    case App(f1, args1):
                        if f != f1 or len(args) != len(args1):
                            return None
                        todo.extend(zip(args, args1))
                    case MetaVar(_) | RigidVar(_):
                        return None
                    case _:
                        raise ValueError(f"Unexpected term pair: {lhs}, {rhs}")
            case _:
                raise ValueError(f"Unexpected term pair: {lhs}, {rhs}")
    return ctx, s # return ctx ?    s : newctx -> origctx

f = lambda x: App("f", [x])
x,y,z = MetaVar("x"), MetaVar("y"), MetaVar("z")
a,b,c = RigidVar("a"), RigidVar("b"), RigidVar("c")

assert unify([], [(App("f", []), App("g", []))]) is None
#assert unify([MetaVar("x"), MetaVar("y")], [(App("f", [MetaVar("x")]), App("f", [VMetaar("y")]))]) == {"x" : Var("y")}
assert unify([x, y], [(f(x), f(y))]) == ([x], {"y": x})
assert unify([y, x], [(f(x), f(y))]) == ([y], {"x": y})
assert unify([x,y], [(f(x), y)]) == ([x], {"y": f(x)})
assert unify([y,x], [(f(x), y)]) == ([x], {"y" : f(x)}) # strict ordered unification

# Orientation
assert unify([x, y], [(x, y)]) == ([x], {"y": x})
assert unify([x, y], [(y, x)]) == ([x], {"y": x})

# Scope
assert unify([a, x], [(x, a)]) == ([a], {"x": a})
assert unify([x, a], [(x, a)]) is None
assert unify([x, y], [(x, f(y))]) == ([y], {"x" : f(y)})
assert unify([x, y], [(y, f(x))]) == ([x], {"y": f(x)})

# Occurs check
assert unify([x], [(x, f(x))]) is None

# Rigid variables
assert unify([a, b], [(a, b)]) is None
assert unify([a], [(a, a)]) == ([a], {})

# Substitution into pending equations
assert unify([a, x, y], [(y, f(x)), (x, a)]) == ([a], {
    "x": a, "y": f(a)
})

# Substitution into accumulated substitution
assert unify([a, x, y], [(x, a), (y, f(x))]) == ([a], {
    "x": a, "y": f(a)
})

assert unify([a, x, b, y], [(y, a), (x, f(y))])  == ([a, b], {'y': a, 'x': f(a)})
assert unify([a, x, b, y], [(x, f(y)), (y, a)])  ==  ([a, b], {'y': a, 'x': f(a)})
```

# Bits and Bobbles

It's interesting to be so strict on the variable ordering, but maybe it's wrong. Maybe I need to have a permutation / exchange move of the context within a block.

This is all reminiscent of substructural logic <https://en.wikipedia.org/wiki/Substructural_logic> in that we're really caring about permutations of the context. It's not a set.

There are a number of struct of array datatype shufflings that make me feel a little different to represent the dependncy data of the variables aka the context.

```python
type Ctx = list[list[str]] # even blocks are rigid, odd blocks are meta. I guess you could have a bool flag for flipping that?
type Ctx = list[set[str]] # allow intrinsic unsorted-ness inside blocks
class Block:
    rigids : set[str]
    metas : list[str]
type Ctx = list[Block]
type Ctx = list[tuple[set[str], set[str]]] # each layer is a forall, exists pair
```

<https://arxiv.org/abs/1306.6032> complete and easy bidirectional typing for polymorphism
It _was_ pretty natural to return a context.

<https://github.com/adamgundry/type-inference>
<https://adam.gundry.co.uk/pub/type-inference-in-context/>
<https://www.cambridge.org/core/journals/journal-of-functional-programming/article/firstorder-unification-by-structural-recursion/91476025EE07F5E0F81F8F61A0C06C3B>
<https://www.cambridge.org/core/journals/journal-of-functional-programming/article/semantics-of-pattern-unification/0264A92FC18B51C440CF6D9E9D69AD6C>

<https://cstheory.stackexchange.com/questions/57126/modern-presentation-of-first-order-unification-under-a-mixed-prefix>

Miller and Nadathur book chapter 4.4

<https://www.lix.polytechnique.fr/~dale/papers/jsc92.pdf> Unification Under a Mixed Prefix DALE MILLER

What about treating rigidvars as basically constants and just pruning ill scoped solutions at the very end using `wellscoped`? You can also hack in using the occurs check by adding metavars as parameters to object vars and treating the object vars as symbols.

I mean that sounds super simple so I should've done that first? But you also want it to prune the capabilities as necessary. So the well scoping check of a subsitution should emit a new context or mutate the allowed rigids somehow.

Some references call "strengthening" = pruning.
Cody said it's weakening. It's kind of exchange-y also.

`?x : [a,b,c |- T]` The rigids a variable is allowed to have is part of it's type? `?x = wk_a(?x1)` is the move we're making when ?x loses the ability to talk about `a`? This is contextual type theory stuff? Pientka

Hmm. `[a,b,c]` is type like in the sense it tells you that `?x : Tms({a,b,c})` the set of terms with those rigids. If you explicitly depende typify the thing, you could push all meta to the right `Gamma; M |- ` 

```python
class MetaVar:
    name : str
    rigids : set[RigidVar]
```

Levels. All variables get intger levels and metavars can only be solved to lower levels.

```python
class RigidVar:
    name : str
    level : int
class MetaVar:
    name : str
    level : int
```

# LetVars and Context ~ Substitution

Another kind of variable I've been thinking about lately is letvars. These are variables that are basically let bound, so you know exactly what they are. I do think we don't pay enough attention to `let` and definitions. They are more interesting, prettier, and better behaved than lambda. Lambda sucks ass.

Unification can kind of be thought of as converting metavars into letvars. The output context has a triangular substitution in it in the form of nested let bindings and it let's you be lazy / do very local moves.

Letvar is kind of a frozen substitution. I mean so is a `let`. It kind of reminds me of explicit subsitution calculi that manipulate some operator / term that looks like `t[x := s]`
I'm inclined to say that a letvar isn't just a "variable" that so happens to be let bound, but instead that being letty is part of what the variable is.

```python
@dataclass
class App:
    f : str
    args : list[Term]

@dataclass
class MetaVar:
    name : str

@dataclass
class RigidVar:
    name : str

@dataclass
class LetVar:
    name : str
    e : Term

type Var = MetaVar | RigidVar | LetVar
type Term = App | Var
type Ctx = list[Var]

def norm(ctx : Ctx, t : Term) -> tuple[Ctx, Term]: ... # inline_subst.

def eq(ctx : Ctx, t : Term, s : Term):
    # do the triangular subsitution. You could do this in a lazier way without using norm.
    # It might be interesting to mutate ctx and t while you're doing this to find thinnings / normalize them
    # Like forcing the Let ought to be finding a thinning into a context and term without the letvar.
    return norm(ctx, t) == norm(ctx, s)
    # or
    match t,s:
        case App(f, args), App(f1, args1):
            if f != f1 or len(args) != len(args1):
                return False
            return all(eq(ctx, a, b) for a, b in zip(args, args1))
        case MetaVar(), MetaVar(): ...
# eq(ctx, t, s) -> tuple[Term, Term] # can mutate the terms via some inlining

# This is walking a subst in minikanren terminology?
def whnf(ctx : Ctx, t : Term) -> Term:
    match t:
        case App(_,_) | MetaVar(_) | RigidVar(_):
            return t
        case LetVar(n, e):
            return whnf(ctx, e)
        case _:
            raise ValueError(f"Unexpected term: {t}")

def unify() -> Ctx: # outputting a context is pretty interesting. Like 
    ...
    i = ctx.index(lhs)
    ctx[i] = LetVar(n, t) # This is the lazy version. Lets are kind of lazy subsitutions.


def unify(ctx : Ctx, eqs: list[tuple[Term, Term]]) -> Ctx:
    assert len(set(ctx)) ==  len(ctx) # no duplicate variables in context
    todo = eqs.copy()
    ctx = ctx.copy()
    s = {}
    while todo:
        lhs, rhs = todo.pop()
        if eq(ctx, lhs, rhs):
            continue
        match lhs, rhs:
            case MetaVar(_), MetaVar(_):
                if ctx.index(lhs) < ctx.index(rhs):
                    # swap to make lhs the deeper variable (higher index)
                    lhs, rhs = rhs, lhs
            case _, MetaVar(): # orient
                lhs, rhs = rhs, lhs
        match lhs:
            case MetaVar(n):
                if not wellscope(ctx[:ctx.index(lhs)], rhs): # index will raise as it should if can't find lhs
                    return None
                # Hmm. Actually as built we need to trarvse to eagerly convert MetaVar -> LetVar
                s1 = {n: rhs}
                s = {k: subst(v, s1) for k, v in s.items()}
                ctx.remove(lhs) # conceptually feels right.
                s[n] = rhs
                todo = [(subst(l, s1), subst(r, s1)) for l, r in todo]
            case RigidVar(_): # can't be solved. 
                return None
            case App(f, args):
                match rhs:
                    case App(f1, args1):
                        if f != f1 or len(args) != len(args1):
                            return None
                        todo.extend(zip(args, args1))
                    case MetaVar(_) | RigidVar(_):
                        return None
                    case _:
                        raise ValueError(f"Unexpected term pair: {lhs}, {rhs}")
            case _:
                raise ValueError(f"Unexpected term pair: {lhs}, {rhs}")
    return s # return ctx ?    s : newctx -> origctx
```

```python
class Ctx:
    ctx : list[MetaVar, RigidVar, LetVar]
    def __le__(self, other): # context refinement. equal but Meta -> Let
        return len(self.ctx) == len(other.ctx) and all(
            s == o or (isinstance(s, MetaVar) and isinstance(o, LetVar))
            for s, o in zip(self.ctx, other.ctx)
        )
        # or perhaps we also allow thinning of meta / rigid? Subsequence.
        # I guess the proof relevant le is list[tuple[str, Term] | None]


```

```python
# Could have Var inside term not contain the annotation data?
@dataclass
class App:
    f : str
    args : list[Term]

@dataclass
class Var:
    name : str

@dataclass
class MetaVar:
    name : str

@dataclass
class RigidVar:
    name : str

@dataclass
class LetVar:
    name : str
    e : Term

type CtxVar = MetaVar | RigidVar | LetVar
type Term = App | Var
type Ctx = list[CtxVar]

def lookup(ctx : Ctx, t : Term) -> App | CtxVar:
    match t:
        case App(_, _):
            return t
        case Var(n):
            for v in ctx:
                if isinstance(v, LetVar) and v.name == n:
                    return lookup(ctx, v.e)
            return t
    
```

```python
type CtxVar = MetaVar | RigidVar | LetVar
type Term = App | MetaVar | RigidVar # Metavar may be let bound though in the context. A different rearrangement
type Ctx = list[CtxVar]
```

I guess the main thing I'm fascinated by these days is the various structural concepts of term and context.

# Context should be part of the term

I now basically consider the naive Term datatype above to be kind of busted. A term like that has no meaning in the kind of semantics I like and you're forced into thinking in terms of pathetic meaningless syntax. You poor damned soul.

Terms should be bundled _always_ with a context/scope of what variables are available for use. They only appear unbundled as a temporary state of affairs for some internal implementation purposes.

There are a lot of different ways of bundling and unbundling the inputs and outputs of these routines. This is a ubiquitous phenomenon in programming. You can pass 10 args or pack them into a struct. Multiple structs might have repetitive parameters you should check are equal. It's all just data rearrangement.  But this data rearrangement can represent a pretty big conceptual leap. Which is why it's fun to noodle on these things.

- Consider `eqs` to be a forest term or substitution  <https://www.philipzucker.com/forest_term_proof_type/> <https://www.philipzucker.com/forest_terms3/>
- bundle `ctx` and `Term` together
- Bundle the susitution as part of the context using LetVars
- Return a substitution

```python
@dataclass
class App:
    f : str
    args : list[Term]

@dataclass
class Var:
    name : str

type PreTerm = App | Var

# The actual term is bundling preterms with context
class Term:
    ctx : list[str]
    preterm : PreTerm

```

```python
class App:
    f : 


type PreTerm = App | Var

@dataclass
class Term:
    ctx : list[Var]
    preterm : PreTerm
    def __post_init__(self):
        # check only variables in in Ctx

@dataclass
class Eq:
    ctx : list[Var]
    lhs : PreTerm
    rhs : PreTerm



def unify(eqs : list[Eq]): ...

# PreEquation
class Eq:
    lhs : PreTerm
    rhs : PreTerm

type PreProp = Eq | Exists | ForAll | And | Or
class Prop:
    ctx : list[Var]
    preprop : PreProp
# or just copy the ctx the whole way down
class Prop:
    ctx : list[Var]

class 


# if we will never move inside new contexts and all equations are under the same context, this is ok
def unify*ctx : list[Var], eqs : list[tuple[Term, Term]]
# or we could bundle multiple ts and context into forest term equation / substituion equation
def unify(ts : ForestEq):


```

In the query / goal / qeustion form, rigid vars are assocaited with forall and lambda, metavars are associated with exists, and LetVar are associated with let binders.
In the design dogma of concentrating on judgements, these notions of variable come prior to those binders and the binders are merely the internalization or reflection or reification of this judgemental structure. You can so choose to not have binders, but still have this structure.

The meaning of the judgement though if you are trying to interpret into a logic is exactly those binders.

The meaning of a patterncan be multiple things.
I think of it as a set `{t | exists x y z, t = pat(x,y,z)}` or `fun t => exists x,y,z, t = pat(x,y,z)` or maybe i think of the pattern as representing the set of solutions of the variables (the substitutions). The relationship of that odea to these previous ideas is akin to the relationship of an existential binder to a choice epsilon binder. `{x,y,z |  t = pat(x,y,z) }`  `{t, x,y,z | t = pat(x,y,z)}`  `fun t => {x,y,z |  t = pat(x,y,z)}`

# Very Strict Context Ordering

Something that surprised me implementing this is that it is a bit more elegant to be extremely strict about the ordering restrictions. Being very strict about the ordering is interesting. It is _not_ typically what is done in mixed prefix unification, where some shuffling is allowed inside the variables blocks. This is a slightly fancier thing, kind of binder AC.

But I didn't like some weird cases dependency on equation ordering.
Hmm.

chatgpt made the following suggestion blocked critical pairs unification rule `{x = t, x := s} --> {x := t, t = s}` could make progress even if everything is blocked. Is that enough?

```python
from dataclasses import dataclass

@dataclass
class App:
    f : str
    args : list[Term]

@dataclass(frozen=True)
class MetaVar: # Alt names: FlexVar, ForAllVar, AVar, UnifVar
    name : str

@dataclass(frozen=True)
class RigidVar: # Alt names: ObjVar, ExistsVar, EVar
    name : str

type Var = MetaVar | RigidVar
type Term = App | Var


def subst(t : Term, subst : dict[str, Term]) -> Term:
    def worker(t):
        match t:
            case App(f, args):
                return App(f, [worker(arg) for arg in args])
            case RigidVar(_):
                return t
            case MetaVar(n):
                return subst.get(n, t)
            case _:
                raise ValueError(f"Unexpected term: {t}")
    return worker(t)

def wellscoped(ctx : list[Var], t : Term) -> bool:
    match t:
        case App(_, args):
            return all(wellscoped(ctx, arg) for arg in args)
        case MetaVar(_) | RigidVar(_):
            return t in ctx
        case _:
            raise ValueError(f"Unexpected term: {t}")


def unify(ctx : list[Var], eqs: list[tuple[Term, Term]]) -> dict[str, Term] | None:
    assert len(set(ctx)) ==  len(ctx) # no duplicate variables in context
    todo = eqs.copy()
    ctx = ctx.copy()
    s = {}
    blocked = []
    while todo:
        lhs, rhs = todo.pop()
        if lhs == rhs:
            continue
        match lhs, rhs:
            case MetaVar(_), MetaVar(_):
                if ctx.index(lhs) < ctx.index(rhs):
                    # swap to make lhs the deeper variable (higher index)
                    lhs, rhs = rhs, lhs
            case _, MetaVar(): # orient
                lhs, rhs = rhs, lhs
        match lhs:
            case MetaVar(n):
                if not wellscoped(ctx[:ctx.index(lhs)], rhs): # index will raise as it should if can't find lhs
                    blocked.append((lhs, rhs))
                else:
                    s1 = {n: rhs}
                    s = {k: subst(v, s1) for k, v in s.items()}
                    ctx.remove(lhs) # conceptually feels right.
                    s[n] = rhs
                    todo.extend(blocked) # we made some proegress. Maybe we're unblocked
                    blocked = []
                    todo = [(subst(l, s1), subst(r, s1)) for l, r in todo]
            case RigidVar(_): # can't be solved. 
                return None
            case App(f, args):
                match rhs:
                    case App(f1, args1):
                        if f != f1 or len(args) != len(args1):
                            return None
                        todo.extend(zip(args, args1))
                    case MetaVar(_) | RigidVar(_):
                        return None
                    case _:
                        raise ValueError(f"Unexpected term pair: {lhs}, {rhs}")
            case _:
                raise ValueError(f"Unexpected term pair: {lhs}, {rhs}")
    if blocked:
        return None
    else:
        return s
    #return s # return ctx ?    s : newctx -> origctx

f = lambda x: App("f", [x])
x,y,z = MetaVar("x"), MetaVar("y"), MetaVar("z")
a,b,c = RigidVar("a"), RigidVar("b"), RigidVar("c")

assert unify([], [(App("f", []), App("g", []))]) is None
#assert unify([MetaVar("x"), MetaVar("y")], [(App("f", [MetaVar("x")]), App("f", [VMetaar("y")]))]) == {"x" : Var("y")}
assert unify([x, y], [(f(x), f(y))]) == {"y": x}
assert unify([y, x], [(f(x), f(y))]) == {"x": y}
assert unify([x,y], [(f(x), y)]) == {"y": f(x)}
assert unify([y,x], [(f(x), y)]) is None # strict ordered unification

# Orientation
assert unify([x, y], [(x, y)]) == {"y": x}
assert unify([x, y], [(y, x)]) == {"y": x}

# Scope
assert unify([a, x], [(x, a)]) == {"x": a}
assert unify([x, a], [(x, a)]) is None
assert unify([x, y], [(x, f(y))]) is None
assert unify([x, y], [(y, f(x))]) == {"y": f(x)}

# Occurs check
assert unify([x], [(x, f(x))]) is None

# Rigid variables
assert unify([a, b], [(a, b)]) is None
assert unify([a], [(a, a)]) == {}

# Substitution into pending equations
assert unify([a, x, y], [(y, f(x)), (x, a)]) == {
    "x": a, "y": f(a)
}

# Substitution into accumulated substitution
assert unify([a, x, y], [(x, a), (y, f(x))]) == {
    "x": a, "y": f(a)
}

# kind of goofy that the order of equations matters. Does this mean that I should do more shuffling of contexts or less shuffling of equations?
assert unify([a, x, b, y], [(y, a), (x, f(y))])  ==  {'y': a, 'x': f(a)}
assert unify([a, x, b, y], [(x, f(y)), (y, a)])  ==  {'y': a, 'x': f(a)}
```

Without blocked. But you can get equation ordering dependence which feels goofy. Unless the equation ordering means something too, which I suppose it could interpreted as a dependent subsitution.

```python

def unify(ctx : list[Var], eqs: list[tuple[Term, Term]]) -> dict[str, Term] | None:
    assert len(set(ctx)) ==  len(ctx) # no duplicate variables in context
    todo = eqs.copy()
    ctx = ctx.copy()
    s = {}
    while todo:
        lhs, rhs = todo.pop()
        if lhs == rhs:
            continue
        match lhs, rhs:
            case MetaVar(_), MetaVar(_):
                if ctx.index(lhs) < ctx.index(rhs):
                    # swap to make lhs the deeper variable (higher index)
                    lhs, rhs = rhs, lhs
            case _, MetaVar(): # orient
                lhs, rhs = rhs, lhs
        match lhs:
            case MetaVar(n):
                if not wellscoped(ctx[:ctx.index(lhs)], rhs): # index will raise as it should if can't find lhs
                    return None
                else:
                    s1 = {n: rhs}
                    s = {k: subst(v, s1) for k, v in s.items()}
                    ctx.remove(lhs) # conceptually feels right.
                    s[n] = rhs
                    todo = [(subst(l, s1), subst(r, s1)) for l, r in todo]
            case RigidVar(_): # can't be solved. 
                return None
            case App(f, args):
                match rhs:
                    case App(f1, args1):
                        if f != f1 or len(args) != len(args1):
                            return None
                        todo.extend(zip(args, args1))
                    case MetaVar(_) | RigidVar(_):
                        return None
                    case _:
                        raise ValueError(f"Unexpected term pair: {lhs}, {rhs}")
            case _:
                raise ValueError(f"Unexpected term pair: {lhs}, {rhs}")

        return s
    #return s # return ctx ?    s : newctx -> origctx
```

```python
class RigidVar:
    name : str

# AVar, ObjVar, 
class MetaVar:
    name : str
class LetVar:
    name : str
    t : Term

 # DefVar
```

```python

```

```python
from dataclasses import dataclass

@dataclass
class ObjVar:


```

```python
@dataclass
class App:
    f : str
    args : list[Term]

@dataclass
class MetaVar:
    name : str

@dataclass
class RigidVar:
    name : str

type Var = RigidVar | MetaVar

type Ctx = list[Var] # ordering implicitly describes who can depend on who


# alternatively, stateg allowed rigids attached to MetaVar

@dataclass
class MetaVar:
    rigids : list[RigidVar] # allowed rigidvars
    name : str



# altwnratively in thin term style

class VarType(Enum):
    RIGID = 0
    FLEX = 1

type Thin = list[VarType | None] # None represents  


```

```python
def unify(ctx : Ctx, t, s):
    todo = [(ctx,t,s)]
    subst = {}
    while todo:
        ctx, t, s = todo.pop()
        match t:
            case 
def unify(eqs : list[tuple[Term, Term]]) -> dict[str, Term] | None:
    todo = eqs.copy()
    subst = {}
    while todo:
        lhs,rhs = todo.pop()
        if lhs == rhs:
            continue
        if isinstance(rhs, Var) and not isinstance(lhs, Var):
            lhs,rhs = rhs,lhs
        match lhs, rhs:
            case MetaVar(n)
                if n == m:
                    continue
                else:
                    subst[n] = rhs
                    # eagerly do subst into subst and into eqs
            case App(f, args), App(f1, args1):
                if f != f1 or len(args) != len(args1):
                    return None
                todo.extend(zip(args, args1))
```

Extremely generalized unification is just backwards goal search of all forms. One can imagine a prolog/harrop/ lambda prolog that has no predicates except equality? It would be decidable?  What would a hypothetical equality between two things that aren't syntactically unificable? assuming false? If "generalized unification" adds more quantifiers, a different direction of generalization adds more logical connectives.

Krishnaswami talk with references to girard and that german name.

Dependent unification. Two terms being equal triggers unification of their types. (?). I mean, the same terms can have different types so why/how would you do this?

I guess I gotta show the poisoned version of terms and unification to show how to remove the poison.

simple and easy bidirectional polymoprhism thingy.
`Gamma : ts = ts1 ==> Delta` A judgement that has an input context and an output context.

LetVars might even show up in that paper right?
LetVars kind of make the ordinary `dict[str, Term]` subst dict also part of the context.
Moving from LetVar to MetaVar in forward sense is kind of existential hiding/introduction move.
MetaVar -> LetVar is unification in the backwards search sense, refining goals.

def unify(s1 : Subst, s2 : Subst) -> Ctx:
def unify(s1 : Subst, s2 : Subst) -> Subst:

Mixed prefix unification

Rigid and Flexible vars

forall Avars and exists Evars are the wrong names because they are dependent on whether you are working in forward or backward reasoning

|        | query / backwards | answer / forwards |
| ------ | ----------------- | ----------------- |
| forall | rigid             | flex              |
| exists | flex              | rigid             |

Krishnaswami overflow question
Semantics of Miller matching paper
My primitive union find post

forall exists forall exists forall exists, t = s /\ u = v /\ ...

But an even more general unification problem might be allowed?

alternating quantififer contexts

forall x y z, exists a b c, ...

Context should not be a list, nor a set. More like a trace.
A list of sets. which represents possible dependency structure

Generalized unification problem

Harrop - predicates + equallity.

rigid vs flex

The alternating quantifier union find <https://www.philipzucker.com/prim_level_uf/>

Should substitutions also have this structure? list[dict[str, Term]]

from enum import Enum
class RigFlex(Enum):
    RIGID = auto()
    FLEX = auto()

type Var = str
type Ctx = list[set[Var]]

type subst = dict[Var, Var]
def unify()
