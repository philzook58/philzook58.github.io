import Std

inductive Tm where
  | app : String -> List Tm -> Tm
  | var : String -> Tm
deriving Repr, BEq, Inhabited



abbrev Subst := Std.HashMap String Tm

def Tm.subst (t : Tm) (s : Subst) : Tm :=
  match t with
  | .app f args => .app f (args.map fun arg => subst arg s)
  | .var name => s.get! name

def x := Tm.var "x"
def a := Tm.app "a" []
def f (x : Tm) : Tm := .app "f" [x]
#eval f a

#guard (f x).subst {("x", a)} == f a

def occurs (x : String) : Tm -> Bool
  | .app  _f args => args.any fun arg => occurs x arg
  | .var y => x == y

#guard occurs "x" (f x)
#guard not (occurs "x" (f a))

def unify eqs subst :=
  match eqs with
  | [] => subst
  | (lhs, rhs) :: eqs =>
      if lhs == rhs then unify eqs subst
      else
        match lhs, rhs with
        |
