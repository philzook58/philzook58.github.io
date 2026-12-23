
/-
A fun design for knuckledragger 2 might be to have a HOL in lean that is a more traditional kernel
Then make python bindings to it.
Why? Uhhh. Why python? Is it going the way of the dodo? Maybe

-/

abbrev Srt := String

structure FuncDecl where
  name : String
  domain : Array Srt
  range : Srt
deriving Repr, BEq, Hashable

inductive Expr where
  | bvar : Nat -> Expr
  | decl : FuncDecl -> Expr
  | app : Expr -> Array Expr -> Expr
  | lam : Expr -> Expr
deriving Repr, BEq, Hashable

#check (· + 1)

namespace Expr

-- def substitute_vars
-- def substitute  Array (Expr × Expr)

end Expr
