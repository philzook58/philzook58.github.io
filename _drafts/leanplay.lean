import Std
open Std
#eval ({1,2,3} : HashSet Nat)
#eval show HashMap _ _ from {(1,"fre"), (2, "bar")}

/-
#eval do
  for i : Nat in {1,2,3} do
    assert
    println! i
-/
#eval do
  for i in ({1, 2, 3} : HashSet Nat) do
    assert! i >= 0
    IO.println i

#eval do
  for i in ({1, 2, 3} : HashSet Nat) do
    println! "{i}"

#eval ({1, 2, 3} : HashSet Nat).all (· >= 0)
-- #eval {1, 2, 3} |> (HashSet.all · (· >= (0 : Nat)))
--#eval {1 : Nat, 2, 3} |> HashSet.all (· >= 0)

structure FinMap where
  ctx : Nat
  ts  : List Nat
  -- ts : List (Fin ctx)
deriving Repr, BEq, Hashable

#eval FinMap.mk 3 [0,0,0]
#eval show FinMap from {ctx := 3, ts := [0,0,0]}

structure FinMap2 where
  ctx : Nat
  --ts  : List Nat
  ts : List (Fin ctx)
deriving Repr, BEq, Hashable

namespace FinMap2
def cod (x : FinMap2) := x.ts.length
def compose (x : FinMap) (y : FinMap) : FinMap :=
  {ctx := x.ctx,
   ts  := y.ts.map fun i => x.ts[i]! -- [x.ts[i] for i in y.ts]
  }


end FinMap2
def FinMap2.cod' (x : FinMap2) := x.ts.length



#eval FinMap2.mk 3 [0,1,5] |>.cod -- interesting it auto mods.

-- Winston's thing:

mutual
inductive Ctx : Type where
  | emp : Ctx
  | ext : Ctx → Ty → Ctx

inductive Sb : Type where
  | p : Sb
  | id : Sb
  | comp : Sb → Sb → Sb
  | final : Sb
  | ext : Sb → Tm → Sb

inductive Ty : Type where
  | sub : Ty → Sb → Ty
  -- | pi : Ty → Ty → Ty
  | bool : Ty

inductive Tm : Type where
  | sub : Tm → Sb → Tm
  | q : Tm
  -- | lam : Tm → Tm
  -- | app : Tm → Tm → Tm
end
mutual
inductive WfCtx : Ctx → Prop where
  | emp : WfCtx 𝟙
  | ext {Γ : Ctx} {A : Ty} : WfCtx Γ → WfTy Γ A → WfCtx (Γ⬝A)

inductive WfSb : Ctx → Sb → Ctx → Prop where
  | p {Γ : Ctx} {A : Ty} : WfTy Γ A → WfSb (Γ⬝A) 𝕡 Γ
  | id {Γ : Ctx} : WfCtx Γ → WfSb Γ 𝕚 Γ
  | comp {Ξ Δ Γ : Ctx} {γ δ : Sb} :
    WfSb Ξ δ Δ → WfSb Δ γ Γ → WfSb Ξ (γ ∘ δ) Γ
  | final {Γ : Ctx} : WfCtx Γ → WfSb Γ ‼ 𝟙
  | ext {Δ Γ : Ctx} {γ : Sb} {A : Ty} {a : Tm} :
    WfSb Δ γ Γ → WfTy Γ A → WfTm Δ a A⟦γ⟧ → WfSb Δ (γ⬝a) (Γ⬝A)

inductive WfTy : Ctx → Ty → Prop where
  | sub {Δ Γ : Ctx} {γ : Sb} {A : Ty} :
    WfSb Δ γ Γ → WfTy Γ A → WfTy Δ A⟦γ⟧
  | pi {Γ : Ctx} {A B : Ty} :
    WfTy Γ A → WfTy (Γ⬝A) B → WfTy Γ (Π A B)

inductive WfTm : Ctx → Tm → Ty → Prop where
  | sub {Δ Γ : Ctx} {γ : Sb} {a : Tm} {A : Ty} :
    WfSb Δ γ Γ → WfTm Γ a A → WfTm Δ a⟦γ⟧ A⟦γ⟧
  | q {Γ : Ctx} {A : Ty} :
    WfTy Γ A → WfTm (Γ⬝A) 𝕢 A⟦𝕡⟧
  | lam {Γ : Ctx} {A B : Ty} {b : Tm} :
    WfTy Γ A → WfTm (Γ⬝A) b B → WfTm Γ (λ b) (Π A B)
  | app {Γ : Ctx} {A B : Ty} {a f : Tm} :
    WfTm Γ a A → WfTy (Γ⬝A) B → WfTm Γ f (Π A B) →
    WfTm Γ (f.app a) B⟦𝕚⬝a⟧

  | conv {Γ : Ctx} {A B : Ty} {a : Tm} :
    WfTm Γ a A → EqTy Γ A B → WfTm Γ a B
