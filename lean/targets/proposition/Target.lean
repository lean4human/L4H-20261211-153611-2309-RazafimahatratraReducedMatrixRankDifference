import Mathlib

def wishpool_target_prop : Prop :=
  open scoped BigOperators MatrixGroups LinearAlgebra.Projectivization in
  open Classical in
  ∀ (F : Type) [Field F] [Finite F], Odd (ringChar F) →
    let G := PSL(2, F)
    let V := G × G
    let X := ℙ F (Fin 2 → F)
    let Y := X × X
    letI : Fintype V := Fintype.ofFinite V
    letI : Fintype Y := Fintype.ofFinite Y
    let h : G :=
      (QuotientGroup.mk' (Subgroup.center (SL(2, F))))
        (Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : F))
    let C : Set V :=
      {c | ∃ x : G, IsConj h x ∧
        (c = (x, x⁻¹) ∨ c = (x, x ^ 2) ∨ c = ((x ^ 2)⁻¹, x⁻¹))}
    let A : Matrix V V ℂ := fun u v => if v * u⁻¹ ∈ C then 1 else 0
    let B : Matrix Y Y ℂ := fun y z =>
      ∑ c : V, if c ∈ C ∧ ((c.1 • z.1, c.2 • z.2) : Y) = y then 1 else 0
    (¬ ∃ P D : Matrix V V ℂ,
      IsUnit P ∧ (∀ i j : V, i ≠ j → D i j = 0) ∧ A * P = P * D) →
    (∃ f : V → ℂ, f ≠ 0 ∧ A.mulVec f = 0) →
    Nat.card F + (B * B).rank ≤ B.rank
