-- trureturing-ref: b5d3590b28b4f07397b20c4a9722aee94624b922
import Target
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Hermitian

open scoped BigOperators MatrixGroups LinearAlgebra.Projectivization
open Classical
open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
open D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan

private theorem card_odd_of_char_odd (F : Type) [Field F] [Finite F]
    (hOdd : Odd (ringChar F)) : Odd (Nat.card F) := by
  classical
  let p := ringChar F
  letI : CharP F p := ringChar.spec F
  have hp0 : p ≠ 0 := by
    intro hp
    change Odd p at hOdd
    simp [hp] at hOdd
  have hp : p.Prime := by
    first
    | exact (CharP.char_is_prime_or_zero F p).resolve_right hp0
    | exact (CharP.char_is_prime_or_zero F p).resolve_left hp0
    | exact?
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp0⟩
  letI : Algebra (ZMod p) F := by
    first
    | infer_instance
    | exact (ZMod.castHom ((CharP.cast_eq_zero_iff F p p).2 (dvd_refl p)) F).toAlgebra
    | exact (ZMod.castHom (dvd_refl p) F).toAlgebra
  letI := Fintype.ofFinite F
  let b := Module.Free.chooseBasis (ZMod p) F
  letI : Finite (Module.Free.ChooseBasisIndex (ZMod p) F) :=
    Finite.of_injective b b.linearIndependent.injective
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex (ZMod p) F)
  rw [Nat.card_eq_fintype_card, Fintype.card_congr b.equivFun.toEquiv,
    Fintype.card_fun, ZMod.card]
  exact hOdd.pow _

private theorem inverse_smul_eq_iff {G X : Type*} [Group G] [MulAction G X]
    (g : G) (y z : X) : g⁻¹ • y = z ↔ g • z = y := by
  constructor
  · intro h
    rw [← h, smul_inv_smul]
  · intro h
    rw [← h, inv_smul_smul]

private noncomputable def countedReducedMatrix (F : Type) [Field F] [Finite F] :
    Matrix (ProjectivePairs F) (ProjectivePairs F) ℂ :=
    letI := Fintype.ofFinite (GroupPairs F)
    fun y z => ∑ c : GroupPairs F,
      if c ∈ generators F ∧ (c.1 • z.1, c.2 • z.2) = y then 1 else 0

private theorem B_q_eq_count (F : Type) [Field F] [Finite F] :
    B_q F = countedReducedMatrix F := by
  classical
  letI := Fintype.ofFinite (GroupPairs F)
  letI := Fintype.ofFinite (ProjectiveLine F)
  letI := Fintype.ofFinite (generators F)
  unfold countedReducedMatrix
  apply Matrix.ext
  intro y z
  -- Applying B_q to the basis vector at z reads column z.
  let basisVector : ProjectivePairs F → ℂ := fun w => if w = z then 1 else 0
  let entry : GroupPairs F → ℂ := fun c =>
    if (c.1 • z.1, c.2 • z.2) = y then 1 else 0
  calc
    B_q F y z = (B_q F).mulVec basisVector y := by
      simp [Matrix.mulVec, dotProduct, basisVector, mul_ite]
    _ = ∑ c : generators F, entry c.val := by
      rw [B_q_mulVec F]
      apply Finset.sum_congr rfl
      intro c _
      rcases y with ⟨y₁, y₂⟩
      rcases z with ⟨z₁, z₂⟩
      simp only [basisVector, entry, Prod.mk.injEq, inverse_smul_eq_iff]
    _ = ∑ c ∈ (generators F).toFinset, entry c := by
      rw [Finset.sum_set_coe (f := entry)]
    _ = _ := by
      have hFinset : (generators F).toFinset = Finset.univ.filter (· ∈ generators F) := by
        ext c
        simp
      rw [hFinset, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c ∈ generators F <;> simp [hc, entry]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro F _ _ hOdd
  dsimp only
  intro hNonDiag _hZero
  letI := Fintype.ofFinite (GroupPairs F)
  letI := Fintype.ofFinite F
  have hCardOdd := card_odd_of_char_odd F hOdd
  by_cases hq1 : Nat.card F % 4 = 1
  · exfalso
    apply hNonDiag
    letI := Classical.decEq (GroupPairs F)
    obtain ⟨U, d, hU⟩ := adjacency_diagonalizable F hq1
    let P : Matrix (GroupPairs F) (GroupPairs F) ℂ := U
    let D := Matrix.diagonal (fun i => (d i : ℂ))
    have hUnitary : star P * P = 1 ∧ P * star P = 1 := by
      first
      | exact U.property
      | exact ⟨U.property.2, U.property.1⟩
    refine ⟨P, D, ⟨⟨P, star P, ?_, ?_⟩, rfl⟩, ?_, ?_⟩
    · calc
        _ = (1 : Matrix (GroupPairs F) (GroupPairs F) ℂ) := hUnitary.2
        _ = _ := by
          apply Matrix.ext
          intro i j
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · calc
        _ = (1 : Matrix (GroupPairs F) (GroupPairs F) ℂ) := hUnitary.1
        _ = _ := by
          apply Matrix.ext
          intro i j
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · intro i j hij
      simp [D, Matrix.diagonal_apply, hij]
    · change adjacencyMatrix (generators F) * P = P * D
      change adjacencyMatrix (generators F) = P * D * star P at hU
      rw [hU, mul_assoc (P * D) (star P) P, hUnitary.1, mul_one]
  · have hq3 : Nat.card F % 4 = 3 := by
      obtain ⟨k, hk⟩ := hCardOdd
      omega
    have hq3' : Fintype.card F % 4 = 3 := by
      simpa only [Nat.card_eq_fintype_card] using hq3
    -- The upstream proof uses the product Fintype on the two projective lines.
    let bound (t : Fintype (ProjectivePairs F)) : Prop :=
      letI := t
      Nat.card F + (B_q F * B_q F).rank ≤ (B_q F).rank
    have hBound : bound (Fintype.ofFinite (ProjectivePairs F)) := by
      letI := Fintype.ofFinite (ProjectiveLine F)
      have hUpstream : bound (inferInstance : Fintype (ProjectivePairs F)) := by
        dsimp only [bound]
        rw [Nat.card_eq_fintype_card]
        have hGap := B_q_rank_gap F hq3'
        have hPos : 0 < Fintype.card F := Fintype.card_pos
        change Fintype.card F ≤ (B_q F).rank - (B_q F * B_q F).rank at hGap
        omega
      have hIndex : (inferInstance : Fintype (ProjectivePairs F)) =
          Fintype.ofFinite (ProjectivePairs F) := Subsingleton.elim _ _
      rw [← hIndex]
      exact hUpstream
    letI := Fintype.ofFinite (ProjectivePairs F)
    change Nat.card F + (countedReducedMatrix F * countedReducedMatrix F).rank ≤
      (countedReducedMatrix F).rank
    rw [← B_q_eq_count F]
    exact hBound
