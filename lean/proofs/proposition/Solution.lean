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
  have hCharNeTwo : ringChar F ≠ 2 := by
    have hMod := Nat.odd_iff.mp hOdd
    omega
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  exact FiniteField.odd_card_of_char_ne_two hCharNeTwo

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

private theorem adjacency_has_unit_diagonalization (F : Type) [Field F] [Finite F]
    [Fintype (GroupPairs F)] [DecidableEq (GroupPairs F)]
    (hq : Nat.card F % 4 = 1) :
    ∃ P D : Matrix (GroupPairs F) (GroupPairs F) ℂ,
      IsUnit P ∧ (∀ i j, i ≠ j → D i j = 0) ∧
        adjacencyMatrix (generators F) * P = P * D := by
  have hA := adjacency_isHermitian F hq
  let U := hA.eigenvectorUnitary
  let P : Matrix (GroupPairs F) (GroupPairs F) ℂ := U
  let D := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hSpectral : adjacencyMatrix (generators F) = P * D * star P :=
    hA.spectral_theorem
  have hInv : star P * P = 1 := Unitary.coe_star_mul_self U
  refine ⟨P, D, Unitary.isUnit_coe (U := U), ?_, ?_⟩
  · intro i j hij
    simp [D, Matrix.diagonal_apply, hij]
  · rw [hSpectral, mul_assoc (P * D) (star P) P, hInv, mul_one]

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
    change ∃ P D : Matrix (GroupPairs F) (GroupPairs F) ℂ,
      IsUnit P ∧ (∀ i j, i ≠ j → D i j = 0) ∧
        adjacencyMatrix (generators F) * P = P * D
    exact adjacency_has_unit_diagonalization F hq1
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
