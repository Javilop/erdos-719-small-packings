import FiniteDomain

/- Entry points. The finite computation is an explicit hypothesis, distinct
   from the Lean proofs of the reductions. See src/verify.cpp for the
   standalone C++ implementation of the local test. -/
set_option autoImplicit false
open Finset
namespace Sauer.Small

/-- Theorem 1 follows from the finite checks on Fin 18. -/
theorem four_sets_of_check (checked : ∃ t, FiniteCheck 8 t) :
    ∀ (n : ℕ) (F M : Family (Fin n)), Uniform 4 F → MaximalSize F M →
      M.card ≤ 8 → ∃ C : Family (Fin n), Uniform 3 C ∧ Covers F C ∧ C.card ≤ 3*M.card := by
  rintro n F M sz pk cap
  obtain ⟨t,c⟩ := checked
  have sm : Limited 8 F := fun _ sub ok => (pk.2.2 _ sub ok).trans cap
  obtain ⟨P,p,pak,C,uc,cov,b⟩ := c.bound F sz sm
  exact ⟨C,uc,cov,b.trans (Nat.mul_le_mul_left _ (pk.2.2 _ p pak))⟩

/-- Corollary 3 follows from exactly the same finite hypothesis. -/
theorem erdos_719_of_check (checked : ∃ t, FiniteCheck 8 t) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    Local r 8 (simplices H r) → H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  obtain ⟨_,c⟩ := checked
  exact fun _ hr _ _ cap unif => erdos_719_local c.bound hr unif cap

/-- The global packing-number condition implies the local one. -/
theorem erdos_719_packing_of_check (checked : ∃ t, FiniteCheck 8 t) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∀ M ⊆ simplices H r, Packed M → M.card ≤ 8) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  obtain ⟨_,c⟩ := checked
  exact fun _ hr _ _ cap unif => erdos_719_eight c.bound hr unif cap

/-- At most three in each ordered component, with no finite hypothesis. -/
theorem erdos_719_through_three :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    Local r 3 (simplices H r) → H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  exact fun _ hr _ _ cap unif => erdos_719_local through_three hr unif cap

end Sauer.Small
