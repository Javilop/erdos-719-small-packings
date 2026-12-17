import Pullback

/- One spare point represents all fresh replacements. The same relabelling
   handles every connector, and every private replacement separately. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Small
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    {S U : Finset α} {M : Family α} {b : ℕ} {t : Table}

theorem fresh_exists (bd : S.card ≤ b) : ∃ f : α → Fin (b+1), Fresh f S := by
  let code := fun x : α => if hx : x ∈ S then
      (⟨(S.equivFin ⟨x,hx⟩).val,by have := (S.equivFin ⟨x,hx⟩).isLt; omega⟩ : Fin (b+1))
    else ⟨b,by omega⟩
  have inside : ∀ x ∈ S, (code x).val < b := by
    intro x h
    simp only [code,dif_pos h]
    exact lt_of_lt_of_le (S.equivFin ⟨x,h⟩).isLt bd
  have outside : ∀ x ∉ S, (code x).val = b := by
    intro x h
    simp [code,h]
  refine ⟨code,?_⟩
  intro v x hx y hy eq
  have same := congrArg Fin.val eq
  by_cases a : x ∈ S
  · have c : y ∈ S := by
      by_contra out
      have := inside _ a
      rw [outside _ out] at same
      omega
    have e : S.equivFin ⟨x,a⟩ = S.equivFin ⟨y,c⟩ :=
      Fin.ext (by simpa only [code,dif_pos a,dif_pos c] using same)
    exact congrArg Subtype.val (S.equivFin.injective e)
  have c : y ∉ S := by
    intro u
    have := inside _ u
    rw [outside _ a] at same
    omega
  exact ((mem_insert.mp hx).resolve_right a).trans ((mem_insert.mp hy).resolve_right c).symm

theorem Good.dense (a : Good f S) (ins : Inside S M) (d : DenseRows M) :
    DenseRows (ren f M) := by
  intro X x
  obtain ⟨U,u,rfl⟩ := mem_image.mp x
  have bound : (common M U).image f ⊆ common (ren f M) (U.image f) := by
    intro y yy
    obtain ⟨z,zh,rfl⟩ := mem_image.mp yy
    obtain ⟨V,v,w⟩ := mem_biUnion.mp zh
    obtain ⟨mv,c⟩ := mem_filter.mp v
    obtain ⟨ne,vm⟩ := mem_erase.mp mv
    refine mem_biUnion.mpr ⟨V.image f,mem_filter.mpr ⟨mem_erase.mpr
      ⟨fun e => ne (a.row_eq (ins _ vm) (ins _ u) e),mem_image_of_mem (image f) vm⟩,?_⟩,
      mem_inter.mpr ⟨mem_image_of_mem f (mem_inter.mp w).1,
        mem_image_of_mem f (mem_inter.mp w).2⟩⟩
    rwa [a.inter (ins _ u) (ins _ vm)]
  have ct := card_le_card bound
  rw [a.size (common_subset.trans (ins _ u))] at ct
  exact (d U u).trans ct

/-- Only the following finite predicate depends on the computational check.
    Instantiating b = 8 gives packings on Fin 18. -/
def FiniteCheck (b : ℕ) (t : Table) : Prop :=
  ∀ M : Family (Fin (2*b+2)), 4 ≤ M.card → M.card ≤ b → Uniform 4 M → Packed M →
    Linked M → DenseRows M → Peel (level t) M ∨ AllRows (level t) M

theorem FiniteCheck.gate (check : FiniteCheck b t) :
    Gate b (level t : Family α → ℕ) := by
  intro M pos sz pk cap con
  by_cases small : M.card ≤ 3
  · exact gate_three (level t) M pos sz pk small con
  by_cases done : Peel (level t) M
  · exact Or.inl done
  have dense := large_common pk sz done
  have bound := support_bound sz con dense pos
  obtain ⟨f,fr⟩ := fresh_exists (show (support M).card ≤ 2*b+1 by omega)
  have ins : Inside (support M) M := fun _ u => subset_biUnion_of_mem id u
  have ct := fr.good.row_count ins
  have cert := check (ren f M) (by omega) (by omega) (fr.good.uniform ins sz)
    (fr.good.pack ins pk) (fr.good.linked ins con) (fr.good.dense ins dense)
  exact cert.imp (fr.peel ins pk sz) (fr.all_rows ins pk sz)

theorem FiniteCheck.bound (check : FiniteCheck b t) : FourBound α b :=
  check.gate.implies_bound

theorem through_three : FourBound α 3 :=
  (gate_three (fun _ => 0)).implies_bound

end Sauer.Small
