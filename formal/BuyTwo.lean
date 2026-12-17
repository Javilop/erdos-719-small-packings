import MinimumLevel

/- A two-label purchase covers all connectors with a designated second row.
   Hence a cyclic orientation proves the first three packing sizes directly. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Small
variable {α : Type*} [DecidableEq α] {F M : Family α} {U B V T : Finset α}
    {h : Family α → ℕ}

theorem Price.two (sz : U.card = 4) (sub : B ⊆ U) (bd : B.card ≤ 2) :
    Price h M U B 3 := by
  refine ⟨sub,by decide,by omega,?_⟩
  intro v _
  have smaller : options h M U v ⊆ U := by
    classical
    exact filter_subset _ _
  have s : options h M U v \ B ⊆ U \ B := sdiff_subset_sdiff smaller (Subset.refl _)
  have := card_le_card s
  rw [card_sdiff_of_subset sub] at this
  split
  · rename_i e; subst B; simp only [card_empty] at *;omega
  · omega

def assign (U V : Finset α) : Finset α :=
  if 2 ≤ (U ∩ V).card then U \ V else ∅

theorem Price.assigned (sz : U.card = 4) :
    Price h M U (assign U V) 3 := by
  unfold assign
  split
  · exact Price.two sz sdiff_subset (by have := card_sdiff_add_card_inter U V; omega)
  · exact Price.two sz (empty_subset _) (by simp)

theorem assigned_hit (pk : Packed M) (sz : Uniform 4 M)
    (u : U ∈ M) (v : V ∈ M) (ne : U ≠ V)
    (a : T.card = 4) (tu : Touch U T) (tv : Touch V T) :
    Pays (labels U (assign U V)) T := by
  have neq : U ≠ T := by
    rintro rfl
    exact ne (pk _ u _ v tv.symm)
  obtain ⟨x,xu,xt⟩ := vanish ((sz _ u).trans a.symm) neq
  have xv : x ∉ V := by
    intro xv
    have d : U \ V ⊆ T \ V := by
      intro y h
      obtain ⟨yu,yv⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨tu.keep xu xt yu (fun e => yv (e.symm ▸ xv)),yv⟩
    have d' := (card_le_card d).trans tv.2
    exact ne (pk _ u _ v ⟨d',by rw [card_sdiff_comm ((sz _ v).trans (sz _ u).symm)];exact d'⟩)
  have b : x ∈ assign U V := by
    rw [assign,if_pos (close_two (sz _ u) tu tv)]
    exact mem_sdiff.mpr ⟨xu,xv⟩
  exact ⟨U.erase x,mem_image_of_mem (erase U) b,tu.side xu xt⟩

theorem oriented (pk : Packed M) (sz : Uniform 4 M) (f : Finset α → Finset α)
    (orientation : ∀ U ∈ M, ∀ V ∈ M, U ≠ V → f U = V ∨ f V = U) :
    AllRows h M := by
  refine ⟨fun U => assign U (f U),fun _ => 3,fun U u => Price.assigned (sz U u),?_,?_⟩
  · simp [Nat.mul_comm]
  rintro T ⟨a,U,u,V,v,ne,tu,tv⟩
  rcases orientation U u V v ne with eq|eq
  · exact ⟨U,u,by simpa only [eq] using assigned_hit pk sz u v ne a tu tv⟩
  exact ⟨V,v,by simpa only [eq] using assigned_hit pk sz v u ne.symm a tv tu⟩

theorem cyclic (size : M.card ≤ 3) (pos : M.Nonempty) :
    ∃ f : Finset α → Finset α, ∀ U ∈ M, ∀ V ∈ M, U ≠ V → f U = V ∨ f V = U := by
  obtain ⟨A,a⟩ := pos
  by_cases sm : (M.erase A).card ≤ 1
  · refine ⟨fun _ => A,?_⟩
    intro U u V v ne
    by_cases au : U = A
    · exact Or.inr au.symm
    by_cases av : V = A
    · exact Or.inl av.symm
    exact (ne (card_le_one.mp sm _ (mem_erase.mpr ⟨au,u⟩) _ (mem_erase.mpr ⟨av,v⟩))).elim
  have exact2 : (M.erase A).card = 2 := by have := card_erase_of_mem a;omega
  obtain ⟨B,C,bc,e⟩ := card_eq_two.mp exact2
  have ab : A ≠ B := by
    intro e'
    apply notMem_erase A M
    rw [e,e'];simp
  have ac : A ≠ C := by
    intro e'
    apply notMem_erase A M
    rw [e,e'];simp
  have ex : M = {A,B,C} := by rw [← e,insert_erase a]
  let f := fun X : Finset α => if X = A then B else if X = B then C else A
  refine ⟨f,?_⟩
  rw [ex]
  intro U u V v ne
  simp only [mem_insert,mem_singleton] at u v
  rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;>
    simp_all [f,eq_comm]

theorem gate_three (h : Family α → ℕ) : Gate 3 h := by
  intro M pos sz pk bd _
  obtain ⟨f,orient⟩ := cyclic bd pos
  exact Or.inr (oriented pk sz f orient)

end Sauer.Small
