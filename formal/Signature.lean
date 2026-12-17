import Names

/- For uniform packings of four-sets, the self term in digit is zero.
   Recording the histogram instead of sorting makes invariance under
   relabelling immediate. The table may be any function of the histogram. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Small
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    {S U : Finset α} {M : Family α}

def weight (d : ℕ) := if d = 2 then 8 else if d = 1 then 1 else 0
def digit (M : Family α) (U : Finset α) := ∑ V ∈ M, weight (U ∩ V).card
def signature (M : Family α) (d : ℕ) := ∑ U ∈ M, if digit M U = d then 1 else 0
abbrev Table := ℕ → (ℕ → ℕ) → ℕ
def level (t : Table) (M : Family α) := t M.card (signature M)

theorem Good.digit_eq (a : Good f S) (ins : Inside S M) (sub : U ⊆ S) :
    digit (ren f M) (U.image f) = digit M U := by
  rw [digit,ren,sum_image (a.family ins),digit]
  apply sum_congr rfl
  intro V v
  rw [a.inter sub (ins V v)]

theorem Good.level_eq (a : Good f S) (ins : Inside S M) (t : Table) :
    level t (ren f M) = level t M := by
  have eq : signature (ren f M) = signature M := by
    funext d
    rw [signature,ren,sum_image (a.family ins),signature]
    apply sum_congr rfl
    intro X x
    have congr := a.digit_eq ins (ins _ x)
    unfold ren at congr
    rw [congr]
  rw [level,level,a.row_count ins,eq]

def Fresh (f : α → β) (S : Finset α) := ∀ v, Good f (insert v S)

omit [DecidableEq β] in
theorem Fresh.good (a : Fresh f S) : Good f S := by
  intro x hx y hy
  exact a x (mem_insert_self _ _) (mem_insert_of_mem hy)

theorem Fresh.outside (a : Fresh f S) (sub : U ⊆ S) {v : α} (e : v ∉ U) :
    f v ∉ U.image f := by
  intro z
  obtain ⟨x,hx,eq⟩ := mem_image.mp z
  exact e (a v (mem_insert_of_mem (sub hx)) (mem_insert_self _ _) eq ▸ hx)

theorem Fresh.valid (a : Fresh f S) (ins : Inside S M) (u : U ∈ M)
    (t : Table) (v : α) :
    (options (level t) M U v).image f ⊆ options (level t) (ren f M) (U.image f) (f v) := by
  classical
  intro y hy
  obtain ⟨x,xp,rfl⟩ := mem_image.mp hy
  obtain ⟨xu,pk,ct,h⟩ := mem_filter.mp xp
  let R := replaceRow M U (insert v (U.erase x))
  have sub : Inside (insert v S) R := by
    intro A z
    rcases mem_insert.mp z with e|e
    · rw [e]
      exact insert_subset (mem_insert_self _ _)
        (((erase_subset _ _).trans (ins U u)).trans (subset_insert _ _))
    exact (ins A (mem_of_mem_erase e)).trans (subset_insert _ _)
  have change : ren f R =
      replaceRow (ren f M) (U.image f) (insert (f v) ((U.image f).erase (f x))) := by
    unfold R replaceRow ren
    rw [image_insert,image_insert,erase_image (a.good.family ins) u,
      erase_image (a.good.sub (ins U u)) xu]
  have pc := (a v).pack sub pk
  have cc := (a v).row_count sub
  have lc := (a v).level_eq sub t
  rw [change] at pc cc lc
  apply mem_filter.mpr
  refine ⟨mem_image_of_mem f xu,pc,?_,?_⟩
  · rw [cc,a.good.row_count ins];exact ct
  · rw [lc,a.good.level_eq ins];exact h

end Sauer.Small
