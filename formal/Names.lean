import BoundPoints

/- Renaming a packing. Maps need only be injective on the points currently
   in use, or on those points together with a single proposed new point. -/
set_option autoImplicit false
open Finset
namespace Sauer.Small
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    {S U V : Finset α} {M : Family α}

def ren (f : α → β) (M : Family α) := M.image (image f)
def Inside (S : Finset α) (M : Family α) : Prop := ∀ U ∈ M, U ⊆ S
def Good (f : α → β) (S : Finset α) : Prop := Set.InjOn f ↑S

omit [DecidableEq α] [DecidableEq β] in
theorem Good.sub (a : Good f S) (u : U ⊆ S) : Good f U :=
  fun _ x _ y => a (u x) (u y)

omit [DecidableEq α] in
theorem Good.size (a : Good f S) (u : U ⊆ S) : (U.image f).card = U.card :=
  card_image_of_injOn (a.sub u)

omit [DecidableEq α] in
theorem Good.lift_subset (a : Good f S) (u : U ⊆ S) (v : V ⊆ S)
    (le : U.image f ⊆ V.image f) : U ⊆ V := by
  intro x hx
  obtain ⟨y,hy,e⟩ := mem_image.mp (le (mem_image_of_mem f hx))
  exact a (v hy) (u hx) e ▸ hy

omit [DecidableEq α] in
theorem Good.row_eq (a : Good f S) (u : U ⊆ S) (v : V ⊆ S)
    (e : U.image f = V.image f) : U = V :=
  Subset.antisymm (a.lift_subset u v e.subset) (a.lift_subset v u e.symm.subset)

omit [DecidableEq α] in
theorem Good.family (a : Good f S) (ins : Inside S M) :
    Set.InjOn (image f) ↑M :=
  fun _ u _ v => a.row_eq (ins _ u) (ins _ v)

omit [DecidableEq α] in
theorem Good.row_count (a : Good f S) (ins : Inside S M) :
    (ren f M).card = M.card := card_image_of_injOn (a.family ins)

theorem Good.inter (a : Good f S) (u : U ⊆ S) (v : V ⊆ S) :
    ((U.image f) ∩ (V.image f)).card = (U ∩ V).card := by
  have t : Set.InjOn f ((↑U : Set α) ∪ ↑V) := by
    apply Set.InjOn.mono _ (show Set.InjOn f ↑S from a)
    exact fun _ x => x.elim (fun h => u h) (fun h => v h)
  rw [← image_inter_of_injOn U V t,a.size (inter_subset_left.trans u)]

theorem Good.diff (a : Good f S) (u : U ⊆ S) (v : V ⊆ S) :
    (U.image f \ V.image f).card = (U \ V).card := by
  have e := card_sdiff_add_card_inter (U.image f) (V.image f)
  rw [a.inter u v,a.size u] at e
  have := card_sdiff_add_card_inter U V
  omega

theorem Good.contacts (a : Good f S) (u : U ⊆ S) (v : V ⊆ S) :
    Touch (U.image f) (V.image f) ↔ Touch U V := by
  rw [Touch,Touch,a.diff u v,a.diff v u]

theorem Good.pack (a : Good f S) (ins : Inside S M) (pk : Packed M) :
    Packed (ren f M) := by
  intro X x Y y t
  obtain ⟨U,u,rfl⟩ := mem_image.mp x
  obtain ⟨V,v,rfl⟩ := mem_image.mp y
  rw [pk U u V v ((a.contacts (ins U u) (ins V v)).mp t)]

omit [DecidableEq α] in
theorem Good.uniform (a : Good f S) (ins : Inside S M) {k : ℕ} (sz : Uniform k M) :
    Uniform k (ren f M) := by
  intro X x
  obtain ⟨U,u,rfl⟩ := mem_image.mp x
  rw [a.size (ins _ u),sz _ u]

theorem Good.linked (a : Good f S) (ins : Inside S M) (ln : Linked M) :
    Linked (ren f M) := by
  rintro ⟨A,B,e,p,q,sep⟩
  let back := fun L : Family β => M.filter fun U => U.image f ∈ L
  have non : ∀ L ⊆ ren f M, L.Nonempty → (back L).Nonempty := by
    rintro L l ⟨W,w⟩
    obtain ⟨V,v,rfl⟩ := mem_image.mp (l w)
    exact ⟨V,mem_filter.mpr ⟨v,w⟩⟩
  apply ln
  refine ⟨back A,back B,?_,non A (by rw [e];exact subset_union_left) p,
    non B (by rw [e];exact subset_union_right) q,?_⟩
  · apply Subset.antisymm
    · intro U u
      have m : U.image f ∈ ren f M := mem_image_of_mem (image f) u
      rw [e] at m
      exact mem_union.mpr ((mem_union.mp m).imp (fun x => mem_filter.mpr ⟨u,x⟩)
        (fun y => mem_filter.mpr ⟨u,y⟩))
    exact union_subset (filter_subset _ M) (filter_subset _ M)
  · intro U u V v
    obtain ⟨m,l⟩ := mem_filter.mp u
    obtain ⟨n,k⟩ := mem_filter.mp v
    rw [← a.inter (ins _ m) (ins _ n)]
    exact sep _ l _ k

theorem erase_image {A B : Type*} [DecidableEq A] [DecidableEq B] {g : A → B}
    {D : Finset A} {x : A} (a : Set.InjOn g ↑D) (inD : x ∈ D) :
    (D.erase x).image g = (D.image g).erase (g x) := by
  ext y
  constructor
  · intro e
    obtain ⟨w,z,rfl⟩ := mem_image.mp e
    obtain ⟨n,t⟩ := mem_erase.mp z
    exact mem_erase.mpr ⟨fun eq => n (a t inD eq),mem_image_of_mem _ t⟩
  · intro e
    obtain ⟨n,t⟩ := mem_erase.mp e
    obtain ⟨w,z,rfl⟩ := mem_image.mp t
    exact mem_image.mpr ⟨w,mem_erase.mpr ⟨fun eq => n (congrArg g eq),z⟩,rfl⟩

end Sauer.Small
