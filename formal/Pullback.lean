import Signature

/- Transport of a local certificate to the original ground set. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Small
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    {S U T : Finset α} {M : Family α} {t : Table} {B : Finset β} {c : ℕ}

theorem connector_inside (ins : Inside S M) (pk : Packed M) (sz : Uniform 4 M)
    (link : Connector M T) : T ⊆ S := by
  obtain ⟨ct,U,u,V,v,n,ut,vt⟩ := link
  intro x xt
  by_contra out
  have xu := ut.symm.side xt (fun h => out (ins U u h))
  have xv := vt.symm.side xt (fun h => out (ins V v h))
  exact n (pk U u V v (touching_face ((sz U u).trans (sz V v).symm)
    (by rw [card_erase_of_mem xt,ct,sz U u]) xu xv))

theorem Good.connector (a : Good f S) (ins : Inside S M) (small : T ⊆ S)
    (link : Connector M T) : Connector (ren f M) (T.image f) := by
  obtain ⟨ct,U,u,V,v,n,ut,vt⟩ := link
  exact ⟨(a.size small).trans ct,_,mem_image_of_mem (image f) u,_,mem_image_of_mem (image f) v,
    fun eq => n (a.row_eq (ins _ u) (ins _ v) eq),
    (a.contacts (ins _ u) small).mpr ut,(a.contacts (ins _ v) small).mpr vt⟩

def takeBack (f : α → β) (U : Finset α) (B : Finset β) := U.filter fun x => f x ∈ B

omit [DecidableEq α] in
theorem take_image (sub : B ⊆ U.image f) : (takeBack f U B).image f = B := by
  ext y
  constructor
  · intro j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp j
    exact (mem_filter.mp hx).2
  · intro z
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub z)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,z⟩,rfl⟩

theorem Fresh.price (a : Fresh f S) (ins : Inside S M) (u : U ∈ M)
    (p : Price (level t) (ren f M) (U.image f) B c) :
    Price (level t) M U (takeBack f U B) c := by
  classical
  have sub : takeBack f U B ⊆ U := filter_subset _ _
  have ct := a.good.size (sub.trans (ins _ u))
  rw [take_image p.inside] at ct
  refine ⟨sub,p.pos,ct ▸ p.direct,?_⟩
  intro v vn
  have base := p.test (f v) (a.outside (ins _ u) vn)
  let W := options (level t) M U v \ takeBack f U B
  have small : W ⊆ U := sdiff_subset.trans (filter_subset _ _)
  have incl : W.image f ⊆ options (level t) (ren f M) (U.image f) (f v) \ B := by
    intro y yy
    obtain ⟨x,xh,rfl⟩ := mem_image.mp yy
    obtain ⟨xl,nt⟩ := mem_sdiff.mp xh
    exact mem_sdiff.mpr ⟨a.valid ins u t v (mem_image_of_mem f xl),
      fun z => nt (mem_filter.mpr ⟨small xh,z⟩)⟩
  have bound := card_le_card incl
  rw [a.good.size (small.trans (ins _ u))] at bound
  have nil : takeBack f U B = ∅ ↔ B = ∅ := by
    rw [← card_eq_zero,← card_eq_zero,ct]
  rw [if_congr nil rfl rfl,← ct]
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left bound _) _) base

theorem Good.pays (a : Good f S) (u : U ⊆ S) (w : T ⊆ S) (inside : B ⊆ U.image f)
    (z : Pays (labels (U.image f) B) (T.image f)) : Pays (labels U (takeBack f U B)) T := by
  obtain ⟨_,x,sub⟩ := z
  obtain ⟨y,yb,rfl⟩ := mem_image.mp x
  obtain ⟨q,qU,rfl⟩ := mem_image.mp (inside yb)
  refine ⟨U.erase q,mem_image_of_mem (erase U) (mem_filter.mpr ⟨qU,yb⟩),?_⟩
  apply a.lift_subset ((erase_subset _ _).trans u) w
  rw [erase_image (a.sub u) qU]
  exact sub

theorem Fresh.peel (a : Fresh f S) (ins : Inside S M) (pk : Packed M) (sz : Uniform 4 M)
    (cert : Peel (level t) (ren f M)) : Peel (level t) M := by
  obtain ⟨V,v,B,p,hit⟩ := cert
  obtain ⟨U,u,rfl⟩ := mem_image.mp v
  refine ⟨U,u,_,a.price ins u p,?_⟩
  intro T x ut
  have s := connector_inside ins pk sz x
  exact a.good.pays (ins _ u) s p.inside
    (hit _ (a.good.connector ins s x) ((a.good.contacts (ins _ u) s).mpr ut))

theorem Fresh.all_rows (a : Fresh f S) (ins : Inside S M) (pk : Packed M) (sz : Uniform 4 M)
    (cert : AllRows (level t) (ren f M)) : AllRows (level t) M := by
  obtain ⟨B,p,ok,cost,all⟩ := cert
  refine ⟨fun U => takeBack f U (B (U.image f)),fun U => p (U.image f),
    fun U u => a.price ins u (ok _ (mem_image_of_mem (image f) u)),?_,?_⟩
  · rw [a.good.row_count ins] at cost
    unfold ren at cost
    rw [sum_image (a.good.family ins)] at cost
    exact cost
  · intro T x
    have s := connector_inside ins pk sz x
    obtain ⟨V,v,z⟩ := all _ (a.good.connector ins s x)
    obtain ⟨U,u,rfl⟩ := mem_image.mp v
    exact ⟨U,u,a.good.pays (ins _ u) s (ok _ v).inside z⟩

end Sauer.Small
