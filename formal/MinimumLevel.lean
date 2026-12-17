import LocalCovers
import OrderedTransfer

/- Any level function giving the two local witnesses on connected packings
   implies the extremal bound. No claim about a particular table is used
   in this implication. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Small
variable {α : Type*} [DecidableEq α] {F M A B : Family α} {U T V : Finset α}
    {h : Family α → ℕ} {b : ℕ}

def Distant (A B : Family α) : Prop :=
  ∀ U ∈ A, ∀ V ∈ B, (U ∩ V).card ≤ 1

def Linked (M : Family α) : Prop :=
  ¬ ∃ A B, M = A ∪ B ∧ A.Nonempty ∧ B.Nonempty ∧ Distant A B

def Gate (b : ℕ) (h : Family α → ℕ) : Prop :=
  ∀ M : Family α, M.Nonempty → Uniform 4 M → Packed M → M.card ≤ b → Linked M →
    Peel h M ∨ AllRows h M

theorem close_two (sz : U.card = 4) (x : Touch U T) (y : Touch V T) :
    2 ≤ (U ∩ V).card := by
  have sub : U \ V ⊆ (U \ T) ∪ (T \ V) := by
    intro w t
    obtain ⟨ww,wn⟩ := mem_sdiff.mp t
    by_cases c : w ∈ T
    · exact mem_union_right _ (mem_sdiff.mpr ⟨c,wn⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ww,c⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter U V
  have := x.1
  have := y.2
  omega

def area (F A : Family α) : Family α := by
  classical
  exact F.filter fun X => ∃ U ∈ A, Touch U X

theorem area_mem : T ∈ area F A ↔ T ∈ F ∧ ∃ U ∈ A, Touch U T := by
  classical
  exact mem_filter

theorem Distant.flip (sep : Distant A B) : Distant B A := by
  intro V v U u
  rw [inter_comm]
  exact sep _ u _ v

theorem Distant.card (sep : Distant A B) (sz : Uniform 4 (A ∪ B)) :
    (A ∪ B).card = A.card + B.card := by
  apply card_union_of_disjoint
  refine disjoint_left.mpr ?_
  intro U u v
  have small := sep _ u _ v
  rw [inter_self,sz _ (mem_union_left _ u)] at small
  omega

theorem Distant.bound (sep : Distant A B) (sz : Uniform 4 F)
    (pk : MaximalSize F (A ∪ B)) : Limited A.card (area F A) := by
  have sa : A ⊆ F := subset_union_left.trans pk.1
  have sb : B ⊆ F := subset_union_right.trans pk.1
  have area_sub : area F A ⊆ F := fun _ t => (area_mem.mp t).1
  have ap : Apart (area F A) B := by
    intro T t V v tv
    obtain ⟨U,u,ut⟩ := (area_mem.mp t).2
    exact (by have := close_two (sz _ (sa u)) ut tv.symm
              have := sep _ u _ v
              omega)
  intro N n pn
  have pB : Packed B := fun V v W w =>
    pk.2.1 V (mem_union_right _ v) W (mem_union_right _ w)
  have x := ap.mono n (Subset.refl _)
  have comb := pk.2.2 _ (union_subset (n.trans area_sub) sb) (x.combine pn pB)
  rw [card_union_of_disjoint x.disjoint,sep.card (fun X t => sz X (pk.1 t))] at comb
  omega

theorem cover_by_areas (pa : Paid 3 (area F A)) (pb : Paid 3 (area F B))
    (maxi : MaximalSize F (A ∪ B)) (size : (A ∪ B).card = A.card + B.card)
    (la : Limited A.card (area F A)) (lb : Limited B.card (area F B)) : Paid 3 F := by
  obtain ⟨M,ma,pm,C,uc,cc,sc⟩ := pa
  obtain ⟨N,nb,pn,D,ud,dd,sd⟩ := pb
  refine ⟨A ∪ B,maxi.1,maxi.2.1,C ∪ D,?_,?_,?_⟩
  · intro U u
    exact (mem_union.mp u).elim (uc U) (ud U)
  · intro T t
    obtain ⟨U,u,meet⟩ := maxi.hit t
    rcases mem_union.mp u with a|b'
    · exact Pays.mono (cc T (area_mem.mpr ⟨t,U,a,meet⟩)) subset_union_left
    · exact Pays.mono (dd T (area_mem.mpr ⟨t,U,b',meet⟩)) subset_union_right
  · have := la M ma pm
    have := lb N nb pn
    exact (card_union_le C D).trans (by omega)

theorem Gate.implies_bound (ok : Gate b h) : FourBound α b := by
  suffices lift : ∀ t ≤ b, ∀ F : Family α, Uniform 4 F → Limited t F → Paid 3 F from
    lift b le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro tb F sz lim
    obtain ⟨M,low⟩ := choose_low F h
    have pk := low.1
    have cap := lim M pk.1 pk.2.1
    have unif : Uniform 4 M := fun X x => sz _ (pk.1 x)
    rcases F.eq_empty_or_nonempty with emp|⟨U,u⟩
    · subst F
      refine ⟨∅,empty_subset _,?_,∅,?_,?_,?_⟩ <;> simp [Packed,Uniform,Covers]
    obtain ⟨V,v,_⟩ := pk.hit u
    have pos := card_pos.mpr (show M.Nonempty from ⟨V,v⟩)
    by_cases con : Linked M
    · rcases ok M ⟨V,v⟩ unif pk.2.1 (cap.trans tb) con with peel|full
      · apply peel.cover low sz
        intro A s small
        apply ih (M.card-1) (by omega) (by omega) _ s
        intro N n pn
        have := small N n pn
        omega
      exact full.cover low sz
    unfold Linked at con
    obtain ⟨A,B,e,a,y,sep⟩ := not_not.mp con
    subst M
    have := card_pos.mpr a
    have := card_pos.mpr y
    have size := sep.card unif
    have la := sep.bound sz pk
    have lb := sep.flip.bound sz (by rw [union_comm];exact pk)
    exact cover_by_areas
      (ih A.card (by omega) (by omega) _ (fun _ x => sz _ (area_mem.mp x).1) la)
      (ih B.card (by omega) (by omega) _ (fun _ x => sz _ (area_mem.mp x).1) lb)
      pk size la lb

end Sauer.Small
