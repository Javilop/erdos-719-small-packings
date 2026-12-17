import Pairings
import Rotations

/- The cost bound used for one row in the certificate. The last
   inequality is twice the inner bound of equation (2), before rounding. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Small
variable {α : Type*} [DecidableEq α] {F M : Family α} {U B : Finset α}
    {h : Family α → ℕ} {r c : ℕ}

def labels (U B : Finset α) : Family α := B.image (erase U)

structure Price (h : Family α → ℕ) (M : Family α) (U B : Finset α) (c : ℕ) : Prop where
  inside : B ⊆ U
  pos : 1 ≤ c
  direct : B.card ≤ c
  test : ∀ v ∉ U, 2 * B.card + ((options h M U v) \ B).card +
    (if B = ∅ then 1 else 0) ≤ 2 * c

theorem pending_mark {X : Finset α} (maxi : MaximalSize F M) (sz : Uniform (r+1) F)
    (u : U ∈ M) (hx : X ∈ pending F M U (labels U B)) :
    ∃ x ∈ marks M F U \ B, x ∉ X := by
  obtain ⟨p,hp⟩ := mem_pending.mp hx
  obtain ⟨x,xu,nx⟩ := vanish ((sz U (maxi.1 u)).trans (sz X p.mem).symm)
    (fun e => p.out (e ▸ u))
  refine ⟨x,mem_sdiff.mpr ⟨marked.mpr ⟨xu,X,p,nx⟩,?_⟩,nx⟩
  exact fun xb => hp ⟨U.erase x,mem_image_of_mem (erase U) xb,p.hit.side xu nx⟩

theorem pending_size (maxi : MaximalSize F M) (sz : Uniform (r+1) F) (u : U ∈ M)
    (large : 2 ≤ (marks M F U).card) :
    (pending F M U (labels U B)).card ≤ (marks M F U \ B).card := by
  classical
  let L := pending F M U (labels U B)
  have ex : ∀ X ∈ L, ∃ x ∈ marks M F U \ B, x ∉ X := fun _ hX =>
    pending_mark maxi sz u hX
  have K : Nonempty α := by
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < U.card by rw [sz _ (maxi.1 u)];omega)
    exact ⟨x⟩
  choose! f hf nf using ex
  apply card_le_card_of_injOn f
  · exact fun _ hx => hf _ hx
  · intro X hx Y hy e
    have xu := mark_sub (mem_sdiff.mp (hf _ hx)).1
    exact (mem_pending.mp hx).1.unique maxi u (mem_pending.mp hy).1 sz large xu
      (nf _ hx) (by rw [e];exact nf _ hy)

theorem Price.residual (price : Price h M U B c)
    (low : Chosen h F M) (sz : Uniform (r+1) F) (u : U ∈ M) :
    2 * B.card + (marks M F U \ B).card + (if B = ∅ then 1 else 0) ≤ 2*c := by
  by_cases pos : (marks M F U).Nonempty
  · obtain ⟨v,out,sm⟩ := common_outside low sz u pos
    have sub : marks M F U \ B ⊆ options h M U v \ B := sdiff_subset_sdiff sm (Subset.refl _)
    have := card_le_card sub
    have := price.test v out
    omega
  rw [not_nonempty_iff_eq_empty.mp pos,empty_sdiff,card_empty]
  split
  · rename_i e; rw [e,card_empty]; have := price.pos;omega
  · have := price.direct;omega

theorem pending_close (maxi : MaximalSize F M) (u : U ∈ M)
    {A D : Finset α} (ha : A ∈ insert U (pending F M U (labels U B)))
    (hd : D ∈ insert U (pending F M U (labels U B))) : Touch A D := by
  rcases mem_insert.mp ha with a|a <;> rcases mem_insert.mp hd with d|d
  · rw [a,d];exact self_touch _
  · rw [a];exact (mem_pending.mp d).1.hit
  · rw [d];exact (mem_pending.mp a).1.hit.symm
  · exact (mem_pending.mp a).1.meet maxi u (mem_pending.mp d).1

def debt (F M : Family α) (U B : Finset α) : Family α :=
  let Z := pending F M U (labels U B)
  if B = ∅ then insert U Z else Z

theorem debt_sub :
    debt F M U B ⊆ insert U (pending F M U (labels U B)) := by
  simp only [debt]
  split
  · exact Subset.refl _
  · exact subset_insert _ _

theorem pay_debt (price : Price h M U B c)
    (low : Chosen h F M) (sz : Uniform (r+1) F) (u : U ∈ M) :
    ∃ D, Uniform r D ∧ Covers (debt F M U B) D ∧ B.card + D.card ≤ c := by
  have maxi := low.1
  have hc := sz _ (maxi.1 u)
  have cost := price.residual low sz u
  by_cases large : 2 ≤ (marks M F U).card
  · have size : Uniform (r+1) (debt F M U B) := by
      intro A a
      rcases mem_insert.mp (debt_sub a) with e | e
      · rwa [e]
      · exact sz A (mem_pending.mp e).1.mem
    obtain ⟨D,d,cv,ct⟩ := pair_cover size
      (fun _ x _ y => pending_close maxi u (debt_sub x) (debt_sub y))
    refine ⟨D,d,cv,?_⟩
    have bound := pending_size (B := B) maxi sz u large
    simp only [debt] at ct
    split at ct <;> rename_i eq
    · rw [if_pos eq] at cost
      have := card_insert_le U (pending F M U (labels U B))
      omega
    · rw [if_neg eq] at cost
      omega
  by_cases emp : debt F M U B = ∅
  · exact ⟨∅,by simp [Uniform],by simp [emp,Covers],by simpa using price.direct⟩
  have extra : B.card + 1 ≤ c := by
    by_cases eb : B = ∅
    · rw [eb,card_empty];exact price.pos
    simp only [debt,if_neg eb] at emp
    obtain ⟨X,x⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨y,yb,_⟩ := pending_mark maxi sz u x
    have := card_pos.mpr (show (marks M F U \ B).Nonempty from ⟨y,yb⟩)
    omega
  have key : ∃ x ∈ U, ∀ y ∈ marks M F U, y = x := by
    by_cases pos : (marks M F U).Nonempty
    · obtain ⟨x,hx⟩ := pos
      exact ⟨x,mark_sub hx,fun y hy => card_le_one.mp (by omega : (marks M F U).card ≤ 1) y hy x hx⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    exact ⟨x,hx,fun y hy => (pos ⟨y,hy⟩).elim⟩
  obtain ⟨x,hx,all⟩ := key
  refine ⟨{U.erase x},?_,?_,by rwa [card_singleton]⟩
  · simp [Uniform,card_erase_of_mem hx,hc]
  intro A a
  refine ⟨U.erase x,mem_singleton_self _,?_⟩
  rcases mem_insert.mp (debt_sub a) with eq|e
  · rw [eq]; exact erase_subset _ _
  obtain ⟨y,yb,ny⟩ := pending_mark maxi sz u e
  have ym := (mem_sdiff.mp yb).1
  rw [← all y ym]
  exact (mem_pending.mp e).1.hit.side (mark_sub ym) ny

end Sauer.Small
