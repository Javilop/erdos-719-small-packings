import BuyTwo

/- After the one-row check, each row shares at least three of its
   points with its neighbours. A connected obstruction with m rows
   therefore uses at most 2m+1 points. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Small
variable {α : Type*} [DecidableEq α] {M A : Family α} {U V : Finset α}
    {h : Family α → ℕ}

def common (M : Family α) (U : Finset α) : Finset α :=
  ((M.erase U).filter fun V => 2 ≤ (U ∩ V).card).biUnion (fun V => U ∩ V)

theorem common_subset : common M U ⊆ U :=
  biUnion_subset.mpr fun _ _ => inter_subset_left

def DenseRows (M : Family α) := ∀ U ∈ M, 3 ≤ (common M U).card

theorem large_common (pk : Packed M) (sz : Uniform 4 M) (no : ¬Peel h M) :
    DenseRows M := by
  intro U u
  by_contra! thin
  have enough : (U \ common M U).card ≥ 2 := by
    rw [card_sdiff_of_subset common_subset,sz _ u];omega
  obtain ⟨B,sub,ct⟩ := Finset.le_card_iff_exists_subset_card.mp enough
  apply no
  refine ⟨U,u,B,Price.two (sz _ u) (sub.trans sdiff_subset) ct.le,?_⟩
  intro T t tu
  obtain ⟨w,X,x,Y,y,ne,tx,ty⟩ := t
  obtain ⟨V,v,n,tv⟩ : ∃ V ∈ M, U ≠ V ∧ Touch V T := by
    by_cases e : U = X
    · exact ⟨Y,y,e.symm ▸ ne,ty⟩
    exact ⟨X,x,e,tx⟩
  have close := close_two (sz _ u) tu tv
  have sc : U ∩ V ⊆ common M U := fun _ g =>
    mem_biUnion.mpr ⟨V,mem_filter.mpr ⟨mem_erase.mpr ⟨n.symm,v⟩,close⟩,g⟩
  have big : 2 ≤ (common M U).card := close.trans (card_le_card sc)
  have eq : U ∩ V = common M U := eq_of_subset_of_card_le sc (by omega)
  have fill : B = U \ common M U :=
    eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset common_subset,sz _ u];omega)
  apply (assigned_hit pk sz u v n w tu tv).mono
  rw [assign,if_pos close,fill,← eq]
  apply image_mono
  exact fun z g => mem_sdiff.mpr ⟨(mem_sdiff.mp g).1,fun k =>
    (mem_sdiff.mp g).2 (mem_inter.mp k).2⟩

def support (M : Family α) := M.biUnion id

theorem support_step (sz : Uniform 4 M) (u : U ∈ M)
    (out : U ∉ A) (old : (U ∩ support A).card ≥ 2)
    (strong : 2 ≤ A.card + 1 → insert U A = M → 3 ≤ (U ∩ support A).card)
    (le : (support A).card ≤ 2*A.card+2) :
    (support (insert U A)).card ≤ 2*(insert U A).card+2 ∧
    (insert U A = M → (support (insert U A)).card ≤ 2*(insert U A).card+1) := by
  have nA : 0 < A.card := by
    by_contra! emp
    have := card_eq_zero.mp (Nat.eq_zero_of_le_zero emp)
    rw [this] at old
    simp [support] at old
  have eq : support (insert U A) = U ∪ support A := by simp [support]
  rw [eq,card_insert_of_notMem out]
  have e := card_union_add_card_inter U (support A)
  have := sz _ u
  constructor
  · omega
  · intro hm
    have := strong (by omega) hm
    omega

theorem support_bound (sz : Uniform 4 M) (con : Linked M)
    (rows : DenseRows M) (non : M.Nonempty) : (support M).card ≤ 2*M.card+1 := by
  classical
  have no_one : ∀ U ∈ M, {U} ≠ M := by
    intro U u e
    have := rows _ u
    rw [← e] at this
    simp [common] at this
  let Allow := fun A : Family α => A.Nonempty ∧ (support A).card ≤ 2*A.card+2 ∧
    (A = M → (support A).card ≤ 2*A.card+1)
  let candidates := M.powerset.filter Allow
  have ex : candidates.Nonempty := by
    obtain ⟨U,u⟩ := non
    refine ⟨{U},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr u),
      singleton_nonempty _,?_,fun e => (no_one U u e).elim⟩⟩
    simp [support,sz _ u]
  obtain ⟨A,a,top⟩ := exists_max_image candidates card ex
  obtain ⟨sub,ne,weight,endpt⟩ := mem_filter.mp a
  have am := mem_powerset.mp sub
  by_cases full : A = M
  · exact full ▸ endpt full
  have rest : (M \ A).Nonempty := sdiff_nonempty.mpr (fun inc => full (Subset.antisymm am inc))
  have cross : ¬Distant A (M \ A) := fun sep =>
    con ⟨A,M \ A,(union_sdiff_of_subset am).symm,ne,rest,sep⟩
  unfold Distant at cross
  push Not at cross
  obtain ⟨V,v,U,u,far⟩ := cross
  obtain ⟨um,out⟩ := mem_sdiff.mp u
  have old : (U ∩ support A).card ≥ 2 := by
    rw [inter_comm] at far
    exact le_trans far (card_le_card (inter_subset_inter (Subset.refl _)
      (subset_biUnion_of_mem id v)))
  have after : 2 ≤ A.card + 1 → insert U A = M → 3 ≤ (U ∩ support A).card := by
    intro _ e
    apply (rows U um).trans
    apply card_le_card
    intro x g
    obtain ⟨W,w,hit⟩ := mem_biUnion.mp g
    have ww := (mem_filter.mp w).1
    rw [← e,erase_insert out] at ww
    exact mem_inter.mpr ⟨(mem_inter.mp hit).1,mem_biUnion.mpr ⟨W,ww,(mem_inter.mp hit).2⟩⟩
  have valid : insert U A ∈ candidates := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset um am),insert_nonempty _ _,support_step sz um out old after weight⟩
  have high := top _ valid
  rw [card_insert_of_notMem out] at high
  omega

end Sauer.Small
