import Divisions

/- A minimum over *all* maximum packings forces a simultaneous lower bound
   on the levels of the one-row replacements. -/
set_option autoImplicit false
open Finset
namespace Sauer.Small
variable {α : Type*} [DecidableEq α] {F M : Family α} {U P : Finset α}
    {h : Family α → ℕ} {k : ℕ}

def Chosen (h : Family α → ℕ) (F M : Family α) : Prop :=
  MaximalSize F M ∧ ∀ N, MaximalSize F N → h M ≤ h N

theorem choose_low (F : Family α) (h : Family α → ℕ) :
    ∃ M, Chosen h F M := by
  classical
  let S := F.powerset.filter (MaximalSize F)
  obtain ⟨M,hm⟩ := pack_exists F
  have t : S.Nonempty := ⟨M,mem_filter.mpr ⟨mem_powerset.mpr hm.1,hm⟩⟩
  obtain ⟨N,n,H⟩ := exists_min_image S h t
  exact ⟨N,(mem_filter.mp n).2,fun K pk =>
    H K (mem_filter.mpr ⟨mem_powerset.mpr pk.1,pk⟩)⟩

def replaceRow (M : Family α) (U P : Finset α) :=
  insert P (M.erase U)

theorem exchange (pk : MaximalSize F M) (u : U ∈ M) (p : Private M F U P) :
    MaximalSize F (replaceRow M U P) := by
  have p0 : Packed (M.erase U) :=
    fun _ x _ y => pk.2.1 _ (mem_of_mem_erase x) _ (mem_of_mem_erase y)
  refine ⟨insert_subset p.mem ((erase_subset U M).trans pk.1),p0.add p.clear,?_⟩
  intro N n pn
  have out : P ∉ M.erase U := fun t => p.out (mem_of_mem_erase t)
  have := pk.2.2 _ n pn
  rw [replaceRow,card_insert_of_notMem out,card_erase_of_mem u]
  have := card_pos.mpr (show M.Nonempty from ⟨U,u⟩)
  omega

noncomputable def options (h : Family α → ℕ) (M : Family α) (U : Finset α)
    (v : α) : Finset α := by
  classical
  exact U.filter fun x =>
    let N := replaceRow M U (insert v (U.erase x))
    Packed N ∧ N.card = M.card ∧ h M ≤ h N

theorem option_of_private (low : Chosen h F M) (sz : Uniform k F)
    (u : U ∈ M) (p : Private M F U P)
    {x v : α} (xu : x ∈ U) (xp : x ∉ P) (vp : v ∈ P) (vu : v ∉ U) :
    x ∈ options h M U v := by
  classical
  have pk := low.1
  have s := sz _ (pk.1 u)
  have eq : insert v (U.erase x) = P := by
    refine eq_of_subset_of_card_le (insert_subset vp (p.hit.side xu xp)) ?_
    have v0 : v ∉ U.erase x := fun z => vu (mem_of_mem_erase z)
    rw [card_insert_of_notMem v0,card_erase_of_mem xu,sz _ p.mem]
    have := card_pos.mpr (show U.Nonempty from ⟨x,xu⟩)
    omega
  have alt := exchange pk u p
  apply mem_filter.mpr
  refine ⟨xu,?_⟩
  rw [eq]
  exact ⟨alt.2.1,le_antisymm (pk.2.2 _ alt.1 alt.2.1)
    (alt.2.2 _ pk.1 pk.2.1),low.2 _ alt⟩

theorem common_outside (low : Chosen h F M) (sz : Uniform k F) (u : U ∈ M)
    (pos : (marks M F U).Nonempty) :
    ∃ v, v ∉ U ∧ marks M F U ⊆ options h M U v := by
  obtain ⟨x,xm⟩ := pos
  obtain ⟨xu,P,p,xp⟩ := marked.mp xm
  obtain ⟨v,vp,vu⟩ := vanish ((sz _ p.mem).trans (sz _ (low.1.1 u)).symm)
    (by intro eq; apply p.out; rwa [eq])
  refine ⟨v,vu,?_⟩
  intro y ym
  by_cases e : y = x
  · subst y
    exact option_of_private low sz u p xu xp vp vu
  obtain ⟨yu,Q,q,yq⟩ := marked.mp ym
  have yp := p.hit.keep xu xp yu e
  have vq := q.share low.1 u p yu yq yp vp vu
  exact option_of_private low sz u q yu yq vq vu

end Sauer.Small
