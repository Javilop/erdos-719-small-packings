import RowPrice

/- From the prices of labelled faces to the two cover checks. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Small
variable {α : Type*} [DecidableEq α] {F M : Family α} {U B : Finset α}
    {h : Family α → ℕ} {r c : ℕ}

theorem buy (price : Price h M U B c)
    (low : Chosen h F M) (sz : Uniform (r+1) F) (u : U ∈ M) :
    ∃ C : Family α, Uniform r C ∧ C.card ≤ c ∧ labels U B ⊆ C ∧
      Pays C U ∧ ∀ P, Private M F U P → Pays C P := by
  obtain ⟨D,d,cov,ct⟩ := pay_debt price low sz u
  let L := labels U B
  have ts : L.card ≤ B.card := card_image_le
  have pay : ∀ X ∈ debt F M U B, Pays (L ∪ D) X :=
    fun X x => Pays.mono (cov X x) subset_union_right
  refine ⟨L ∪ D,?_,(card_union_le L D).trans ((Nat.add_le_add_right ts _).trans ct),
    subset_union_left,?_,?_⟩
  · intro E e
    rcases mem_union.mp e with l|m
    · obtain ⟨x,xb,rfl⟩ := mem_image.mp l
      rw [card_erase_of_mem (price.inside xb),sz _ (low.1.1 u)]
      omega
    · exact d _ m
  · rcases B.eq_empty_or_nonempty with emp|⟨x,xb⟩
    · exact pay _ (by simp [debt,emp])
    exact ⟨U.erase x,mem_union_left _ (mem_image_of_mem (erase U) xb),erase_subset _ _⟩
  · intro P p
    by_cases ok : Pays (labels U B) P
    · exact ok.mono subset_union_left
    apply pay
    have mem : P ∈ pending F M U (labels U B) := mem_pending.mpr ⟨p,ok⟩
    simp only [debt]
    split
    · exact mem_insert_of_mem mem
    · exact mem

def Connector (M : Family α) (T : Finset α) : Prop :=
  T.card = 4 ∧ ∃ U ∈ M, ∃ V ∈ M, U ≠ V ∧ Touch U T ∧ Touch V T

def Peel (h : Family α → ℕ) (M : Family α) : Prop :=
  ∃ U ∈ M, ∃ B, Price h M U B 3 ∧
   ∀ T, Connector M T → Touch U T → Pays (labels U B) T

def AllRows (h : Family α → ℕ) (M : Family α) : Prop :=
  ∃ (B : Finset α → Finset α) (p : Finset α → ℕ),
    (∀ U ∈ M, Price h M U (B U) (p U)) ∧ (∑ U ∈ M, p U) ≤ 3*M.card ∧
    ∀ T, Connector M T → ∃ U ∈ M, Pays (labels U (B U)) T

theorem trichotomy (maxi : MaximalSize F M) (sz : Uniform 4 F)
    (u : U ∈ M) {T : Finset α} (t : T ∈ F) (meet : Touch U T) :
    U = T ∨ Private M F U T ∨ Connector M T := by
  by_cases eq : U = T
  · exact Or.inl eq
  by_cases alt : ∃ V ∈ M, U ≠ V ∧ Touch V T
  · obtain ⟨V,v,n,a⟩ := alt
    exact Or.inr (Or.inr ⟨sz _ t,U,u,V,v,n,meet,a⟩)
  push Not at alt
  exact Or.inr (Or.inl ⟨t,fun z => eq (maxi.2.1 U u T z meet),meet,fun V v y =>
    Classical.byContradiction fun neq => alt V v (Ne.symm neq) y⟩)

theorem AllRows.cover (ok : AllRows h M) (low : Chosen h F M) (sz : Uniform 4 F) :
    Paid 3 F := by
  classical
  obtain ⟨B,p,cost,total,hits⟩ := ok
  have row := fun U u => buy (r := 3) (cost U u) low sz u
  choose! C cc ct cl co cp using row
  let K := M.biUnion C
  have small : ∀ U ∈ M, C U ⊆ K := fun _ u => subset_biUnion_of_mem C u
  refine ⟨M,low.1.1,low.1.2.1,K,?_,?_,?_⟩
  · intro E e
    obtain ⟨U,u,incl⟩ := mem_biUnion.mp e
    exact cc _ u _ incl
  · intro T t
    obtain ⟨U,u,meet⟩ := low.1.hit t
    rcases trichotomy low.1 sz u t meet with rfl|priv|conn
    · exact (co U u).mono (small U u)
    · exact (cp U u T priv).mono (small U u)
    · obtain ⟨V,v,pay⟩ := hits T conn
      exact pay.mono ((cl V v).trans (small V v))
  · exact card_biUnion_le.trans ((sum_le_sum ct).trans total)

theorem Peel.cover (ok : Peel h M) (low : Chosen h F M) (sz : Uniform 4 F)
    (ih : ∀ A : Family α, Uniform 4 A →
      (∀ N ⊆ A, Packed N → N.card < M.card) → Paid 3 A) : Paid 3 F := by
  classical
  obtain ⟨U,u,B,cost,hits⟩ := ok
  obtain ⟨C,c,ct,cl,co,cp⟩ := buy (r := 3) cost low sz u
  let A := F.filter fun T => ¬Touch U T
  have sub : A ⊆ F := filter_subset _ _
  have smaller : ∀ N ⊆ A, Packed N → N.card < M.card := by
    intro N n pn
    have separate : ∀ V ∈ N, ¬Touch V U :=
      fun V v y => (mem_filter.mp (n v)).2 y.symm
    have out : U ∉ N := fun x => separate _ x (self_touch _)
    have bound := low.1.2.2 (insert U N) (insert_subset (low.1.1 u) (n.trans sub))
      (pn.add separate)
    rw [card_insert_of_notMem out] at bound
    omega
  obtain ⟨N,n,pn,D,d,dc,dt⟩ := ih A (fun T t => sz T (sub t)) smaller
  refine ⟨M,low.1.1,low.1.2.1,C ∪ D,?_,?_,?_⟩
  · intro T t
    exact (mem_union.mp t).elim (c T) (d T)
  · intro T t
    by_cases y : Touch U T
    · apply Pays.mono _ subset_union_left
      rcases trichotomy low.1 sz u t y with rfl|p|w
      · exact co
      · exact cp _ p
      · exact (hits _ w y).mono cl
    exact Pays.mono (dc T (mem_filter.mpr ⟨t,y⟩)) subset_union_right
  · have := smaller N n pn
    exact (card_union_le C D).trans (by omega)

end Sauer.Small
