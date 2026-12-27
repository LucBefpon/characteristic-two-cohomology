import PhaseTwo.ManuscriptLateRootTableau

/-! # Proposition 12.1, straightening within a degree bound

Preserving the degree gives a finite list of possible initial orders
throughout the extraction of a polynomial square root.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}
variable {w v : Word n} {t j : ℕ}
variable {d : ℕ}

abbrev sumAt (K : Type) [Field K] (n r : ℕ) :=
  Finsupp.linearCombination K (productAt (r := r) (witness K n r))

def BoundedAt (d : ℕ) (g : Tableau n r →₀ K) : Prop :=
  ∀ x, g x ≠ 0 → degree x.val ≤ d

def capped (K : Type) [Field K] (n r d : ℕ) : Submodule K (Family n K) where
  carrier := {z | ∃ g, BoundedAt d g ∧ sumAt K n r g = z}
  zero_mem' := ⟨0,fun _ h => (h rfl).elim,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    refine ⟨g+h,?_,map_add _ _ _⟩
    intro x hx
    by_cases h' : g x = 0
    · exact hh x (fun e => hx (by rw [Finsupp.add_apply,h',e,add_zero]))
    exact hg x h'
  smul_mem' := by
    rintro c _ ⟨g,hg,rfl⟩
    refine ⟨c • g,?_,map_smul _ _ _⟩
    intro x hx
    exact hg x fun e => hx (by rw [Finsupp.smul_apply,e,smul_zero])

theorem standard_capped (K : Type) [Field K] (x : Tableau n r) (hd : degree x.val ≤ d) :
    productAt (witness K n r) x ∈ capped K n r d := by
  classical
  refine ⟨Finsupp.single x 1,?_,?_⟩
  · intro y hy
    have h : x = y := by
      by_contra hn
      exact hy (Finsupp.single_eq_of_ne (Ne.symm hn))
    exact h ▸ hd
  rw [sumAt,Finsupp.linearCombination_single,one_smul]

theorem value_capped (K : Type) [Field K] [CharP K 2] (hw : Legal w) (hd : degree w ≤ d) :
    value (witness K n r) w ∈ capped K n r d := by
  classical
  let Z := witness K n r
  let M := capped K n r d
  by_contra hn
  let s := (words n d).filter fun v => Legal v ∧ degree v ≤ d ∧ value Z v ∉ M
  have hs : w ∈ s := mem_filter.mpr ⟨mem_words w _ (hw.bounded.trans hd),hw,hd,hn⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image s quality ⟨w,hs⟩
  obtain ⟨_,hl,hb,hbad⟩ := mem_filter.mp hv
  have h : Worst Z M.toAddSubgroup v := by
    refine ⟨hl,hbad,fun u hu he h' => ?_⟩
    by_contra hn'
    have hd' : degree u ≤ d := he ▸ hb
    exact h'.quality_lt.not_ge (hm u (mem_filter.mpr
      ⟨mem_words u _ (hu.bounded.trans hd'),hu,hd',hn'⟩))
  obtain ⟨ht,hz,hr⟩ := witness_equations K n r
  have ho := List.isChain_iff_pairwise.mp (h.ordered ht)
  exact hbad (standard_capped K ⟨v,hl,h.good ht (by rw [ht,hz]) hr,ho⟩ hb)

theorem finite_bound (g : Tableau n r →₀ K) :
    sumAt K n r g ∈ capped K n r (g.support.sup fun x => degree x.val) := by
  exact ⟨g,fun x hx => le_sup (f := fun x => degree x.val) (Finsupp.mem_support_iff.mpr hx),rfl⟩

theorem exists_bound [CharP K 2] (z : RankRing K n r) :
    ∃ d, frameMap K n r z ∈ capped K n r d := by
  let := ordinary_domain K n r
  let := charP_of_injective_algebraMap (algebraMap K (RankRing K n r)).injective 2
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (rankIdeal K n r) z
  have h := polynomial_span (proj K n r) (r := r)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha) a
  obtain ⟨g,hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  have he : frameMap K n r (proj K n r a) = sumAt K n r g := by
    rw [← hg,sumAt,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,map_sum,map_smul,frame_product]
  rw [he]
  exact ⟨_,finite_bound g⟩

end
end PhaseTwo.ManuscriptLate.Minors
