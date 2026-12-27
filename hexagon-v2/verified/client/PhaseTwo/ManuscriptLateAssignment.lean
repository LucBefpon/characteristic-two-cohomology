import PhaseTwo.ManuscriptLateWeightedFrame

/-! # Proposition 12.1, the unique least-weight term in a flag minor -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open CharTwo.ExtensionA204.ConcreteExamples Polynomial
variable {n r m : ℕ} {I H : Col n}

namespace Frame
variable (a : Fin m → Letter n) (b : Fin m → Fin n)

def order (σ : Equiv.Perm (Fin m)) : ℕ := ∑ i, weight (a (σ i)) (b i)

theorem invert {σ : Equiv.Perm (Fin m)} (hσ : σ ≠ 1) :
    ∃ i j, i < j ∧ σ j < σ i := by
  by_contra! h
  have hm : StrictMono σ := fun i j hij => lt_of_le_of_ne (h i j hij) (σ.injective.ne hij.ne)
  exact hσ (Equiv.ext fun i => congrFun hm.eq_id i)

theorem exchange_order (ha : StrictMono a) (hb : StrictMono b)
    (σ : Equiv.Perm (Fin m)) (hσ : σ ≠ 1) :
    ∃ τ : Equiv.Perm (Fin m), order a b τ < order a b σ := by
  obtain ⟨i,j,hij,hji⟩ := invert hσ
  let τ := (Equiv.swap i j).trans σ
  have hh : weight (a (σ j)) (b i) + weight (a (σ i)) (b j) <
      weight (a (σ i)) (b i) + weight (a (σ j)) (b j) := by
    have ha' : (a (σ j)).val < (a (σ i)).val := ha hji
    have hb' : (b i).val < (b j).val := hb hij
    have he : n-(b j).val < n-(b i).val := by omega
    unfold weight
    nlinarith
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.ne.symm,mem_univ _⟩
  have hrest :
      ∑ k ∈ (univ.erase i).erase j, weight (a (τ k)) (b k) =
      ∑ k ∈ (univ.erase i).erase j, weight (a (σ k)) (b k) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hj,hk'⟩ := mem_erase.mp hk
    rw [show τ k = σ k from congrArg σ (Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hk').1 hj)]
  refine ⟨τ,?_⟩
  unfold order
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj,hrest,
    show τ i = σ j from congrArg σ (Equiv.swap_apply_left _ _),
    show τ j = σ i from congrArg σ (Equiv.swap_apply_right _ _)]
  conv => rhs; rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj]
  omega

theorem least (ha : StrictMono a) (hb : StrictMono b)
    (σ : Equiv.Perm (Fin m)) (hσ : σ ≠ 1) : order a b 1 < order a b σ := by
  obtain ⟨τ,_,hτ⟩ := exists_min_image univ (order a b) ⟨1,mem_univ _⟩
  have he : τ = 1 := by
    by_contra hn
    obtain ⟨μ,hμ⟩ := exchange_order a b ha hb τ hn
    exact hμ.not_ge (hτ μ (mem_univ _))
  subst τ
  obtain ⟨μ,hμ⟩ := exchange_order a b ha hb σ hσ
  exact (hτ μ (mem_univ _)).trans_lt hμ

theorem diagonal (ha : StrictMono a) (hb : StrictMono b)
    (u : Letter n → Fin n → R) (hu : ∀ i, b i ≤ idx (a i)) :
    Initial ((weighted u).submatrix a b).det (∑ i, weight (a i) (b i))
      (∏ i, u (a i) (b i)) := by
  rw [Matrix.det_apply']
  refine Initial.selected (mem_univ (1 : Equiv.Perm (Fin m))) ?_ ?_
  · simp only [map_one,Units.val_one,Int.cast_one,one_mul,Equiv.Perm.one_apply,Matrix.submatrix_apply]
    apply Initial.prod
    intro i _
    simpa only [leading,ite_eq_left (hu i)] using entry u (a i) (b i)
  intro σ _ hσ
  rw [mul_comm]
  have hh := Initial.prod (s := univ) (fun i _ => entry u (a (σ i)) (b i))
  exact hh.shift _ (least a b ha hb σ hσ)

end Frame

end
end PhaseTwo.ManuscriptLate.Minors
