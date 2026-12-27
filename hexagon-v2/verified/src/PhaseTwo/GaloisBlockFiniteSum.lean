import PhaseTwo.GaloisBlockInternal

/-! # Actual range of the sum of finitely many mutually orthogonal projectors -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K M I : Type} [Field K] [AddCommGroup M] [Module K M]
    (p : I → Module.End K M)
    (idem : ∀ i, (p i).comp (p i) = p i)
    (orth : ∀ {i j}, i ≠ j → (p i).comp (p j) = 0)
    (sep : ∀ {x y}, (∀ i, p i x = p i y) → x = y)
    (fin : ∀ x, (Function.support fun i => p i x).Finite)


include idem orth

theorem component_sum (S : Finset I) (i : I) (hi : i ∈ S) (x : M) :
    p i ((∑ j ∈ S, p j) x) = p i x := by
  rw [LinearMap.sum_apply,map_sum,Finset.sum_eq_single_of_mem i hi]
  · exact LinearMap.congr_fun (idem i) x
  exact fun j _ h => LinearMap.congr_fun (orth h.symm) x

theorem sum_component (S : Finset I) (i : I) (hi : i ∈ S) (x : M) :
    (∑ j ∈ S, p j) (p i x) = p i x := by
  rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem i hi]
  · exact LinearMap.congr_fun (idem i) x
  exact fun j _ h => LinearMap.congr_fun (orth h) x

theorem finite_range (S : Finset I) : LinearMap.range (∑ j ∈ S, p j) =
    S.sup (fun j => LinearMap.range (p j)) := by
  refine le_antisymm ?_ (Finset.sup_le fun i hi => ?_)
  · rintro _ ⟨x,rfl⟩
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i hi =>
      (Finset.le_sup (f := fun j => LinearMap.range (p j)) hi) ⟨x,rfl⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨p i x,sum_component p idem orth S i hi x⟩

theorem finite_sum_idem (S : Finset I) : (∑ j ∈ S, p j).comp (∑ j ∈ S, p j) =
    (∑ j ∈ S, p j) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← LinearMap.sum_apply]
  exact component_sum p idem orth S i hi x

theorem finite_split (S : Finset I) (x : LinearMap.range (∑ j ∈ S, p j)) :
    (∑ i : S, p i.val x.val) = x.val := by
  obtain ⟨t,ht⟩ := x.property
  rw [← ht]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => component_sum p idem orth S i.val i.property t)) ?_
  rw [LinearMap.sum_apply]
  exact Finset.sum_attach S (fun i => p i t)
end
end PhaseTwo.GaloisBlock
