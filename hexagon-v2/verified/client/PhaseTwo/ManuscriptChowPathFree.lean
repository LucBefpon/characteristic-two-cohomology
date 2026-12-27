import PhaseTwo.ManuscriptChowLinear

/-!
# Generic freeness after restriction to a path
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open CharTwo.OrbitOpen
variable [Algebra R A] [Algebra R B] [IsDomain B] {I : Type} {v : I → A} {s : R}

theorem independent_along (B : Type) [CommRing B] [IsDomain B] [Algebra R B]
    (h : ∀ x, ∃ n : ℕ, s^n • x ∈ Submodule.span R (Set.range v))
    (hs : algebraMap R B s ≠ 0) (hv : LinearIndependent R v) :
    LinearIndependent B (fun j => (1 : B) ⊗ₜ[R] v j) := by
  let E := FractionRing B
  let W := Submodule.span R (Set.range v)
  have hs' : algebraMap R E s ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R B E]
    exact (map_ne_zero_iff _ (IsFractionRing.injective B E)).mpr hs
  refine linearIndependent_iff'.mpr fun t c he i hi => ?_
  let π : W →ₗ[R] E := (Algebra.linearMap R E).comp ((Finsupp.lapply i).comp hv.repr)
  obtain ⟨g,hg⟩ := extend_linear W π h hs'
  have h' (j : I) : g (v j) = if j = i then 1 else 0 := by
    let w : W := ⟨v j,Submodule.subset_span ⟨j,rfl⟩⟩
    rw [show g (v j) = π w from hg w]
    change algebraMap R E ((hv.repr w) i) = _
    rw [hv.repr_eq_single j w rfl,Finsupp.single_apply]
    split <;> simp
  have hz := congrArg (LinearMap.liftBaseChange B g) he
  rw [map_sum,map_zero] at hz
  simp only [map_smul,LinearMap.liftBaseChange_one_tmul,h',smul_ite,smul_zero,
    Finset.sum_ite_eq',ite_eq_left hi] at hz
  rw [Algebra.smul_def,mul_one] at hz
  exact (map_eq_zero_iff _ (IsFractionRing.injective B E)).mp hz

theorem span_along (B : Type) [CommRing B] [Algebra R B]
    (h : ∀ x, ∃ n : ℕ, s^n • x ∈ Submodule.span R (Set.range v)) (y : B ⊗[R] A) :
    ∃ n : ℕ, (algebraMap R B s)^n • y ∈
      Submodule.span B (Set.range fun j => (1 : B) ⊗ₜ[R] v j) := by
  let m : A →ₐ[R] B ⊗[R] A := Algebra.TensorProduct.includeRight
  let W := Submodule.span B (Set.range (m ∘ v))
  change y ∈ saturation (algebraMap R B s) W
  induction y using TensorProduct.inductionOn with
  | add _ _ hu hv => exact Submodule.add_mem _ hu hv
  | tmul b a =>
    obtain ⟨n,hn⟩ := h a
    have he (r : R) (x : A) : m (r • x) = algebraMap R B r • m x := by
      rw [map_smul,algebraMap_smul]
    have hi := send_span (algebraMap R B) m.toRingHom he hn
    change m (s^n • a) ∈ W at hi
    rw [he,map_pow] at hi
    have hh : m a ∈ saturation (algebraMap R B s) W := ⟨n,hi⟩
    simpa only [m,Algebra.TensorProduct.includeRight_apply,TensorProduct.smul_tmul',
      smul_eq_mul,mul_one] using (saturation (algebraMap R B s) W).smul_mem b hh

theorem torsion_along (B : Type) [CommRing B] [IsDomain B] [Algebra R B]
    (h : BasisOn R A s) (hs : algebraMap R B s ≠ 0)
    {b : B} (hb : b ≠ 0) (x : B ⊗[R] A) (hx : b • x = 0) :
    ∃ n : ℕ, (algebraMap R B s)^n • x = 0 := by
  obtain ⟨J,u,hu,hw⟩ := h
  have hi := independent_along B hw hs hu
  obtain ⟨n,hn⟩ := span_along B hw x
  rw [← Finsupp.range_linearCombination] at hn
  obtain ⟨c,hc⟩ := hn
  let f := Finsupp.linearCombination B (fun j => (1 : B) ⊗ₜ[R] u j)
  have hinj : Function.Injective f := hi
  have he : f (b • c) = f 0 := by
    rw [map_smul,map_zero,show f c = _ from hc,smul_comm,hx,smul_zero]
  refine ⟨n,?_⟩
  rw [← hc,(smul_eq_zero.mp (hinj he)).resolve_left hb,map_zero]

end
end PhaseTwo.ManuscriptChow
