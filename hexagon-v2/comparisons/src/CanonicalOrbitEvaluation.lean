import CanonicalOrbitTrace

/-!
# Evaluation on all components of canonical sections

A perfect relative pairing sends a canonical section to a linear map
into the base canonical module. The degree shift of evaluation is the
degree of the argument, including on mixed sections.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality CharTwo.Vertex.Injective
open PhaseTwo.ManuscriptVolume (Perfect)
set_option autoImplicit false
set_option maxHeartbeats 540000

variable {K B R σ : Type} [Field K] [CommRing B] [CommRing R] [Algebra K B] [Algebra K R]
    [Algebra B R] [Fintype σ] {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K B ℤ}
    {m n : ℕ} {j e : ℤ} {v : Omega V n e} {w : Omega U n j}

def postEquiv {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
    (R : Type) [CommRing R] [Algebra B R] (e : M ≃ₗ[B] N) :
    Coind B R M ≃ₗ[R] Coind B R N :=
  LinearEquiv.ofLinearMap (Coind.post R e.toLinearMap) (Coind.post R e.symm.toLinearMap)
    (LinearMap.ext fun x => Coind.ext fun z => e.apply_symm_apply (x z))
    (LinearMap.ext fun x => Coind.ext fun z => e.symm_apply_apply (x z))

theorem section_fraction {r : σ → R} [IsNoetherianRing R]
    (M : Residues U r Finset.univ m n) (L : Internal U)
    (hs : Vertex.Free.System K (Degree U) m r) (hw : Generates w)
    (a : R) (q : ℤ) (l : ℕ) (x : R) :
    (hw.sectionsEquiv L a).val q (fraction M L hs l (-q) x) =
      w (fraction M L hs l (-j) (L.proj (q-j) a*x)) := by
  obtain ⟨i,rfl⟩ : ∃ i, q = i+j := ⟨q-j,(sub_add_cancel _ _).symm⟩
  rw [hw.sectionsEquiv_component,omegaMul,LinearMap.comp_apply,fraction_mul,add_sub_cancel_right]
  rfl

theorem relative_projection (T : Internal V) (L : Internal U)
    {t : R →ₗ[B] B} (hd : ∀ i z, z ∈ U.space i → t z ∈ V.space (i-(e-j)))
    {i : ℤ} {z : R} (hz : z ∈ U.space i) (a : R) (q : ℤ) :
    T.proj (i+q-e) (t (z*a)) = t (z*L.proj (q-j) a) := by
  obtain ⟨I,hI⟩ := L.decompose a
  rw [← hI,Finset.mul_sum,map_sum,map_sum,map_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [T.on_pure (hd _ _ (U.mul hz (L.homogeneous b a))),L.on_pure (L.homogeneous b a)]
  split
  · rw [ite_eq_left (by omega)]
  rw [ite_eq_right (by omega),mul_zero,map_zero]

theorem evaluation (T : Internal V) (L : Internal U) (hv : Generates v) (hw : Generates w)
    {t : R →ₗ[B] B} (ht : Perfect t) :
    letI := hw.sectionModule L
    letI := hv.sectionModule T
    ∃ Φ : sections U n ≃ₗ[R] Coind B R (sections V n),
      ∀ a z, Φ (hw.sectionsEquiv L a) z = hv.sectionsEquiv T (t (z*a)) := by
  let := hw.sectionModule L
  let := hv.sectionModule T
  let e := hw.moduleEquiv L
  let f := ht.equiv.trans (postEquiv (B := B) (M := B) (N := ↥(sections V n)) R (hv.moduleEquiv T))
  refine ⟨e.symm.trans f,?_⟩
  intro a z
  change f (e.symm (e a)) z = _
  rw [e.symm_apply_apply]
  rfl

#print axioms CanonicalOrbit.section_fraction
#print axioms CanonicalOrbit.relative_projection
#print axioms CanonicalOrbit.evaluation

end CanonicalOrbit
end
