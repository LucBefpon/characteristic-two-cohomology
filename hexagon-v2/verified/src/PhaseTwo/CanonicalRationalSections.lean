import PhaseTwo.CanonicalRationalUnique
import PhaseTwo.CanonicalDegrees
import CharTwo.SymbolCanonicalGlobal

/-!
# Field extension on the direct sum of canonical pieces

The formula using the inverse of multiplication is automatically compatible
with the given comparison on each dual local-cohomology group.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {D : ℕ} {p i j : ℤ} {w : Omega U D p}
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S} {V : IndexedAlgebra L S ℤ} {Y : (G.extendField L).AlgebraAction S}
    {z : Omega V D p} {Z : G.Representation (Omega U D j)}
variable {h : Scalar.Extends K L e} {W : G.Representation (sections U D)}
    {W' : (G.extendField L).Representation (sections V D)}

theorem Compatible.projection_base (c : Compatible h U V)
    (I : Internal U) (J : Internal V) (i : ℤ) (x : R) :
    (J.projection i (e x)).val = e (I.projection i x).val := by
  change J.proj i (e x) = e (I.proj i x)
  obtain ⟨s,hs⟩ := I.decompose x
  rw [← hs,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [J.on_pure (c.base (I.homogeneous j x)),I.on_pure (I.homogeneous j x)]
  split
  · rfl
  exact (map_zero _).symm

def sectionsChange (h : Scalar.Extends K L e) (I : Internal U) (J : Internal V)
    (hw : Generates w) (hz : Generates z) :
    L ⊗[K] sections U D ≃ₗ[L] sections V D :=
  (LinearEquiv.baseChange K L _ _ (hw.sectionsEquiv I).symm).trans
    (h.equiv.toLinearEquiv.trans (hz.sectionsEquiv J))

theorem sectionsChange_apply (h : Scalar.Extends K L e) (I : Internal U) (J : Internal V)
    (hw : Generates w) (hz : Generates z) (x : L ⊗[K] sections U D) :
    sectionsChange h I J hw hz x =
      hz.sectionsEquiv J (h.equiv ((hw.sectionsEquiv I).symm.toLinearMap.baseChange L x)) :=
  rfl

theorem sectionsChange_decode (h : Scalar.Extends K L e) (I : Internal U) (J : Internal V)
    (hw : Generates w) (hz : Generates z) (x : L ⊗[K] sections U D) :
    (hz.sectionsEquiv J).symm (sectionsChange h I J hw hz x) =
      h.equiv ((hw.sectionsEquiv I).symm.toLinearMap.baseChange L x) := by
  rw [sectionsChange_apply,LinearEquiv.symm_apply_apply]

theorem sectionsChange_component (c : Compatible h U V) (I : Internal U) (J : Internal V)
    (hw : Generates w) (hz : Generates z) (a : i+p = j)
    (T : L ⊗[K] Omega U D j →ₗ[L] Omega V D j)
    (ht : ∀ b : U.space i, ∃ d : V.space i,
      d.val = e b.val ∧ T ((1 : L) ⊗ₜ[K] omegaMulTo b a w) = omegaMulTo d a z)
    (x : L ⊗[K] sections U D) :
    sectionEval V D j (sectionsChange h I J hw hz x) =
      T ((sectionEval U D j).baseChange L x) := by
  subst j
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s x =>
    obtain ⟨x,rfl⟩ := (hw.sectionsEquiv I).surjective x
    obtain ⟨d,hd,hd'⟩ := ht (I.projection i x)
    have hv : d = J.projection i (e x) := Subtype.ext
      (hd.trans (c.projection_base I J i x).symm)
    subst d
    rw [show s ⊗ₜ[K] hw.sectionsEquiv I x = s • ((1 : L) ⊗ₜ[K] hw.sectionsEquiv I x) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
    rw [map_smul,map_smul,map_smul,map_smul,sectionsChange_apply,
      LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,h.equiv_one]
    congr 1
    change (hz.sectionsEquiv J (e x)).val (i+p) =
      T ((1 : L) ⊗ₜ[K] (hw.sectionsEquiv I x).val (i+p))
    rw [hz.sectionsEquiv_component,hw.sectionsEquiv_component]
    exact hd'.symm

end PhaseTwo.CanonicalField
