import PhaseTwo.CanonicalRational
import PhaseTwo.ABGeometricDetect
import CharTwo.BarScalarRational

/-!
# Geometric characterization of the rational structure on the canonical module

Equivariance with the geometric dual of top local cohomology determines a
coaction uniquely even when rational points over the ground field are sparse.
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

theorem decode_apply (hw : Generates w) (a : i+p = j) (b : U.space i) :
    decode hw a (hw.equivTo i j a b) = b.val :=
  congrArg Subtype.val ((hw.equivTo i j a).symm_apply_apply b)

theorem decode_action (h : Graded U X) (hw : Generates w)
    (hg : ∀ g, h.omegaAction D p g w = w) (a : i+p = j) (g : G.Point K)
    (x : Omega U D j) :
    decode hw a (h.omegaAction D j g x) = X.act g (decode hw a x) := by
  subst j
  obtain ⟨b,rfl⟩ := (hw.equiv i).surjective x
  change decode hw _ (h.omegaAction D (i+p) g (omegaMul b w)) =
    X.act g (decode hw (i := i) rfl (hw.equivTo i (i+p) rfl b))
  rw [Graded.omegaAction_scale,hg,decode_apply]
  exact decode_apply hw (i := i) rfl (h.scalar g i b)

theorem decode_change (h : Scalar.Extends K L e) (hw : Generates w)
    (hz : Generates z) (a : i+p = j)
    (T : L ⊗[K] Omega U D j →ₗ[L] Omega V D j)
    (ht : ∀ b : U.space i, ∃ c : V.space i,
      c.val = e b.val ∧ T ((1 : L) ⊗ₜ[K] omegaMulTo b a w) = omegaMulTo c a z)
    (x : L ⊗[K] Omega U D j) :
    decode hz a (T x) = h.equiv ((decode hw a).baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s x =>
    obtain ⟨b,rfl⟩ := (hw.equivTo i j a).surjective x
    obtain ⟨c,hc,htc⟩ := ht b
    rw [← Generates.equivTo_apply hw,← Generates.equivTo_apply hz] at htc
    rw [show s ⊗ₜ[K] hw.equivTo i j a b = s • ((1 : L) ⊗ₜ[K] hw.equivTo i j a b) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
    rw [map_smul,htc,map_smul,decode_apply,hc,map_smul,LinearMap.baseChange_tmul,
      decode_apply,map_smul,h.equiv_one]

theorem change_injective (h : Scalar.Extends K L e) (hw : Generates w)
    (hz : Generates z) (a : i+p = j)
    (T : L ⊗[K] Omega U D j →ₗ[L] Omega V D j)
    (ht : ∀ x, decode hz a (T x) = h.equiv ((decode hw a).baseChange L x)) :
    Function.Injective T := by
  intro x y hxy
  apply Representation.injective_test L (decode_injective hw a)
  apply h.equiv.injective
  rw [← ht,← ht,hxy]

theorem geometric_action (h : Scalar.Extends K L e) (hY : Graded V Y)
    (hw : Generates w) (hz : Generates z) (hg : ∀ g, hY.omegaAction D p g z = z)
    (a : i+p = j) (hZ : Z.Intertwines X.rep (decode hw a))
    (hF : ∀ (g : (G.extendField L).Point L) x,
      h.equiv (X.rep.onTest L (G.restrictPoint L L g) x) = Y.act g (h.equiv x))
    (T : L ⊗[K] Omega U D j →ₗ[L] Omega V D j)
    (ht : ∀ x, decode hz a (T x) = h.equiv ((decode hw a).baseChange L x))
    (g : (G.extendField L).Point L) (x : L ⊗[K] Omega U D j) :
    T (Z.onTest L (G.restrictPoint L L g) x) = hY.omegaAction D j g (T x) := by
  apply decode_injective hz a
  rw [ht,← (Representation.intertwines_test _ _ _).mp hZ L,hF,
    decode_action hY hz hg,ht]

theorem geometric_unique (sep : (G.extendField L).separating)
    {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module L N]
    {V W : G.Representation M} (T : L ⊗[K] M →ₗ[L] N) (ht : Function.Injective T)
    (he : ∀ (g : (G.extendField L).Point L) x,
      T (V.onTest L (G.restrictPoint L L g) x) = T (W.onTest L (G.restrictPoint L L g) x)) :
    V = W := by
  apply Bar.FiniteGroup.Comodule.ext
  intro x
  apply ABGeometric.detect sep
  intro g
  obtain ⟨g,rfl⟩ := (G.restrictPoint L L).surjective g
  have h := ht (he g ((1 : L) ⊗ₜ[K] x))
  rwa [Representation.onTest_tmul,Representation.onTest_tmul,one_smul,one_smul] at h

end PhaseTwo.CanonicalField
