import CharTwo.SymbolCanonicalLocal
import CharTwo.CupCanonical

/-!
# Equivariant comparison of graded canonical modules

Dualizing the inverse comparison on local cohomology gives a covariant
equivalence which preserves multiplication, invariant generators, and
their degrees. Neither finiteness of the graded pieces nor any
characteristic bound is needed for the comparison itself.
-/
namespace CharTwo.Canonical
noncomputable section
set_option autoImplicit false
variable {K A R S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K S ℤ} {W : IndexedAlgebra K T ℤ}
  {G : AffineGroup K A} {X : G.AlgebraAction R} {Y : G.AlgebraAction S}

def Graded.FixedGenerator (hx : Graded U X) (D : ℕ) (p : ℤ) : Prop :=
  ∃ w : Omega U D p, Generates w ∧ ∀ g : G.Point K, hx.omegaAction D p g w = w

namespace GradingEquiv
variable (d : GradingEquiv U V)

def omegaEquiv (D : ℕ) (p : ℤ) : Omega U D p ≃ₗ[K] Omega V D p where
  toFun w := w.comp (d.symm.localMap D (-p))
  invFun w := w.comp (d.localMap D (-p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := LinearMap.ext fun z => congrArg w (d.localMap_left_inv D (-p) z)
  right_inv w := LinearMap.ext fun z => congrArg w (d.symm.localMap_left_inv D (-p) z)

theorem omegaEquiv_apply (D : ℕ) (p : ℤ) (w : Omega U D p) (x : LocalCohomology V D (-p)) :
    d.omegaEquiv D p w x = w (d.symm.localMap D (-p) x) := rfl

theorem omegaEquiv_refl (D : ℕ) (p : ℤ) (w : Omega U D p) :
    (refl U).omegaEquiv D p w = w :=
  LinearMap.ext fun z => congrArg w (localMap_refl D (-p) z)

theorem omegaEquiv_trans (f : GradingEquiv V W) (D : ℕ) (p : ℤ) (w : Omega U D p) :
    (d.trans f).omegaEquiv D p w = f.omegaEquiv D p (d.omegaEquiv D p w) :=
  LinearMap.ext fun z => congrArg w (f.symm.localMap_trans d.symm D (-p) z)

theorem omegaEquiv_mul {D : ℕ} {p i : ℤ} (a : U.space i) (w : Omega U D p) :
    d.omegaEquiv D (i+p) (omegaMul a w) = omegaMul (d.pieceEquiv i a) (d.omegaEquiv D p w) := by
  apply LinearMap.ext
  intro z
  have he : i + -(i+p) = -p := by omega
  change w (localMul D a he (d.symm.localMap D (-(i+p)) z)) =
    w (d.symm.localMap D (-p) (localMul D (d.pieceEquiv i a) he z))
  rw [d.symm.localMap_mul, show d.symm.pieceEquiv i (d.pieceEquiv i a) = a from
    (d.pieceEquiv i).symm_apply_apply a]

theorem generates {D : ℕ} {p : ℤ} {w : Omega U D p} (hw : Generates w) :
    Generates (d.omegaEquiv D p w) := by
  intro i
  let f := ((d.pieceEquiv i).symm.trans (hw.equiv i)).trans (d.omegaEquiv D (i+p))
  have hf : (fun a : V.space i => omegaMul a (d.omegaEquiv D p w)) = f := by
    funext a
    change omegaMul a _ = d.omegaEquiv D (i+p) (omegaMul ((d.pieceEquiv i).symm a) w)
    rw [d.omegaEquiv_mul, LinearEquiv.apply_symm_apply]
  rw [hf]
  exact f.bijective

theorem generates_iff {D : ℕ} {p : ℤ} (w : Omega U D p) :
    Generates (d.omegaEquiv D p w) ↔ Generates w := by
  refine ⟨fun h => ?_, d.generates⟩
  rw [← (d.omegaEquiv D p).symm_apply_apply w]
  exact d.symm.generates h

theorem act_symm (h : ∀ g a, Y.act g (d.e a) = d.e (X.act g a)) (g : G.Point K) (b : S) :
    X.act g (d.symm.e b) = d.symm.e (Y.act g b) := by
  apply d.e.injective
  change d.e (X.act g (d.e.symm b)) = d.e (d.e.symm (Y.act g b))
  rw [← h,d.e.apply_symm_apply,d.e.apply_symm_apply]

theorem omegaEquiv_action (hx : Graded U X) (hy : Graded V Y)
    (h : ∀ g a, Y.act g (d.e a) = d.e (X.act g a)) (g : G.Point K)
    (D : ℕ) (p : ℤ) (w : Omega U D p) :
    d.omegaEquiv D p (hx.omegaAction D p g w) = hy.omegaAction D p g (d.omegaEquiv D p w) :=
  LinearMap.ext fun z => congrArg w (d.symm.localMap_action hy hx (d.act_symm h) g⁻¹ D (-p) z).symm

theorem fixed_generator (hx : Graded U X) (hy : Graded V Y)
    (h : ∀ g a, Y.act g (d.e a) = d.e (X.act g a)) {D : ℕ} {p : ℤ}
    (hw : hx.FixedGenerator D p) : hy.FixedGenerator D p := by
  obtain ⟨w,hw,hg⟩ := hw
  refine ⟨_,d.generates hw,fun g => ?_⟩
  rw [← d.omegaEquiv_action hx hy h, hg]

theorem fixed_generator_iff (hx : Graded U X) (hy : Graded V Y)
    (h : ∀ g a, Y.act g (d.e a) = d.e (X.act g a)) (D : ℕ) (p : ℤ) :
    hy.FixedGenerator D p ↔ hx.FixedGenerator D p :=
  ⟨d.symm.fixed_generator hy hx (d.act_symm h), d.fixed_generator hx hy h⟩

end GradingEquiv
end
end CharTwo.Canonical
