import PhaseTwo.ManuscriptLateSmallForm

/-! # Corollary 12.4, the three tensor realizations of the vector maps -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

structure Realization (n : ℕ) (alt : Bool) (s : ℕ) (R : Type) [CommRing R] where
  e : Space n alt R →ₗ[R] M s R
  inj : Function.Injective e
  radical : ∀ i : Tail alt, e (Pi.single (.inr i) 1) = sympJ R s
  norm : ∀ x, (e x).det ^ 2 = SO.form x ^ (2 * (s : ℕ))

namespace Realization
variable (E : Realization n alt s R) {g h : Sp.Mat s R}

def Stable (g h : Sp.Mat s R) : Prop :=
  ∀ x, ∃ y, E.e y = g.val * E.e x * h.val.transpose

theorem matrix (p : E.Stable g h) :
    ∃ T : SO.End n alt R, ∀ x : Space n alt R,
      E.e (T.mulVec x) = g.val * E.e x * h.val.transpose := by
  choose f hf using p
  let u : Space n alt R →ₗ[R] Space n alt R :=
    { toFun := f
      map_add' := fun x y => E.inj (by rw [hf,map_add,map_add,hf,hf,mul_add,add_mul])
      map_smul' := fun c x => E.inj (by
        change E.e (f (c • x)) = E.e (c • f x)
        rw [hf,map_smul,map_smul,hf,Matrix.mul_smul,Matrix.smul_mul]) }
  refine ⟨LinearMap.toMatrix' u,fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact hf x

def action (p : E.Stable g h) := (E.matrix p).choose

theorem acts (p : E.Stable g h) (x : Space n alt R) :
    E.e ((E.action p).mulVec x) = g.val * E.e x * h.val.transpose :=
  (E.matrix p).choose_spec x

theorem unique (p : E.Stable g h) (T : SO.End n alt R)
    (ht : ∀ x, E.e (T.mulVec x) = g.val * E.e x * h.val.transpose) : T = E.action p :=
  Matrix.mulVec_injective (funext fun x => E.inj ((ht x).trans (E.acts p x).symm))

theorem one (p : E.Stable 1 1) : E.action p = 1 := by
  symm
  apply E.unique
  simp [Sp.Mat.one]

theorem mul {g' h' : Sp.Mat s R} (p : E.Stable g h) (q : E.Stable g' h')
    (b : E.Stable (g*g') (h*h')) : E.action b = E.action p * E.action q := by
  symm
  apply E.unique
  intro x
  rw [← Matrix.mulVec_mulVec,E.acts,E.acts,Sp.Mat.mul,Sp.Mat.mul,Matrix.transpose_mul]
  simp only [mul_assoc]

theorem inverse (p : E.Stable g h) (q : E.Stable g⁻¹ h⁻¹) : E.action p * E.action q = 1 := by
  apply Matrix.mulVec_injective
  funext x
  apply E.inj
  rw [← Matrix.mulVec_mulVec,E.acts,E.acts,Matrix.one_mulVec,← mul_assoc,← mul_assoc,
    ← Sp.Mat.mul,mul_inv_cancel,Sp.Mat.one,one_mul,mul_assoc,← Matrix.transpose_mul,
    ← Sp.Mat.mul,mul_inv_cancel,Sp.Mat.one,Matrix.transpose_one,mul_one]

theorem natural {g' h' : Sp.Mat s S} (F : Realization n alt s S)
    (φ : R →+* S) (p : E.Stable g h) (q : F.Stable g' h')
    (hg : g.val.map φ = g'.val) (hh : h.val.map φ = h'.val)
    (he : ∀ x, (E.e x).map φ = F.e (φ ∘ x)) : (E.action p).map φ = F.action q := by
  ext i j
  have ht := congrArg (fun m : M s R => m.map φ) (E.acts p (Pi.single j 1))
  have hx : φ ∘ Pi.single j 1 = Pi.single j 1 := by
    funext a
    by_cases h : a = j
    · rw [h,Function.comp_apply,Pi.single_eq_same,Pi.single_eq_same,map_one]
    rw [Function.comp_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]
  simp only [he,Matrix.map_mul,Matrix.transpose_map,hg,hh,hx,← F.acts q,
    Matrix.mulVec_single_one] at ht
  exact congrFun (F.inj ht) i

end Realization

end
end PhaseTwo.ManuscriptLate.Small
