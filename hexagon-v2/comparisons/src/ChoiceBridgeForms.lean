import ChoiceBridgeCartier
import CanonicalOrbitTangent
import CanonicalOrbitForm
import CanonicalOrbitEvaluation

/-!
Independence of the relative comparison on the duals of multiderivations.
The two systems of parameters need not be related by an automorphism.
One input multiplier is taken in each direction, so the two changes
cancel after evaluation.
-/

noncomputable section
namespace CanonicalOrbit.ChoiceBridge
open CharTwo.Vertex.Injective Commutator
open PhaseTwo.ManuscriptVolume (Perfect)
open PhaseTwo.ManuscriptPicard (poly canonical)
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 600000

section Forms
variable {K B R : Type} [Field K] [CommRing B] [CommRing R]
  [Algebra K B] [Algebra K R] [Algebra B R] {n : ℕ}
  {I : poly K (Fin n) B} {J : poly K (Fin n) R}
  {t : R →ₗ[B] B}

/-- Relative adjunction on the actual duals, with the action on Hom by
multiplication on the argument. -/
def forms (hp : Perfect t) (hI : Function.Bijective (fun a : B => a • I))
    (hJ : Function.Bijective (fun a : R => a • J)) :
    canonical K (Fin n) R ≃ₗ[R] Coind B R (canonical K (Fin n) B) :=
  ((volumeEquiv hJ).symm.trans hp.equiv).trans (postEquiv R (volumeEquiv hI))

theorem forms_apply (hp : Perfect t) (hI : Function.Bijective (fun a : B => a • I))
    (hJ : Function.Bijective (fun a : R => a • J)) (ω : canonical K (Fin n) R) (z : R) :
    forms hp hI hJ ω z I = t (z * ω J) :=
  volumeEquiv_apply hI _

theorem forms_volume (hp : Perfect t) (hI : Function.Bijective (fun a : B => a • I))
    (hJ : Function.Bijective (fun a : R => a • J)) (x z : R) :
    forms hp hI hJ (volumeEquiv hJ x) z = volumeEquiv hI (t (z*x)) := by
  apply form_ext hI
  rw [forms_apply, volumeEquiv_apply, volumeEquiv_apply]

end Forms

section Multiplier
variable {R : Type} [CommRing R] {C C' : R →+ R} {n : ℕ} {a : R}

theorem iter_input (h : ∀ x, C' x = C (a*x)) (l : List R) (x : R) :
    iter C' l x = iter C l (a*x) := by
  induction l generalizing x with
  | nil => exact h x
  | cons u l ih =>
    rw [iter_cons, iter_cons, delta_apply, delta_apply, ih, ih, mul_left_comm a u]

theorem symbol_input [CharP R 2] (h : ∀ x, C' x = C (a*x))
    (ho : Order (squared C) n) (v : Fin n → R) :
    symbol (squared C') n v = a * symbol (squared C) n v := by
  have hs (x : R) : squared C' x = squared C (a*x) := by
    rw [squared_apply, squared_apply, h]
  exact (iter_input hs (dirs Finset.univ v) 1).trans (by rw [mul_one, ho.formula])

end Multiplier

section Change
variable {K B R σ τ : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing B] [CharP B 2] [CommRing R] [CharP R 2] [IsDomain R]
  [Algebra B R] [Fintype σ] [Fintype τ]
  [Algebra (MvPolynomial σ K) B] [Algebra (MvPolynomial σ K) R]
  [IsScalarTower (MvPolynomial σ K) B R]
  [Algebra (MvPolynomial τ K) B] [Algebra (MvPolynomial τ K) R]
  {g : B →ₗ[MvPolynomial σ K] MvPolynomial σ K}
  {f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K}
  {g' : B →ₗ[MvPolynomial τ K] MvPolynomial τ K}
  {f' : R →ₗ[MvPolynomial τ K] MvPolynomial τ K}
  {t t' : R →ₗ[B] B}

/-- Compare the two relative coefficient maps before passing to forms. -/
theorem relative_change (hg : Perfect g) (hf : Perfect f) (hg' : Perfect g') (hf' : Perfect f')
    (ht : ∀ x, g (t x) = f x) (ht' : ∀ x, g' (t' x) = f' x) (hp' : Perfect t')
    {a : Rˣ} {b : Bˣ}
    (ha : ∀ x, operator hf' x = operator hf ((a:R)*x))
    (hb : ∀ y, operator hg y = operator hg' ((b:B)*y)) (x : R) :
    (b:B) * t' ((a:R)*x) = t x := by
  let s : R →ₗ[B] B := (b:B) • (t'.comp (LinearMap.mulLeft B (a:R)))
  have hs (z : R) : s z = (b:B) * t' ((a:R)*z) := rfl
  have hn : s ≠ 0 := by
    intro hz
    apply perfect_ne_zero hp'
    apply LinearMap.ext
    intro z
    apply b.mul_right_inj.mp
    have h := hs ((↑(a⁻¹) : R)*z)
    rw [hz, LinearMap.zero_apply, ← mul_assoc, Units.mul_inv, one_mul] at h
    rw [LinearMap.zero_apply, mul_zero, h]
  have hc (z : R) : s (operator hf z) = operator hg (s z) := by
    have h (y : R) : operator hf' ((a:R)*y) = (a:R) * operator hf y := by
      rw [ha, ← mul_assoc, ← sq, (operator_linear hf).square]
    rw [hs, hs, ← h, relative_commute hg' hf' t' ht', hb, ← mul_assoc, ← sq,
      (operator_linear hg').square]
  have eq := (relative_unique hg hf).unique ⟨hn, hc⟩ ((commute_iff_factor hg hf t).mpr ht)
  exact DFunLike.congr_fun eq x

variable [Algebra K B] [Algebra K R] {n : ℕ}
  {I I' : poly K (Fin n) B} {J J' : poly K (Fin n) R}

/-- Equality of the two maps on every form and every argument. Each
pair of absolute operators uses its own common polynomial system. -/
theorem forms_independent (hg : Perfect g) (hf : Perfect f) (hg' : Perfect g') (hf' : Perfect f')
    (ht : ∀ x, g (t x) = f x) (ht' : ∀ x, g' (t' x) = f' x)
    (hp : Perfect t) (hp' : Perfect t')
    (ho : Order (squared (operator hf)) n) (ho' : Order (squared (operator hg')) n)
    (hi : I.val = symbol (squared (operator hg)) n)
    (hj : J.val = symbol (squared (operator hf)) n)
    (hi' : I'.val = symbol (squared (operator hg')) n)
    (hj' : J'.val = symbol (squared (operator hf')) n)
    (hI : Function.Bijective (fun a : B => a • I))
    (hJ : Function.Bijective (fun a : R => a • J))
    (hI' : Function.Bijective (fun a : B => a • I'))
    (hJ' : Function.Bijective (fun a : R => a • J')) :
    forms hp hI hJ = forms hp' hI' hJ' := by
  obtain ⟨a, ha⟩ := change_input hf hf'
  obtain ⟨b, hb⟩ := change_input hg' hg
  have hB : I = (b:B) • I' := by
    refine Subtype.ext (funext fun v => ?_)
    change I.val v = (b:B) * I'.val v
    rw [hi, hi', symbol_input hb ho']
  have hR : J' = (a:R) • J := by
    refine Subtype.ext (funext fun v => ?_)
    change J'.val v = (a:R) * J.val v
    rw [hj, hj', symbol_input ha ho]
  apply LinearEquiv.ext
  intro ω
  apply Coind.ext
  intro z
  apply form_ext hI
  rw [forms_apply, hB, map_smul, smul_eq_mul, forms_apply, hR, map_smul,
    smul_eq_mul, mul_left_comm z, relative_change hg hf hg' hf' ht ht' hp' ha hb]

end Change

#print axioms forms_apply
#print axioms forms_volume
#print axioms symbol_input
#print axioms relative_change
#print axioms forms_independent

end CanonicalOrbit.ChoiceBridge
end
