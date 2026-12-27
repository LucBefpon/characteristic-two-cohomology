import ChoiceBridgeForms

/-!
A single relative equivalence is characterized by evaluation for every
common polynomial pairing. Starting from one pair of top frames, the
other frames, their order bounds and the relative maps are conclusions.
-/

noncomputable section
namespace CanonicalOrbit.ChoiceBridge
open CharTwo.Vertex.Injective Commutator
open PhaseTwo.ManuscriptVolume (Perfect)
open PhaseTwo.ManuscriptPicard (poly canonical)
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K B R σ : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing B] [CharP B 2] [CommRing R] [CharP R 2] [Algebra K B] [Algebra K R]
  [Algebra B R] {n : ℕ}

/-- On each base and upper pair of polynomial duals, use the symbols
of their own squared Cartier operators. The test characterizes the
coefficient map inside the Hom evaluation of the same equivalence. -/
def OnPairings (Φ : canonical K (Fin n) R ≃ₗ[R] Coind B R (canonical K (Fin n) B)) : Prop :=
  ∀ (τ : Type) [Fintype τ] [Algebra (MvPolynomial τ K) B] [Algebra (MvPolynomial τ K) R]
    [IsScalarTower (MvPolynomial τ K) B R]
    (g' : B →ₗ[MvPolynomial τ K] MvPolynomial τ K)
    (f' : R →ₗ[MvPolynomial τ K] MvPolynomial τ K) (hg' : Perfect g') (hf' : Perfect f'),
    ∃ (I : poly K (Fin n) B) (J : poly K (Fin n) R),
      I.val = symbol (squared (operator hg')) n ∧ J.val = symbol (squared (operator hf')) n ∧
      Function.Bijective (fun b : B => b • I) ∧ Function.Bijective (fun a : R => a • J) ∧
      ∀ s : R →ₗ[B] B, (s ≠ 0 ∧ ∀ x, s (operator hf' x) = operator hg' (s x)) ↔
        ∀ (ω : canonical K (Fin n) R) (z : R), Φ ω z I = s (z * ω J)

variable [Fintype σ] [Algebra (MvPolynomial σ K) B] [Algebra (MvPolynomial σ K) R]
  {g : B →ₗ[MvPolynomial σ K] MvPolynomial σ K}
  {f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K}
  {I : poly K (Fin n) B} {J : poly K (Fin n) R}

theorem frame_change {τ : Type} [Fintype τ] [Algebra (MvPolynomial τ K) R]
    {f' : R →ₗ[MvPolynomial τ K] MvPolynomial τ K} (hf : Perfect f) (hf' : Perfect f')
    (ho : Order (squared (operator hf)) n)
    (hj : J.val = symbol (squared (operator hf)) n)
    (hJ : Function.Bijective (fun a : R => a • J)) :
    Order (squared (operator hf')) n ∧
      ∃ J' : poly K (Fin n) R, J'.val = symbol (squared (operator hf')) n ∧
        Function.Bijective (fun a : R => a • J') := by
  obtain ⟨u, hu⟩ := change_input hf hf'
  have he (x : R) : squared (operator hf') x = squared (operator hf) ((u:R)*x) := by
    rw [squared_apply, squared_apply, hu]
  refine ⟨?_, (u:R) • J, funext fun v => ?_, ?_⟩
  · intro l hl
    apply AddMonoidHom.ext
    intro x
    rw [iter_input he, ho l hl]
    rfl
  · change (u:R) * J.val v = _
    rw [hj, symbol_input hu ho]
  have hmul : Function.Bijective (fun x : R => x * (u:R)) := by
    constructor
    · exact fun _ _ h => u.mul_left_inj.mp h
    intro x
    exact ⟨x * (↑(u⁻¹) : R), by simp only [mul_assoc, Units.inv_mul, mul_one]⟩
  simp only [smul_smul]
  exact hJ.comp hmul

variable [IsDomain R] [IsScalarTower (MvPolynomial σ K) B R] {t : R →ₗ[B] B}

theorem on_pairings (hg : Perfect g) (hf : Perfect f) (ht : ∀ x, g (t x) = f x)
    (hp : Perfect t) (hb : Order (squared (operator hg)) n) (hr : Order (squared (operator hf)) n)
    (hi : I.val = symbol (squared (operator hg)) n)
    (hj : J.val = symbol (squared (operator hf)) n)
    (hI : Function.Bijective (fun b : B => b • I))
    (hJ : Function.Bijective (fun a : R => a • J)) :
    OnPairings (forms hp hI hJ) := by
  intro τ _ _ _ _ g' f' hg' hf'
  obtain ⟨hb', I', hi', hI'⟩ := frame_change hg hg' hb hi hI
  obtain ⟨-, J', hj', hJ'⟩ := frame_change hf hf' hr hj hJ
  obtain ⟨t', hp', ht', hu⟩ := factor_perfect hg' hf'
  have eq := forms_independent hg hf hg' hf' ht ht' hp hp' hr hb' hi hj hi' hj' hI hJ hI' hJ'
  refine ⟨I', J', hi', hj', hI', hJ', fun s => ?_⟩
  rw [eq, commute_iff_factor hg' hf' s]
  constructor
  · intro hs
    rw [hu s hs]
    exact forms_apply hp' hI' hJ'
  intro he
  have hst : t' = s := by
    apply LinearMap.ext
    intro x
    have h := he (volume hJ') x
    rwa [forms_apply, volume_apply, mul_one] at h
  rw [← hst]
  exact ht'

/-- One common polynomial system with a frame in each ring suffices
to force equality of two equivalences satisfying all the tests. -/
theorem pairings_ext (hg : Perfect g) (hf : Perfect f)
    {Φ Ψ : canonical K (Fin n) R ≃ₗ[R] Coind B R (canonical K (Fin n) B)}
    (hΦ : OnPairings Φ) (hΨ : OnPairings Ψ) : Φ = Ψ := by
  obtain ⟨I, J, hi, hj, hI, -, h⟩ := hΦ σ g f hg hf
  obtain ⟨I', J', hi', hj', -, -, h'⟩ := hΨ σ g f hg hf
  have eqI : I' = I := Subtype.ext (hi'.trans hi.symm)
  have eqJ : J' = J := Subtype.ext (hj'.trans hj.symm)
  subst I' J'
  obtain ⟨t, ht, -⟩ := relative_unique hg hf
  apply LinearEquiv.ext
  intro ω
  apply Coind.ext
  intro z
  exact form_ext hI (((h t).mp ht ω z).trans ((h' t).mp ht ω z).symm)

#print axioms frame_change
#print axioms on_pairings
#print axioms pairings_ext

end CanonicalOrbit.ChoiceBridge
end
