import PhaseTwo.YonedaScalarProjection

/-! # Computing a scalar coefficient of the extension class -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 290000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra L B]
    {F : A →+* B} {X Y : Obj A} {X' Y' : Obj B} {n : ℕ}
variable [Module.Finite K A] [Module.Finite L B] {ε : A →ₐ[K] K} {θ : B →ₐ[L] L}

/-- The endpoints are related by the indicated map of trivial representations. -/
def Diagram (K L : Type) [Field K] [Field L] [Algebra K L] {A B : Type}
    [Ring A] [Ring B] [Algebra K A] [Algebra L B] {ε : A →ₐ[K] K} {θ : B →ₐ[L] L}
    {F : A →+* B} (i : (unitObj ε).V →ₛₗ[F] (unitObj θ).V) :
    {n : ℕ} → Extension ε n → Extension θ n → Prop
  | _,.zero f,.zero g => ∀ x, g (i x) = i (f x)
  | _,.positive e,.positive d => Sequence K L F e d i i

variable [CharP K 2] [CharP L 2]

theorem diagram_class (p : Projection ε θ F) (i : (unitObj ε).V →ₛₗ[F] (unitObj θ).V)
    (c : K) (t : Cycle θ → Cycle ε)
    (ht : ∀ z, restrict p i (into θ z) = into ε (t z))
    (hp : restrict p i (unitMap θ) = c • unitMap ε)
    (hd : ∀ {q : ℕ} {w : Cycle θ}, w.val ∈ piece L (V θ) q → (t w).val ∈ piece K (V ε) q)
    {x : Extension ε n} {y : Extension θ n}
    (h : Diagram K L i x y) {z : Cycle ε} {w : Cycle θ}
    (hz : x.Checks z) (hw : y.Checks w) :
    cls K (V ε) (t w) = c • cls K (V ε) z := by
  rw [← map_smul]
  have tz := hz.degree
  have tw := hw.degree
  cases x with
  | zero a =>
    cases y with
    | zero b =>
      change ∀ x, b (i x) = i (a x) at h
      change (unitMap ε).comp a = into ε z at hz
      change (unitMap θ).comp b = into θ w at hw
      apply congrArg (cls K (V ε))
      apply Subtype.ext
      apply (homEquiv ε).injective
      change into ε (t w) = into ε (c • z)
      rw [into_scale,← ht,← hw,← hz]
      apply LinearMap.ext
      intro q
      change p.proj (unitMap θ (b (i q))) = c • unitMap ε (a q)
      rw [h]
      exact LinearMap.congr_fun hp (a q)
  | @positive m e =>
    cases y with
    | positive d =>
      change e.Rep ε 0 (unitMap ε) (into ε z) at hz
      change d.Rep θ 0 (unitMap θ) (into θ w) at hw
      change Sequence K L F e d i i at h
      have r := restrict_sequence p h hw
      rw [hp,ht] at r
      have s := sequence_scale hz c
      rw [← into_scale] at s
      have b := r.compare s
      rw [Nat.zero_add] at b
      exact (difference_iff ε (z := t w) (w := c • z)
        (hd tw) ((piece K _ _).smul_mem _ tz)).mp b

end
end PhaseTwo.YonedaScalar
