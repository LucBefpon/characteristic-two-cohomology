import CharTwo.VertexNormalize

/-!
# At least two parameters from two independent directions

A finite polynomial map of domains sends the zero set of a nonzero
function into a proper closed subset. With one or no parameters, a
single suitable line then detects every linear function. This contradicts
the existence of two linearly independent functions of degree one.
-/

noncomputable section
namespace CharTwo.Vertex.Normalize

open MvPolynomial
set_option autoImplicit false
variable {σ K A : Type} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    {L : Submodule K A} {w : σ → A}

theorem norm_relation {R : Type} [CommRing R] [Nontrivial R]
    (f : R →+* A) (hf : f.Finite) {x : A} (hx : x ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ x ∣ f a := by
  let := f.toAlgebra
  let : Module.Finite R A := hf
  obtain ⟨p,hp,he⟩ := (IsIntegral.of_finite R x).isAlgebraic.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hx)
  obtain ⟨g,hg⟩ := Polynomial.X_dvd_sub_C (p := p)
  have hm := congrArg (Polynomial.aeval x) hg
  rw [map_sub,he,Polynomial.aeval_C,map_mul,Polynomial.aeval_X,zero_sub] at hm
  exact ⟨_,hp,-Polynomial.aeval x g,by rw [mul_neg,← hm,neg_neg];rfl⟩

variable [Finite σ] [IsAlgClosed K]

/-- A single zero in every rational fiber forces the element itself to
vanish. This uses the finiteness of the polynomial map and integrality
of the source variety. -/
theorem Normalized.detect (h : Normalized L w) {x : A}
    (hz : ∀ c : σ → K, ∃ g : A →ₐ[K] K, g x = 0 ∧ ∀ i, g (w i) = c i) : x = 0 := by
  by_contra hn
  obtain ⟨p,hp,a,ha⟩ := norm_relation _ h.2.2 hn
  obtain ⟨c,hc⟩ := nonzero_value hp
  obtain ⟨g,hg,he⟩ := hz c
  have hcomp : g.comp (aeval w) = aeval c := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,he]
  apply hc
  rw [← hcomp,AlgHom.comp_apply]
  change g (aeval w p) = 0
  change aeval w p = x * a at ha
  rw [ha,map_mul,hg,zero_mul]

omit [IsDomain A] [Finite σ] [IsAlgClosed K] in
theorem subsingleton_factor [Subsingleton σ] {u : σ → K} (hu : ∀ i, u i ≠ 0)
    (c : σ → K) : ∃ t : K, ∀ i, t * u i = c i := by
  cases isEmpty_or_nonempty σ with
  | inl h => exact ⟨0,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i⟩ := h
    exact ⟨c i / u i,fun j => by rw [Subsingleton.elim j i,div_mul_cancel₀ _ (hu i)]⟩

/-- Rational dilation on the specified subspace. -/
def Scales (L : Submodule K A) : Prop :=
  ∀ (f : A →ₐ[K] K) (t : K), ∃ g : A →ₐ[K] K, ∀ x ∈ L, g x = t * f x

variable [Algebra.FiniteType K A]

theorem Normalized.nontrivial (h : Normalized L w) (hs : Scales L)
    (a b : A) (ha : a ∈ L) (hb : b ∈ L)
    (hind : ∀ c d : K, c • a - d • b = 0 → c = 0 ∧ d = 0) : Nontrivial σ := by
  by_contra! hsub
  have hex : ∃ f : A →ₐ[K] K, ∀ i, f (w i) ≠ 0 := by
    cases isEmpty_or_nonempty σ with
    | inl h =>
      obtain ⟨M,hM,_⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
      obtain ⟨f,_⟩ := maximal_character K M
      exact ⟨f,fun i => isEmptyElim i⟩
    | inr hn =>
      obtain ⟨i⟩ := hn
      have hw : w i ≠ 0 := by
        rw [← aeval_X (R := K) w i]
        exact (map_ne_zero_iff _ h.2.1).mpr (X_ne_zero i)
      have he : ∃ f : A →ₐ[K] K, f (w i) ≠ 0 := by
        by_contra hn
        have hp : IsNilpotent (w i) := by
          apply (vanishes_iff_radical K ⊥ _).mp
          exact fun f _ => by_contra fun hf => hn ⟨f,hf⟩
        exact hw hp.eq_zero
      obtain ⟨f,hf⟩ := he
      exact ⟨f,fun j => by rw [Subsingleton.elim j i]; exact hf⟩
  obtain ⟨f,hf⟩ := hex
  have hinj (x : A) (hx : x ∈ L) (he : f x = 0) : x = 0 := by
    apply h.detect
    intro c
    obtain ⟨t,ht⟩ := subsingleton_factor (u := fun i => f (w i)) hf c
    obtain ⟨g,hg⟩ := hs f t
    exact ⟨g,by rw [hg x hx,he,mul_zero],fun i => (hg _ (h.1 i)).trans (ht i)⟩
  have hdep : f b • a - f a • b = 0 := hinj _ (L.sub_mem (L.smul_mem _ ha) (L.smul_mem _ hb))
    (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  have ha' := hinj a ha (hind _ _ hdep).2
  exact one_ne_zero (hind 1 0 (by rw [ha',smul_zero,zero_smul,sub_zero])).1

omit [Finite σ] [IsAlgClosed K] [IsDomain A] [Algebra.FiniteType K A] in
theorem independent_of_minor (a b : A) (f g : A →ₐ[K] K)
    (h : f a * g b ≠ f b * g a) (c d : K)
    (he : c • a - d • b = 0) : c = 0 ∧ d = 0 := by
  have h₁ := congrArg f (sub_eq_zero.mp he)
  have h₂ := congrArg g (sub_eq_zero.mp he)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h₁ h₂
  constructor
  · by_contra hc
    apply h
    apply mul_left_cancel₀ hc
    rw [← mul_assoc,h₁,mul_right_comm,← h₂,mul_right_comm,mul_assoc]
  by_contra hd
  apply h
  apply mul_left_cancel₀ hd
  rw [mul_left_comm,← h₂,← mul_assoc d,← h₁,mul_left_comm,mul_assoc]

end CharTwo.Vertex.Normalize
