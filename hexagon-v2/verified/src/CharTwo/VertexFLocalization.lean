import CharTwo.VertexFDescent

/-!
# Extending a Frobenius-linear operator to a localization

All fractions may be written with a q-th power as denominator. The
prescription f(x / a^q) = f(x) / a is independent of the choice and
preserves the twisted module law.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular
set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S] {ι : R →+* S} {e : ℕ} {f : R →+ R}

/-- An injective ring map exhibiting the target as a localization. -/
structure Fractions (ι : R →+* S) : Prop where
  injective : Function.Injective ι
  cover (y : S) : ∃ a x : R, IsUnit (ι a) ∧ ι a*y = ι x

theorem Fractions.power (h : Fractions ι) (q : ℕ) (hq : 0 < q) (y : S) :
    ∃ a x : R, IsUnit (ι a) ∧ ι a ^ q * y = ι x := by
  obtain ⟨a,x,ha,hx⟩ := h.cover y
  refine ⟨a,a^(q-1)*x,ha,?_⟩
  rw [map_mul,map_pow,← hx,← mul_assoc,← pow_succ,Nat.sub_add_cancel hq]

theorem Fractions.common (h : Fractions ι) (q : ℕ) (hq : 0 < q) (y z : S) :
    ∃ a x w : R, IsUnit (ι a) ∧ ι a ^ q * y = ι x ∧ ι a ^ q * z = ι w := by
  obtain ⟨a,x,ha,hx⟩ := h.power q hq y
  obtain ⟨b,w,hb,hw⟩ := h.power q hq z
  refine ⟨a*b,b^q*x,a^q*w,by rw [map_mul];exact ha.mul hb,?_,?_⟩
  · rw [map_mul,mul_pow,mul_comm (ι a^q),mul_assoc,hx,map_mul,map_pow]
  rw [map_mul,mul_pow,mul_assoc,hw,map_mul,map_pow]

theorem FLinear.fraction (hf : FLinear e f) (h : Fractions ι) (y : S) :
    ∃ t : S, ∀ a x : R, ι a ^ (2^e) * y = ι x → ι a * t = ι (f x) := by
  obtain ⟨b,z,hb,hz⟩ := h.power (2^e) (by positivity) y
  obtain ⟨u,hu⟩ := hb.exists_right_inv
  refine ⟨u * ι (f z),fun a x hx => ?_⟩
  have he : a^(2^e)*z = b^(2^e)*x := by
    apply h.injective
    rw [map_mul,map_mul,map_pow,map_pow,← hz,← hx,mul_left_comm]
  have hm := congrArg f he
  rw [hf,hf] at hm
  apply hb.mul_left_cancel
  rw [mul_left_comm,← mul_assoc (ι b),hu,one_mul,← map_mul,hm,map_mul]

theorem FLinear.extend (hf : FLinear e f) (h : Fractions ι) :
    ∃ g : S →+ S, FLinear e g ∧ ∀ x, g (ι x) = ι (f x) := by
  choose g hg using hf.fraction h
  have hadd (y z : S) : g (y+z) = g y + g z := by
    obtain ⟨a,x,w,ha,hx,hw⟩ := h.common (2^e) (by positivity) y z
    apply ha.mul_left_cancel
    have he : ι a ^ (2^e) * (y+z) = ι (x+w) := by rw [mul_add,hx,hw,map_add]
    rw [hg _ _ _ he,mul_add,hg _ _ _ hx,hg _ _ _ hw,map_add,map_add]
  refine ⟨AddMonoidHom.mk' g hadd,fun y z => ?_,fun x => ?_⟩
  · change g (y^(2^e)*z) = y * g z
    obtain ⟨a,x,ha,hx⟩ := h.cover y
    obtain ⟨b,w,hb,hw⟩ := h.power (2^e) (by positivity) z
    have he : ι (a*b)^(2^e) * (y^(2^e)*z) = ι (x^(2^e)*w) := by
      rw [map_mul,mul_pow,mul_mul_mul_comm,← mul_pow,hx,hw,map_mul,map_pow]
    have hu : IsUnit (ι (a*b)) := by rw [map_mul];exact ha.mul hb
    apply hu.mul_left_cancel
    rw [hg _ _ _ he,hf,map_mul,map_mul,mul_mul_mul_comm (ι a) (ι b),hx,hg _ _ _ hw]
  change g (ι x) = ι (f x)
  simpa using hg (ι x) 1 x (by simp)

theorem Strong.localization (hr : Strong R) (h : Fractions ι) : Strong S := by
  intro c hc
  obtain ⟨a,x,ha,hx⟩ := h.cover c
  have hn : x ≠ 0 := by
    intro he
    rw [he,map_zero,← mul_zero (ι a)] at hx
    exact hc (ha.mul_left_cancel hx)
  obtain ⟨e,f,hf,he⟩ := hr x hn
  obtain ⟨g,hg,hu⟩ := hf.extend h
  have hs : SplitAt (ι x) := ⟨e,g,hg,by rw [hu,he,map_one]⟩
  exact hs.divisor ⟨ι a,by rw [mul_comm,hx]⟩

theorem fractions_of_away [IsDomain R] [Algebra R S] {h : R}
    [IsLocalization.Away h S] (hn : h ≠ 0) : Fractions (algebraMap R S) := by
  constructor
  · apply IsLocalization.injective (M := Submonoid.powers h)
    rintro _ ⟨n,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hn)
  intro y
  obtain ⟨n,x,hx⟩ := IsLocalization.Away.surj h y
  exact ⟨h^n,x,by rw [map_pow];exact (IsLocalization.Away.algebraMap_isUnit h).pow _,
    by rw [map_pow,mul_comm,hx]⟩

end CharTwo.Vertex.FRegular
