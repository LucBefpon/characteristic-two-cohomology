import CharTwo.BarJacobsonClear

/-!
# Derivations on the fraction field

The extension is unique and is compatible with composition and taking
linear combinations over the original ring, including expressions which
individually need not satisfy Leibniz's rule.
-/

namespace CharTwo.Jacobson

noncomputable section
set_option autoImplicit false

variable {ι : Type*} {R F : Type*} [CommRing R] [Field F] [Algebra R F]

section Identities

variable {d e : R →+ R} {δ ε : F →+ F}

theorem Scales.zero : Scales (0 : R →+ R) (0 : F →+ F) := by
  intro x a s _
  simp

theorem Scales.add (hd : Scales d δ) (he : Scales e ε) : Scales (d + e) (δ + ε : F →+ F) := by
  intro x a s hx
  rw [AddMonoidHom.add_apply, add_mul, hd _ _ _ hx, he _ _ _ hx, AddMonoidHom.add_apply,
    map_add]

theorem Scales.comp (hd : Scales d δ) (he : Scales e ε) : Scales (d.comp e) (δ.comp ε) := by
  intro x a s hx
  exact hd _ _ _ (he _ _ _ hx)

theorem Scales.smul (hd : Scales d δ) (c : R) :
    Scales (c • d) (algebraMap R F c • δ : F →+ F) := by
  intro x a s hx
  rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc, hd _ _ _ hx, map_mul]

end Identities

theorem fraction_charP (R : Type*) [CommRing R] [CharP R 2]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] : CharP F 2 := by
  constructor
  intro n
  rw [← map_natCast (algebraMap R F), IsFractionRing.to_map_eq_zero_iff, CharP.cast_eq_zero_iff R 2]

variable [IsDomain R] [CharP R 2] (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Extension to the fraction field using square denominators. -/
def extend (d : R →+ R) (hd : Leibniz d) : F →+ F where
  toFun := (scales_exists F d hd).choose
  map_add' := (scales_exists F d hd).choose_spec.additive
  map_zero' := by simpa using (scales_exists F d hd).choose_spec.apply_map 0

theorem extend_scales (d : R →+ R) (hd : Leibniz d) : Scales d (extend F d hd) :=
  (scales_exists F d hd).choose_spec

theorem extend_map (d : R →+ R) (hd : Leibniz d) (a : R) :
    extend F d hd (algebraMap R F a) = algebraMap R F (d a) :=
  (extend_scales F d hd).apply_map a

theorem extend_leibniz (d : R →+ R) (hd : Leibniz d) : Leibniz (extend F d hd) :=
  (extend_scales F d hd).product hd

theorem extend_unique (d : R →+ R) (hd : Leibniz d) {δ : F →+ F} (hδ : Leibniz δ)
    (hm : ∀ a, δ (algebraMap R F a) = algebraMap R F (d a)) :
    δ = extend F d hd := by
  let : CharP F 2 := fraction_charP R F
  have h : Scales d δ := by
    intro x a s hx
    rw [← hm, ← hx, hδ, map_pow, hδ.sq, mul_zero, zero_add, mul_comm]
  exact DFunLike.coe_injective (h.unique (extend_scales F d hd))

/-- A whole family of extended derivations, with unchanged index set. -/
def extended (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i)) : ι → F →+ F :=
  fun i => extend F (D i) (hD i)

theorem extended_scales (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i)) (i : ι) :
    Scales (D i) (extended F D hD i) := extend_scales F (D i) (hD i)

theorem extended_leibniz (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i)) (i : ι) :
    Leibniz (extended F D hD i) := extend_leibniz F (D i) (hD i)

theorem extended_map (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i)) (i : ι) (a : R) :
    extended F D hD i (algebraMap R F a) = algebraMap R F (D i a) :=
  extend_map F (D i) (hD i) a

theorem extend_span (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    {d : R →+ R} (hd : d ∈ operators D) :
    ∃ δ ∈ operators (extended F D hD), Scales d δ := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨_, generator_mem (extended F D hD) i, extended_scales F D hD i⟩
  | zero => exact ⟨0, (operators _).zero_mem, Scales.zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨δ, hδ, hx⟩ := hx
    obtain ⟨ε, hε, hy⟩ := hy
    exact ⟨_, (operators _).add_mem hδ hε, hx.add hy⟩
  | smul c x _ hx =>
    obtain ⟨δ, hδ, hx⟩ := hx
    exact ⟨_, (operators _).smul_mem (algebraMap R F c) hδ, hx.smul c⟩

theorem extended_mem (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    {d : R →+ R} (hd : d ∈ operators D)
    {δ : F →+ F} (hδ : Scales d δ) : δ ∈ operators (extended F D hD) := by
  obtain ⟨ε, hε, he⟩ := extend_span F D hD hd
  exact (show δ = ε from DFunLike.coe_injective (hδ.unique he)).symm ▸ hε

theorem extended_square (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D) (i : ι) :
    (extended F D hD i).comp (extended F D hD i) ∈ operators (extended F D hD) :=
  extended_mem F D hD (hsq i) ((extended_scales F D hD i).comp (extended_scales F D hD i))

theorem extended_bracket (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D) (i j : ι) :
    (extended F D hD i).comp (extended F D hD j) +
      (extended F D hD j).comp (extended F D hD i) ∈ operators (extended F D hD) := by
  have hi := extended_scales F D hD i
  have hj := extended_scales F D hD j
  exact extended_mem F D hD (hcomm i j) ((hi.comp hj).add (hj.comp hi))

end

end CharTwo.Jacobson
