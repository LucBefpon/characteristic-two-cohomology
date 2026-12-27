import PhaseTwo.MultiplicityLocal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Universal rational jets for the local lifting test

Jet order q uses the quotient by the (q+1)-st power of the point ideal.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}

abbrev Jets (x : R →ₐ[K] K) (q : ℕ) := R ⧸ (RingHom.ker x)^(q+1)

abbrev jet (x : R →ₐ[K] K) (q : ℕ) : R →ₐ[K] Jets x q :=
  Ideal.Quotient.mkₐ K _

theorem jet_surj (x : R →ₐ[K] K) (q : ℕ) : Function.Surjective (jet x q) :=
  Ideal.Quotient.mkₐ_surjective K _

theorem jet_eq_zero (x : R →ₐ[K] K) (q : ℕ) (a : R) :
    jet x q a = 0 ↔ a ∈ (RingHom.ker x)^(q+1) := Ideal.Quotient.eq_zero_iff_mem

theorem jet_eq (x : R →ₐ[K] K) (q : ℕ) (a b : R) :
    jet x q a = jet x q b ↔ a - b ∈ (RingHom.ker x)^(q+1) := Ideal.Quotient.eq

def residue (x : R →ₐ[K] K) (q : ℕ) : Jets x q →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ x (fun _ h => Ideal.pow_le_self q.succ_ne_zero h)

theorem residue_jet (x : R →ₐ[K] K) (q : ℕ) (a : R) : residue x q (jet x q a) = x a := rfl

theorem residue_comp (x : R →ₐ[K] K) (q : ℕ) : (residue x q).comp (jet x q) = x := rfl

theorem residue_power (x : R →ₐ[K] K) (q : ℕ) :
    (RingHom.ker (residue x q))^(q+1) = ⊥ := by
  have he : RingHom.ker (residue x q) =
      Ideal.map (Ideal.Quotient.mk ((RingHom.ker x)^(q+1))) (RingHom.ker x) := by
    ext b
    obtain ⟨a,rfl⟩ := jet_surj x q b
    rw [RingHom.mem_ker,residue_jet,Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · exact fun h => ⟨a,h,rfl⟩
    rintro ⟨c,hc,he⟩
    exact (congrArg (residue x q) he.symm).trans hc
  rw [he,← Ideal.map_pow,Ideal.map_quotient_self]

theorem residue_nil (x : R →ₐ[K] K) (q : ℕ) : IsNilpotent (RingHom.ker (residue x q)) :=
  ⟨q+1,residue_power x q⟩

theorem preserves_power (h : y.comp f = x) (n : ℕ)
    {a : R} (ha : a ∈ (RingHom.ker x)^n) : f a ∈ (RingHom.ker y)^n := by
  have he : Ideal.map f (RingHom.ker x) ≤ RingHom.ker y := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change (y.comp f) r = 0
    rw [h]
    exact hr
  have h' : Ideal.map f ((RingHom.ker x)^n) ≤ (RingHom.ker y)^n := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' he n
  exact h' (Ideal.mem_map_of_mem _ ha)

theorem factor_jet {q : ℕ} (h : y.comp f = x) (hy : (RingHom.ker y)^(q+1) = ⊥) :
    ∃ g : Jets x q →ₐ[K] B, g.comp (jet x q) = f ∧ y.comp g = residue x q := by
  have hzero (a : R) (ha : a ∈ (RingHom.ker x)^(q+1)) : f a = 0 := by
    have hx := preserves_power h _ ha
    rwa [hy,Ideal.mem_bot] at hx
  refine ⟨Ideal.Quotient.liftₐ _ f hzero,rfl,?_⟩
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := jet_surj x q b
  exact DFunLike.congr_fun h a

end
end PhaseTwo.Multiplicity
