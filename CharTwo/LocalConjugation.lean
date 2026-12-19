import CharTwo.LocalOddFactor

/-!
# Conjugation of endomorphisms and powers acting modulo scalars
-/
namespace CharTwo
open Symbol
noncomputable section
set_option autoImplicit false

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]

namespace Symbol

def endConjugation (π : Action K H V) : Action K H (Module.End K V) where
  toFun b := (LinearMap.mulLeft K (π b)).comp (LinearMap.mulRight K (π b⁻¹))
  map_one' := by
    apply LinearMap.ext
    intro f
    change π 1 * (f * π 1⁻¹) = f
    rw [inv_one,map_one,mul_one,one_mul]
  map_mul' b c := by
    apply LinearMap.ext
    intro f
    change π (b*c) * (f * π (b*c)⁻¹) = π b * (π c * (f * π c⁻¹) * π b⁻¹)
    simp only [mul_inv_rev,map_mul,mul_assoc]

theorem endConjugation_apply (π : Action K H V) (b : H) (f : Module.End K V) (v : V) :
    endConjugation π b f v = π b (f (π b⁻¹ v)) := rfl

theorem endConjugation_eq (π : Action K H V) (b : H) (f : Module.End K V) :
    endConjugation π b f = f ↔ ∀ v, π b (f v) = f (π b v) := by
  constructor
  · intro h v
    have he := LinearMap.congr_fun h (π b v)
    rwa [endConjugation_apply,← mul_apply_eq_comp (π b⁻¹) (π b),← map_mul,inv_mul_cancel,map_one,
      one_apply_eq_self] at he
  · intro h
    apply LinearMap.ext
    intro v
    rw [endConjugation_apply,h,← mul_apply_eq_comp (π b) (π b⁻¹),← map_mul,mul_inv_cancel,map_one,
      one_apply_eq_self]

theorem endConjugation_one (π : Action K H V) (b : H) :
    endConjugation π b = 1 ↔ ScalarAction π b := by
  constructor
  · intro he
    rcases subsingleton_or_nontrivial V with hs|hn
    · exact ⟨1,fun _ => Subsingleton.elim _ _⟩
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    obtain ⟨e,he'⟩ := Module.Projective.exists_dual_ne_zero K hv
    refine ⟨(e v)⁻¹*e (π b v),fun x => ?_⟩
    have h := (endConjugation_eq π b (e.smulRight x)).mp (LinearMap.congr_fun he _) v
    rw [LinearMap.smulRight_apply,map_smul,LinearMap.smulRight_apply] at h
    rw [mul_smul,← h,inv_smul_smul₀ he']
  · rintro ⟨c,hc⟩
    apply LinearMap.ext
    intro f
    exact (endConjugation_eq π b f).mpr fun v => by rw [hc,hc,map_smul]

theorem rank_one_sum [Module.Finite K V] (f : Module.End K V) :
    ∑ i, ((Module.finBasis K V).coord i).smulRight (f (Module.finBasis K V i)) = f := by
  let b := Module.finBasis K V
  apply b.ext
  intro j
  simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,Module.Basis.coord_apply]
  simpa only [map_sum,map_smul] using congrArg f (b.sum_repr (b j))

end Symbol

namespace AffineGroup

variable {A : Type} [CommRing A] [Algebra K A] [Module.Finite K V]
    {G : AffineGroup K A} {B : Subgroup (G.Point K)} {π : Action K B V}

theorem RegularOn.endConjugation_vector (h : RegularOn π) (f : Module.End K V) (v : V) :
    RegularVector (fun b : B => Symbol.endConjugation π b f v) := by
  intro e
  let u := Module.finBasis K V
  choose a ha using fun i => h v (u.coord i)
  choose d hd using fun i => h (f (u i)) e
  refine ⟨∑ i, G.σ (a i)*d i,fun b => ?_⟩
  have he (i) : b.val.eval (G.σ (a i)) = u.repr (π b⁻¹ v) i := by
    rw [← Point.inv_eval]
    exact ha i b⁻¹
  dsimp only
  rw [endConjugation_apply,← u.sum_repr (π b⁻¹ v)]
  simp only [map_sum,map_mul,he,hd,map_smul,smul_eq_mul]

theorem RegularOn.endConjugation (h : RegularOn π) : RegularOn (Symbol.endConjugation π) := by
  intro f e
  let u := Module.finBasis K V
  choose a ha using fun i => h.endConjugation_vector f (u i)
    (e.comp (LinearMap.smulRightₗ (u.coord i)))
  refine ⟨∑ i, a i,fun b => ?_⟩
  rw [map_sum]
  dsimp only
  conv_rhs => rw [← rank_one_sum (Symbol.endConjugation π b f),map_sum]
  exact Finset.sum_congr rfl fun i _ => ha i b

theorem Connected.scalar_reduction [Algebra.FiniteType K A] [CharP K 2]
    (hc : G.Connected (B : Set (G.Point K))) (reg : RegularOn π) (q d : ℕ) (hd : Odd d)
    (hp : ∀ b : B, ScalarAction π (b^(q*d))) : ∀ b : B, ScalarAction π (b^q) := by
  have he (b : B) : Symbol.endConjugation π b ^ (q*d) = 1 := by
    rw [← map_pow,endConjugation_one]
    exact hp b
  intro b
  rw [← endConjugation_one,map_pow]
  exact hc.power_reduction reg.endConjugation q d hd he b

end AffineGroup
end
end CharTwo
