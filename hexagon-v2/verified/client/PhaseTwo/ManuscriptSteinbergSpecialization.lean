import PhaseTwo.ManuscriptSteinbergFlagCell
import CharTwo.ValuativeMaximum

/-! # A valuation above a specified rational point -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

open Polynomial
variable {L : Type} [Field L] [Algebra K L]

/-- Over the subring of polynomials specializing to constants, the variable
cannot become integral. -/
def constants (x : A →ₐ[K] K) : Subring A[X] :=
  (C : K →+* K[X]).range.comap (mapRingHom x.toRingHom)

theorem variable_not_integral (x : A →ₐ[K] K) :
    ¬ (constants x).subtype.IsIntegralElem X := by
  let S := constants x
  let ψ := mapRingHom x.toRingHom
  let φ := (evalRingHom 0).comp (ψ.comp S.subtype)
  have he : (algebraMap K K[X]).comp φ = ψ.comp S.subtype := by
    apply RingHom.ext
    intro b
    obtain ⟨c,hc⟩ := b.property
    change C c = ψ b.val at hc
    change C ((ψ b.val).eval 0) = ψ b.val
    rw [← hc,eval_C]
  intro hh
  let := S.subtype.toAlgebra
  have hi : IsIntegral K (ψ X) := IsIntegral.map_of_comp_eq φ ψ he hh
  rw [show ψ X = X from Polynomial.map_X x.toRingHom] at hi
  obtain ⟨p,hp,hz⟩ := hi
  rw [← aeval_def,aeval_X_left_apply] at hz
  exact hp.ne_zero hz

/-- A valuation over the given point, using one extra transcendental
variable to force the maximal ideal to consist of nonunits. -/
theorem centered (x : A →ₐ[K] K) (j : A →ₐ[K] L) (hj : Function.Injective j) :
    ∃ V : ValuationSubring L, (∀ a, j a ∈ V) ∧ ∀ a, x a = 0 → j a ∈ V.nonunits := by
  let E := FractionRing L[X]
  let b := algebraMap L[X] E
  let k := b.comp (mapRingHom j.toRingHom)
  let S := constants x
  let l := k.comp S.subtype
  have hk : Function.Injective k :=
    (IsFractionRing.injective L[X] E).comp (Polynomial.map_injective j.toRingHom hj)
  have hn : ¬ l.IsIntegralElem (k X) := fun h => variable_not_integral x
    (RingHom.IsIntegralElem.of_map (g := k) hk h)
  let := l.toAlgebra
  obtain ⟨P,hP,hmax⟩ := Valuative.maximal (show ¬ IsIntegral S (k X) from hn)
  let c := b.comp (C : L →+* L[X])
  let V : ValuationSubring L := { P.toSubring.comap c with
    mem_or_inv_mem' := fun z => by
      change c z ∈ P ∨ c z⁻¹ ∈ P
      rw [map_inv₀]
      exact Valuative.valuation_of_maximal hP hmax (c z) }
  have he (a : A) : c (j a) = k (C a) := by
    change b (C (j a)) = b ((C a).map j.toRingHom)
    rw [Polynomial.map_C]
    rfl
  have hp (f : A[X]) (hf : f ∈ S) : k f ∈ P := P.algebraMap_mem ⟨f,hf⟩
  refine ⟨V,fun a => ?_,fun a ha => V.mem_nonunits_iff_or.mpr ?_⟩
  · change c (j a) ∈ P
    rw [he]
    exact hp _ ⟨x a,by change _ = (C a).map x.toRingHom; rw [Polynomial.map_C]; rfl⟩
  by_cases hz : j a = 0
  · exact Or.inl hz
  refine Or.inr (fun hm => hmax.1 ?_)
  have ht : k (C a * X) ∈ P := by
    apply hp
    refine ⟨0,?_⟩
    change C (0 : K) = (C a * X).map x.toRingHom
    rw [Polynomial.map_mul,Polynomial.map_C,show x.toRingHom a = 0 from ha,map_zero,zero_mul]
  change c (j a)⁻¹ ∈ P at hm
  rw [map_inv₀,he] at hm
  rw [map_mul] at ht
  have hv := P.mul_mem hm ht
  rwa [inv_mul_cancel_left₀ (hk.ne (Polynomial.C_ne_zero.mpr
    (show a ≠ 0 from fun h => hz (by rw [h,map_zero]))) |>.trans_eq (map_zero _))] at hv


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
