import SpinConeSpan
import PhaseTwo.ManuscriptLateTorsor

/-!
# Closed base change and a test for independence by infinitesimal translation
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {K : Type} [Field K]

namespace BaseChange
open OrbitOpen
open DualTest (epsilon constant slope slope_constant origin_constant)
open CharTwo.Symbol.Jets (Trunc cut)

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (p : R →ₐ[K] S) (I : Ideal R)

def along : (R ⧸ I) →ₐ[K] (S ⧸ I.map p) :=
  Ideal.quotientMapₐ _ p Ideal.le_comap_map

theorem along_mk (r : R) :
    along p I (Ideal.Quotient.mkₐ K I r) = Ideal.Quotient.mkₐ K (I.map p) (p r) := rfl

theorem cartesian :
    Cartesian p (Ideal.Quotient.mkₐ K I) (along p I) (Ideal.Quotient.mkₐ K (I.map p)) := by
  refine ⟨rfl,?_⟩
  intro W _ _ l r he
  have hh : I.map p ≤ RingHom.ker r := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change r (p b) = 0
    have hz : Ideal.Quotient.mkₐ K I b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    exact (DFunLike.congr_fun he.symm b).trans (by rw [AlgHom.comp_apply,hz,map_zero])
  let u := Ideal.Quotient.liftₐ (I.map p) r (fun _ h => hh h)
  refine ⟨u,⟨?_,rfl⟩,fun _ h => Ideal.Quotient.algHom_ext K h.2⟩
  apply Ideal.Quotient.algHom_ext K
  exact he.symm

theorem injective (hp : Fppf p.toRingHom) : Function.Injective (along p I) := by
  obtain ⟨W,_,_,u,v,hu,hc⟩ := Rep.fppf_square hp (Ideal.Quotient.mkₐ K I)
  obtain ⟨f,⟨hf,_⟩,_⟩ := (cartesian p I).lift u v hc.square
  intro b c h
  apply hu.injective
  rw [← hf,AlgHom.comp_apply,AlgHom.comp_apply,h]

theorem span (u : S) (h : ∀ x : S, ∃ a b : R, x = p a + p b * u) (x : S ⧸ I.map p) :
    ∃ a b, x = along p I a + along p I b * Ideal.Quotient.mkₐ K (I.map p) u := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ x
  obtain ⟨a,b,rfl⟩ := h x
  exact ⟨Ideal.Quotient.mkₐ K I a,Ideal.Quotient.mkₐ K I b,by
    rw [along_mk,along_mk,map_add,map_mul]⟩

/-- Over the possibly nonreduced quotient, the shifted point detects the
second coefficient. This uses just one translation over its own dual numbers. -/
theorem independent (hp : Function.Injective p) (u : S)
    (z : S →ₐ[K] Trunc S 2) (hz : z.comp p = (constant K S).comp p)
    (hu : z u = constant K S u + epsilon S)
    (a b : R) (h : p a + p b * u = 0) : a = 0 ∧ b = 0 := by
  have hε : slope K S (epsilon S) = 1 := by
    change slope K S (cut K 2 Polynomial.X) = _
    rw [DualTest.slope_cut,Polynomial.coeff_X_one]
  have hc (c : R) : z (p c) = constant K S (p c) := DFunLike.congr_fun hz c
  have ht := congrArg (slope K S) (congrArg z h)
  rw [map_add,map_mul,map_zero,hc,hc,hu,map_add,slope_constant,zero_add,
    DualTest.slope_mul,origin_constant,slope_constant,mul_zero,add_zero,map_add,slope_constant,
    hε,zero_add,mul_one,map_zero] at ht
  have hb : b = 0 := hp (ht.trans p.map_zero.symm)
  rw [hb,map_zero,zero_mul,add_zero] at h
  exact ⟨hp (h.trans p.map_zero.symm),hb⟩

end BaseChange

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
