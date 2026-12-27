import SpinAxisTangent
import PhaseTwo.ManuscriptLateConeTorsor

/-!
# The scalar direction on the Spin cone and the two generators over the SO cone
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open ConeDescent (values values_ext values_map values_pull values_apply)
open DerivedCover
attribute [local instance] special_finite
variable [CharP K 2] {π : G.Hom (special K n alt)} {a : Axis π}

namespace Identification
variable (e : Identification a)

/-- Subtracting the scalar coordinate leaves a functional pulled back from SO. -/
theorem split_functional (f : Module.Dual K G.lie) :
    ∃ g : Module.Dual K (special K n alt).lie,
      f = g.comp π.tangent + f a.line • e.functional := by
  obtain ⟨s,hs⟩ := ConeDescent.section_exists π
  let h := f - f a.line • e.functional
  refine ⟨h.comp s,sub_eq_iff_eq_add.mp ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨t,ht⟩ := (a.kernel_line (x - s (π.tangent x))).mp
    (by rw [map_sub,hs,sub_self])
  have hz : h a.line = 0 := by
    rw [show h = _ from rfl,LinearMap.sub_apply,LinearMap.smul_apply,e.functional_line,
      smul_eq_mul,mul_one,sub_self]
  change h x = h (s (π.tangent x))
  rw [← sub_eq_zero,← map_sub,ht,map_smul,hz,smul_zero]

variable [Algebra.FiniteType K A]

def coneCoord : G.Cone := G.polyD.restrict (G.model.linear e.functional)

theorem linear_pair (f : Module.Dual K G.lie) :
    ∃ b : (special K n alt).Cone, G.polyD.restrict (G.model.linear f) =
      π.pullN b + π.pullN (algebraMap K _ (f a.line)) * e.coneCoord := by
  obtain ⟨g,hg⟩ := e.split_functional f
  let y := AlgHom.id K G.Cone
  refine ⟨(special K n alt).polyD.restrict ((special K n alt).model.linear g),?_⟩
  change values y f = values (y.comp π.pullN) g + π.pullN _ * values y e.functional
  rw [values_pull,AlgHom.commutes,← Algebra.smul_def,← map_smul,← map_add,← hg]

variable [IsAlgClosed K]

theorem cone_square (red : G.Reductive) (hπ : CentralIsogeny π) :
    ∃ b, e.coneCoord^2 = π.pullN b := by
  obtain ⟨b,hb⟩ := ConeDescent.squares red hπ e.coneCoord
  exact ⟨b,hb.symm⟩

theorem cone_span (red : G.Reductive) (hπ : CentralIsogeny π) (x : G.Cone) :
    ∃ b c, x = π.pullN b + π.pullN c * e.coneCoord := by
  obtain ⟨d,hd⟩ := e.cone_square red hπ
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective x
  induction p using MvPolynomial.induction_on with
  | C t =>
    refine ⟨algebraMap K _ t,0,?_⟩
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes,map_zero,zero_mul,add_zero]
  | add p q hp hq =>
    obtain ⟨b,c,hp⟩ := hp
    obtain ⟨i,j,hq⟩ := hq
    exact ⟨b+i,c+j,by rw [map_add,hp,hq,map_add,map_add,add_mul]; ring⟩
  | mul_X p i hp =>
    obtain ⟨b,c,hp⟩ := hp
    obtain ⟨j,hj⟩ := e.linear_pair (G.model.basis.coord i)
    rw [Restricted.linear_coord] at hj
    let t := algebraMap K (special K n alt).Cone (G.model.basis.coord i a.line)
    refine ⟨b*j+c*t*d,b*t+c*j,?_⟩
    rw [map_mul,hp,hj]
    simp only [map_add,map_mul,← hd,t]
    ring

/-- One scalar infinitesimal addition on the full cone, with all linear
coordinates specified. The action fixes every function from downstairs. -/
theorem shift (hs : Semisimple G) (hc : SimplyConnected G) (hπ : CentralIsogeny π)
    (y : G.Cone →ₐ[K] R) (t : R) (ht : t^2 = 0) :
    ∃ x : G.Cone →ₐ[K] R, x.comp π.pullN = y.comp π.pullN ∧
      x e.coneCoord = y e.coneCoord + t ∧
      ∀ f, values x f = t * algebraMap K R (f a.line) + values y f := by
  obtain ⟨x,hx⟩ := ConeDescent.one_step hs hc hπ a.line_killed ht y
  refine ⟨x,?_,?_,hx⟩
  · apply values_ext
    apply LinearMap.ext
    intro f
    rw [values_pull,values_pull,hx,LinearMap.comp_apply,a.line_killed,map_zero,map_zero,
      mul_zero,zero_add]
  change values x e.functional = values y e.functional + t
  rw [hx,e.functional_line,map_one,mul_one,add_comm]

#print axioms cone_span
#print axioms shift
end Identification

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
