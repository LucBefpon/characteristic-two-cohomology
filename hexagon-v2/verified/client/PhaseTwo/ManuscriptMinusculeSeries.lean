import PhaseTwo.ManuscriptMinusculeEnd

/-!
# Root group expansion of the extremal coefficient
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

open Polynomial
variable (u : ↥d.roots → K) 

def trail (p : d.RootGroups) (u : ↥d.roots → K) : List ↥d.roots → K → G.Point K
  | [], _ => 1
  | i :: l, t => (p.root i.val i.property).minus.u (u i*t) * trail p u l t

def velocity (p : d.RootGroups) (u : ↥d.roots → K) (l : List ↥d.roots) :=
  (l.map fun i => u i • (p.root i.val i.property).minus.vector).sum

omit [Algebra.FiniteType K A] in
theorem trail_velocity (p : d.RootGroups) (l : List ↥d.roots) :
    HasVelocity (trail p u l) (velocity p u l) := by
  induction l with
  | nil => exact HasVelocity.one G
  | cons i l ih =>
    rw [velocity,List.map_cons,List.sum_cons]
    exact (HasVelocity.parameter _ _).mul ih

def series (u : ↥d.roots → K) (ν : F.P) : List ↥d.roots → F.P → K[X]
  | [], μ => if μ = ν then 1 else 0
  | i :: l, μ => series u ν l μ + if pair μ (d.coroot i.val) = 1
      then C (u i) * X * series u ν l (μ-i.val) else 0

open CharTwo.Extension.Rigidity
variable (hp : Pinned p) (hm : IsMinuscule d lam) (hf : F.Minor lam f)

include hp hm hf
theorem expand (h : Chain p lam f μ x) (l : List ↥d.roots) (t : K) :
    G.regular x (trail p u l t * (cascade p).n) = (series u (d.w₀ lam) l μ).eval t := by
  induction l generalizing μ x with
  | nil =>
    rw [trail,one_mul,G.regular_apply,h.at_long hp hm hf,series]
    split_ifs <;> simp
  | cons i l ih =>
    let r := p.root i.val i.property
    have he : G.regular x (trail p u (i::l) t * (cascade p).n) =
        G.regular (G.regularL (r.minus.u (u i*t)) x) (trail p u l t * (cascade p).n) := by
      rw [G.regular_left,r.minus.involution,trail,mul_assoc]
    have hh := h.reflect hp hm hf i.property
    obtain ⟨hx,hw⟩ := h.weight hp.red hm hf
    rw [he,series,eval_add]
    split_ifs with hμ
    · rw [d.reflection_apply,hμ,one_smul] at hh
      rw [lower_one hp.red hm hx hw r i.property hμ,map_add,map_smul,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul,ih h,eval_mul,eval_mul,eval_C,eval_X]
      exact congrArg (_ + ·) (congrArg (_ * ·) (ih hh))
    have hb := (bounds hp.rank.support.signed hm h.weyl i.property).2
    rw [fixed hp.red hm hx hw r.minus (negative hp.red hm i.property)
      (by rw [Torus.reverse_pair]; omega),ih h,eval_zero,add_zero]

end
end PhaseTwo.ManuscriptMinuscule
