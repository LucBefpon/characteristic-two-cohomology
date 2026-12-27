import CharTwo.VertexHaarOperator
import CharTwo.Height

/-!
# The infinitesimal Borel operator

The top positive product follows projection to even weights. This
square-linear operator preserves every subspace stable under translations.
It annihilates, on the input side, all positive and toral derivatives.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Cartier
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag}
    {d : F.Data} {p : d.RootGroups}

def borel (p : d.RootGroups) : Module.End K A := p.traceOp.comp d.evenProject

theorem borel_apply (p : d.RootGroups) (x : A) :
    borel p x = p.traceOp (d.evenProject x) := rfl

theorem borel_semi (p : d.RootGroups) (x y : A) :
    borel p (x^2*y) = x^2*borel p y := by
  rw [borel_apply,d.evenProject_mul,p.trace_semi,borel_apply]

theorem borel_stable (p : d.RootGroups) (sep : G.separating)
    (S : Submodule K A) (hs : ∀ g, ∀ x ∈ S, G.regularR g x ∈ S) {x : A} (hx : x ∈ S) :
    borel p x ∈ S := by
  have he : d.evenProject x ∈ S := by
    rw [← d.rightSplit.sum_proj x,map_sum]
    apply S.sum_mem
    intro a _
    rw [d.evenProject_eig (d.right_eig a x)]
    split
    · exact d.rightSplit.proj_mem (fun t _ => hs t) hx a
    exact S.zero_mem
  have hp (l : List ↥d.roots) : p.P l (d.evenProject x) ∈ S := by
    induction l with
    | nil => exact he
    | cons i l ih =>
      exact Representation.stable_of_points sep G.rightRegular.rep S
        (by rw [G.rightRegular_points];exact hs) ih (p.rootE i).val
  exact hp _

theorem borel_torus (p : d.RootGroups) (sep : G.separating) {v : G.lie}
    (hv : v ∈ subgroupLie F.T.τ.range) (x : A) : borel p (field G v x) = 0 := by
  rw [borel_apply,← d.rightSplit.sum_proj x,map_sum,map_sum,map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [(d.right_eig a x).tangent sep hv,map_smul,d.evenProject_eig (d.right_eig a x)]
  split
  · rename_i he
    obtain ⟨b,rfl⟩ := he
    rw [F.T.dChar_neg hv,F.T.dChar_add hv,CharTwo.add_self_eq_zero,neg_zero,zero_smul,map_zero]
  rw [smul_zero,map_zero]

theorem borel_positive [Algebra.FiniteType K A] (h : p.RootSpaces) (i : d.roots)
    (x : A) : borel p (field G (p.rootE i) x) = 0 := by
  rw [borel_apply,← d.rightSplit.sum_proj x,map_sum,map_sum,map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [d.evenProject_eig ((d.right_eig a x).field_shift (p.E_weight i))]
  split
  · apply h.kills_generator i
    exact LinearMap.congr_fun (p.E_square i) _
  exact map_zero _

theorem borel_zero_weight {x : A} (hx : Eigen F 0 x) : borel p x = p.traceOp x := by
  rw [borel_apply,d.evenProject_eig hx,ite_eq_left (show evenWeight (0 : F.P) from ⟨0,by simp⟩)]

end
end PhaseTwo.Trace
