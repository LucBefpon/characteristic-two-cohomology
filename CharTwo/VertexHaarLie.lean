import CharTwo.VertexHaarParity

/-!
# Vanishing of all derivatives of the Haar operator

Here the lowest-weight hypothesis is only infinitesimal, as needed
after the first positive product on an arbitrary function. The joint
kernel argument works on this larger space because the cyclic span
requires only stability under the Lie algebra.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open CharTwo.AffineGroup.Cartier CharTwo.Lattice Vertex.Positive
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {a b : F.P} {x : A} {v : G.lie} {r : d.RootGroups}

namespace RootGroups

def Lowest (r : d.RootGroups) (x : A) : Prop :=
  ∀ i, ∀ hi : i ∈ d.roots, field G (r.root i hi).minus.vector x = 0

theorem Lowest.proj (hx : r.Lowest x) (a : F.P) : r.Lowest (d.rightSplit.proj a x) := by
  intro i hi
  let v := (r.root i hi).minus.vector
  change d.rightSplit.proj a x ∈ LinearMap.ker (field G v)
  apply d.rightSplit.proj_mem _ (show x ∈ LinearMap.ker (field G v) from hx i hi)
  rintro _ ⟨t,rfl⟩ y hy
  change field G v (G.regularR (F.T.τ t) y) = 0
  change field G v y = 0 at hy
  have he := congrArg (G.regularR (F.T.τ t)) hy
  have hv : F.T.Weight (-i) v := (r.root i hi).minus.vector_weight
  rw [CharTwo.AffineGroup.Cartier.conjugate,hv,map_smul,LinearMap.smul_apply,map_zero] at he
  exact (smul_eq_zero.mp he).resolve_left (Units.ne_zero _)

variable [Algebra.FiniteType K A]

namespace RootSpaces

variable (h : r.RootSpaces) (hc : F.T.SelfCentralizing) (sep : G.separating)
include h hc sep

theorem lowest_lie_word (hx : r.Lowest x) (he : Eigen F a x)
    (l : List ↥d.roots) (v : G.lie) : field G v (word r.E l x) ∈ cyclic r.E x := by
  induction l generalizing v with
  | nil =>
    apply h.lie_cases hc ((field G).flip x) _ _ _ _ v
    · intro t ht
      change field G t x ∈ _
      rw [he.tangent sep ht]
      exact Submodule.smul_mem _ _ (cyclic_self _ _)
    · intro b hb
      exact cyclic_step (cyclic_self r.E x) ⟨b,hb⟩
    intro b hb
    change field G (r.root b hb).minus.vector x ∈ _
    rw [hx b hb]
    exact Submodule.zero_mem _
  | cons i l ih =>
    have hh := ih (G.model.ad v (r.rootE i))
    rw [bracket] at hh
    exact (Submodule.add_mem_iff_left _ (cyclic_step (ih v) i)).mp hh

theorem lowest_trace (hx : r.Lowest x) (he : Eigen F a x) (ha : a+d.rootSum = -(b+b))
    (v : G.lie) : field G v (r.traceOp x) = 0 := by
  by_cases hz : r.traceOp x = 0
  · rw [hz,map_zero]
  have he' := r.trace_weight he
  rw [ha] at he'
  have ht (w : G.lie) (hw : w ∈ subgroupLie F.T.τ.range) : field G w (r.traceOp x) = 0 := by
    rw [he'.tangent sep hw,F.T.dChar_neg hw,F.T.dChar_add hw,
      CharTwo.add_self_eq_zero,neg_zero,zero_smul]
  have all (n : ℕ) : ∀ c, -(n:ℤ) < d.height c → ∀ w : G.lie, F.T.Weight c w →
      field G w (r.traceOp x) = 0 := by
    induction n with
    | zero =>
      intro c hgt w hw
      exact h.positive_kills hw (by omega) _
    | succ n ih =>
      intro c hgt w hw
      by_cases hz' : c = 0
      · subst c
        exact ht w (hc _ hw)
      have hm : field G w (r.traceOp x) ∈ cyclic r.E x :=
        h.lowest_lie_word hc sep hx he Finset.univ.toList w
      have hk (i : d.roots) : r.E i (field G w (r.traceOp x)) = 0 := by
        have hh := ih _ (show -(n:ℤ) < d.height (i.val+c) by
          rw [d.height_add]
          have := h.support.positive _ i.property
          omega) _ ((r.E_weight i).ad hw)
        rw [bracket,show field G (r.rootE i) (r.traceOp x) = 0 from h.kills_trace i x,
          map_zero,add_zero] at hh
        exact hh
      obtain ⟨k,hk⟩ := h.socle hz hm hk
      exact (he'.field_shift hw).distinct (hk ▸ he'.scale k) (fun he => hz' (add_left_cancel
        (he.trans (add_zero _).symm)))
  apply h.kills hc ht (fun i hi => h.kills_trace ⟨i,hi⟩ x) _ v
  intro i hi
  exact all ((-d.height (-i)).toNat+1) (-i) (by omega) _ (r.root i hi).minus.vector_weight

theorem lowest_even (hx : r.Lowest x) (v : G.lie) :
    field G v (d.evenProject (r.traceOp x)) = 0 := by
  rw [← d.rightSplit.sum_proj x,map_sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  have he := d.right_eig a x
  rw [d.evenProject_eig (r.trace_weight he)]
  split
  · next ha =>
    obtain ⟨b,hb⟩ := ha
    exact h.lowest_trace hc sep (hx.proj a) he hb v
  exact map_zero _

end RootSpaces
end RootGroups

namespace SectionData
variable [Algebra.FiniteType K A] (q : d.SectionData) (h : q.parameters.RootSpaces)

include h in
theorem lowest_at_n (x : A) :
    q.parameters.Lowest (G.regularR q.representative.n (q.parameters.traceOp x)) := by
  intro i hi
  let v := (q.parameters.root i hi).minus.vector
  have hn : F.Implements q.representative.n d.w₀.toLinearMap := q.representative.acts
  have hw : F.T.Weight (d.w₀ (-i)) (localAd q.representative.n v) :=
    hn.adjoint (q.parameters.root i hi).minus.vector_weight
  have hp := h.positive_kills hw (q.positive _ (by rw [map_neg];exact q.opposes _ hi)) x
  have he := congrArg (G.regularR q.representative.n) hp
  have hs : q.representative.n * q.representative.n = 1 := by
    simpa only [q.representative.inv] using inv_mul_cancel q.representative.n
  rw [CharTwo.AffineGroup.Cartier.conjugate,← localAd_mul,hs,localAd_one,map_zero] at he
  exact he

end SectionData
end CharTwo.AffineGroup.Flag.Data
