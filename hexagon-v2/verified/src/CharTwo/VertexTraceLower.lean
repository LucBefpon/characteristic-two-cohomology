import CharTwo.VertexPositiveFields

/-!
# Descent of the trace to induced sections

The positive cyclic span of an induced vector is stable under every
infinitesimal action, and under the points of the opposite unipotent.
For a shifted even weight the full product is killed by every
infinitesimal action. Descending induction on root height follows from
the one-dimensional joint kernel computed in VertexSocle.
-/

noncomputable section
namespace CharTwo.AffineGroup

open CharTwo.Lattice CharTwo.AffineGroup.Cartier Vertex.Positive
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {x y : A}
    {v : G.lie} {r : d.RootGroups} {u : G.Point K}

omit [CharP K 2] in
theorem Cartier.Eigen.distinct (hx : Eigen F a x) (hy : Eigen F b x) (hab : a ≠ b) :
    x = 0 := by
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hab
  exact ht (Units.ext (smul_left_injective K hn ((hx t).symm.trans (hy t))))

omit [CharP K 2] [IsAlgClosed K] in
theorem Cartier.Eigen.scale (hx : Eigen F a x) (c : K) : Eigen F a (c • x) := by
  intro t
  rw [map_smul,hx,smul_comm]

namespace Flag.Data.RootGroups.RootSpaces

variable [Algebra.FiniteType K A]
    (h : r.RootSpaces) (hc : F.T.SelfCentralizing) (sep : G.separating)

include h hc sep

theorem cyclic_lie_initial (hx : x ∈ d.inducedSpace a) (v : G.lie) :
    field G v x ∈ cyclic r.E x := by
  obtain ⟨he,hl⟩ := (induced_iff sep).mp hx
  apply h.lie_cases hc ((field G).flip x) _ _ _ _ v
  · intro t ht
    change field G t x ∈ _
    rw [he.tangent sep ht]
    exact Submodule.smul_mem _ _ (cyclic_self _ _)
  · intro b hb
    exact cyclic_step (cyclic_self r.E x) ⟨b,hb⟩
  intro b hb
  change field G (r.root b hb).minus.vector x ∈ _
  rw [hl.kills sep]
  exact Submodule.zero_mem _

theorem cyclic_lie_word (hx : x ∈ d.inducedSpace a) (l : List ↥d.roots) (v : G.lie) :
    field G v (word r.E l x) ∈ cyclic r.E x := by
  induction l generalizing v with
  | nil => exact h.cyclic_lie_initial hc sep hx v
  | cons i l ih =>
    have he := ih (G.model.ad v (r.rootE i))
    rw [bracket] at he
    exact (Submodule.add_mem_iff_left _ (cyclic_step (ih v) i)).mp he

theorem cyclic_lie (hx : x ∈ d.inducedSpace a) (hy : y ∈ cyclic r.E x) (v : G.lie) :
    field G v y ∈ cyclic r.E x := by
  induction hy using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨l,rfl⟩ := hm
    exact h.cyclic_lie_word hc sep hx l v
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => rw [map_add];exact Submodule.add_mem _ ih ik
  | smul _ _ _ ih => rw [map_smul];exact Submodule.smul_mem _ _ ih

theorem cyclic_lower_word (hx : x ∈ d.inducedSpace a) (hu : u ∈ F.Uminus)
    (l : List ↥d.roots) : G.regularR u (word r.E l x) ∈ cyclic r.E x := by
  induction l with
  | nil =>
    change G.regularR u x ∈ _
    rw [((induced_iff sep).mp hx).2 u hu]
    exact cyclic_self _ _
  | cons i l ih =>
    change G.regularR u (field G (r.rootE i) (word r.E l x)) ∈ _
    rw [CharTwo.AffineGroup.Cartier.conjugate]
    exact h.cyclic_lie hc sep hx ih _

omit h hc [Algebra.FiniteType K A] in
theorem trace_eigen (r : d.RootGroups) (hx : x ∈ d.inducedSpace (d.rootSum+(a+a))) :
    Eigen F (-(a+a)) (r.traceOp x) := by
  have := r.trace_weight ((induced_iff sep).mp hx).1
  rwa [neg_add_rev,add_assoc,neg_add_cancel,add_zero] at this

omit h hc [Algebra.FiniteType K A] in
theorem trace_torus (r : d.RootGroups) (hx : x ∈ d.inducedSpace (d.rootSum+(a+a)))
    (ht : v ∈ subgroupLie F.T.τ.range) : field G v (r.traceOp x) = 0 := by
  rw [(trace_eigen sep r hx).tangent sep ht,F.T.dChar_neg ht,F.T.dChar_add ht,
    CharTwo.add_self_eq_zero,neg_zero,zero_smul]

theorem trace_on_weight (hx : x ∈ d.inducedSpace (d.rootSum+(a+a)))
    (hv : F.T.Weight b v) : field G v (r.traceOp x) = 0 := by
  by_cases hz : r.traceOp x = 0
  · rw [hz,map_zero]
  suffices ∀ n : ℕ, ∀ c, -(n:ℤ) < d.height c → ∀ w : G.lie, F.T.Weight c w →
      field G w (r.traceOp x) = 0 by
    exact this ((-d.height b).toNat+1) b (by omega) _ hv
  intro n
  induction n with
  | zero =>
    intro c hgt w hw
    exact h.positive_kills hw (by omega) _
  | succ n ih =>
    intro c hgt w hw
    by_cases hz' : c = 0
    · subst c
      exact trace_torus sep r hx (hc _ hw)
    have hm : field G w (r.traceOp x) ∈ cyclic r.E x :=
      h.cyclic_lie_word hc sep hx Finset.univ.toList w
    have hk (i : d.roots) : r.E i (field G w (r.traceOp x)) = 0 := by
      have ht := ih _ (show -(n:ℤ) < d.height (i.val+c) by
        rw [d.height_add]
        have := h.support.positive _ i.property
        omega) _ ((r.E_weight i).ad hw)
      rw [bracket,show field G (r.rootE i) (r.traceOp x) = 0 from h.kills_trace i x,
        map_zero,add_zero] at ht
      exact ht
    obtain ⟨k,hk⟩ := h.socle hz hm hk
    have he := trace_eigen sep r hx
    exact (he.field_shift hw).distinct (hk ▸ he.scale k) (fun he => hz' (add_left_cancel
      (he.trans (add_zero _).symm)))

theorem kills_all (hx : x ∈ d.inducedSpace (d.rootSum+(a+a))) (v : G.lie) :
    field G v (r.traceOp x) = 0 := by
  apply h.kills hc _ _ _ v
  · exact fun _ ht => trace_torus sep r hx ht
  · exact fun b hb => h.kills_trace ⟨b,hb⟩ x
  exact fun b hb => h.trace_on_weight hc sep hx (r.root b hb).minus.vector_weight

theorem trace_lower (hx : x ∈ d.inducedSpace (d.rootSum+(a+a))) :
    Lower F (r.traceOp x) := by
  by_cases hz : r.traceOp x = 0
  · intro u _
    rw [hz,map_zero]
  apply lower_of_generators r
  intro b hb t
  let q := (r.root b hb).minus
  let z := q.u t
  have hm : G.regularR z (r.traceOp x) ∈ cyclic r.E x :=
    h.cyclic_lower_word hc sep hx ((r.root b hb).negative t) Finset.univ.toList
  have hk (i : d.roots) : r.E i (G.regularR z (r.traceOp x)) = 0 := by
    have he := congrArg (G.regularR z) (h.kills_all hc sep hx (localAd z⁻¹ (r.rootE i)))
    rw [CharTwo.AffineGroup.Cartier.conjugate,← localAd_mul,mul_inv_cancel,localAd_one,map_zero] at he
    exact he
  obtain ⟨c,hc'⟩ := h.socle hz hm hk
  have he : c^2 • r.traceOp x = (1:K) • r.traceOp x := by
    rw [pow_two,mul_smul,hc',← map_smul,hc',← mul_apply_eq_comp,← map_mul,
      show z*z = 1 by unfold z; rw [← q.add,CharTwo.add_self_eq_zero,q.zero],
      map_one,one_apply_eq_self,one_smul]
  have hc₁ : c = 1 := frobenius_inj K 2 (by
    rw [frobenius_def,frobenius_def,one_pow]
    exact smul_left_injective K hz he)
  rw [hc₁,one_smul] at hc'
  exact hc'.symm

theorem trace_root (s : G.Smooth) (hx : x ∈ d.inducedSpace (d.rootSum+(a+a))) :
    ∃ y ∈ d.inducedSpace a, y^2 = r.traceOp x := by
  have hh := smooth_square sep s (h.kills_all hc sep hx)
  obtain ⟨y,hy⟩ := squares_root (fun z => IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)) hh
  refine ⟨y,inducedSpace_root ?_,hy⟩
  rw [hy,induced_iff sep]
  exact ⟨trace_eigen sep r hx,h.trace_lower hc sep hx⟩

end Flag.Data.RootGroups.RootSpaces
end CharTwo.AffineGroup
