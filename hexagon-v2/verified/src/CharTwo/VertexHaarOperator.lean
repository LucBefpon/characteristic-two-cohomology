import CharTwo.VertexHaarLie

/-!
# The intrinsic integral from the two positive products

In the middle we conjugate a positive product by the longest element
and apply the projector for even weights. Left invariance and the
square image imply invariance under the right unipotent group.
-/

noncomputable section
namespace CharTwo.AffineGroup

open CharTwo.AffineGroup.Cartier CharTwo.Lattice Vertex.Positive Symbol
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {r : d.RootGroups}

namespace Flag.Data.RootGroups

theorem P_left (r : d.RootGroups) (sep : G.separating) (l : List ↥d.roots)
    (g : G.Point K) (x : A) : r.P l (G.regularL g x) = G.regularL g (r.P l x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change field G (r.rootE i) (r.P l _) = G.regularL g (field G (r.rootE i) (r.P l _))
    rw [ih,commute sep]

theorem trace_left (r : d.RootGroups) (sep : G.separating) (g : G.Point K) (x : A) :
    r.traceOp (G.regularL g x) = G.regularL g (r.traceOp x) := r.P_left sep _ _ _

theorem P_semi (r : d.RootGroups) (l : List ↥d.roots) (x y : A) :
    r.P l (x^2*y) = x^2 * r.P l y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change field G (r.rootE i) (r.P l _) = _ * field G (r.rootE i) (r.P l _)
    rw [ih,field_product,pow_two,field_product,twice K,mul_zero,add_zero]

theorem trace_semi (r : d.RootGroups) (x y : A) :
    r.traceOp (x^2*y) = x^2 * r.traceOp y := r.P_semi _ _ _

theorem trace_torus (r : d.RootGroups) (t : TorusPoints K F.rank) (x : A) :
    r.traceOp (G.regularR (F.T.τ t)⁻¹ x) =
      (character d.rootSum t : K) • G.regularR (F.T.τ t)⁻¹ (r.traceOp x) := by
  rw [← d.rightSplit.sum_proj x,map_sum,map_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := d.right_eig a x
  rw [← map_inv,he,r.trace_weight he,map_smul,smul_smul,character_inv,character_inv,
    character_add,mul_inv_rev,Units.val_mul,← mul_assoc,← Units.val_mul,mul_inv_cancel,
    Units.val_one,one_mul]

omit [IsAlgClosed K] [CharP K 2] in
theorem commute_upper (r : d.RootGroups) (T : Module.End K A)
    (h : ∀ a, ∀ ha : a ∈ d.roots, ∀ t x,
      T (G.regularR ((r.root a ha).plus.u t) x) = G.regularR ((r.root a ha).plus.u t) (T x))
    {u : G.Point K} (hu : u ∈ F.U) (x : A) :
    T (G.regularR u x) = G.regularR u (T x) := by
  have hcl := r.upper hu
  clear hu
  induction hcl using Submonoid.closure_induction generalizing x with
  | mem _ h' =>
    obtain ⟨a,ha,t,rfl⟩ := h'
    exact h a ha t x
  | one => rw [map_one,one_apply_eq_self,one_apply_eq_self]
  | mul u w _ _ ih ik => rw [map_mul,mul_apply_eq_comp,mul_apply_eq_comp,ih,ik]

variable [Algebra.FiniteType K A]

theorem RootSpaces.trace_upper (h : r.RootSpaces) {u : G.Point K} (hu : u ∈ F.U) (x : A) :
    r.traceOp (G.regularR u x) = G.regularR u (r.traceOp x) := by
  apply r.commute_upper _ _ hu
  intro a ha t y
  apply h.pass _ (h.support.positive _ ha)
  intro l hl
  rw [wt_list] at hl
  exact LinearMap.congr_fun (h.relations.overweight l hl) y

end Flag.Data.RootGroups

variable [Algebra.FiniteType K A]

theorem Cartier.IsIntegral.right_upper {I : Module.End K A} (h : IsIntegral G I)
    (sep : G.separating) (r : d.RootGroups) {u : G.Point K} (hu : u ∈ F.U) (x : A) :
    I (G.regularR u x) = G.regularR u (I x) := by
  apply r.commute_upper _ _ hu
  intro a ha t y
  exact h.right_of_involution sep _ (by
    rw [← (r.root a ha).plus.add,CharTwo.add_self_eq_zero,(r.root a ha).plus.zero]) _

namespace Flag.Data.SectionData
variable (q : d.SectionData)

/-- Product before the middle infinitesimal torus projection. -/
def doubleRight : Module.End K A := q.parameters.traceOp.comp
  ((G.regularR q.representative.n).comp q.parameters.traceOp)

def integral : Module.End K A :=
  (G.regularR q.representative.n⁻¹).comp (d.evenProject.comp q.doubleRight)

omit [Algebra.FiniteType K A] in
theorem doubleRight_apply (x : A) : q.doubleRight x =
    q.parameters.traceOp (G.regularR q.representative.n (q.parameters.traceOp x)) := rfl

omit [Algebra.FiniteType K A] in
theorem integral_apply (x : A) : q.integral x =
    G.regularR q.representative.n⁻¹ (d.evenProject (q.doubleRight x)) := rfl

omit [Algebra.FiniteType K A] in
theorem integral_semi (x y : A) : q.integral (x^2*y) = x^2 * q.integral y := by
  have hr (g : G.Point K) (x y : A) :
      G.regularR g (x^2*y) = (G.regularR g x)^2 * G.regularR g y := by
    change G.rightPull g _ = (G.rightPull g x)^2 * G.rightPull g y
    rw [map_mul,map_pow]
  rw [integral_apply,integral_apply,doubleRight_apply,doubleRight_apply,
    RootGroups.trace_semi,hr,RootGroups.trace_semi,d.evenProject_mul,hr,
    ← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]

omit [Algebra.FiniteType K A] in
theorem integral_left (g : G.Point K) (x : A) :
    q.integral (G.regularL g x) = G.regularL g (q.integral x) := by
  rw [integral_apply,integral_apply,doubleRight_apply,doubleRight_apply,
    RootGroups.trace_left _ q.separates,← G.commutesLR g _,RootGroups.trace_left _ q.separates,
    d.evenProject_left,← G.commutesLR g _]

theorem isIntegral (h : q.parameters.RootSpaces) (hc : F.T.SelfCentralizing) (s : G.Smooth) :
    IsIntegral G q.integral where
  semi := q.integral_semi
  left := q.integral_left
  square x := map_mem_squares (G.rightPull q.representative.n⁻¹)
    (smooth_square q.separates s (h.lowest_even hc q.separates (q.lowest_at_n h x)))

end Flag.Data.SectionData
end CharTwo.AffineGroup
