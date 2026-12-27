import PhaseTwo.RepAxisAction

/-!
# Isolating one root direction

Take a torus component of an axis section with nonzero derivative. All
derivatives of at least that root height lie at the top of the same slot.
The weight forces every such derivative in a different direction to vanish.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (u : Upper d J X) (e : Rows d J X)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem stable_stage (m : ℤ) (i : face d J) :
    Weights.Stable X.rep.onPoints (e.stage m {i}) := by
  intro g x hx
  rw [X.act_rep]
  exact e.stable m {i} g x hx

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem top_slot (p : d.SectionData) {a : F.P} {x : B} {m : ℤ} {i : face d J}
    (hx : x ∈ e.stage m {i}) (hw : x ∈ d.weight X.rep a) (hn : x ≠ 0)
    (ha : m ≤ d.height a) :
    a = i.val ∧ d.weights.Highest X.rep.onPoints i.val x := by
  obtain ⟨h,hx⟩ := hx
  have hm : d.height a = m := le_antisymm
    ((d.split X.rep).height_le ((d.split X.rep).bound h) hw hn) ha
  have hh := (d.split X.rep).proj_highest ((p.parameters.contracts p.positive).rational X.rep).1
    h (i := a) hm
  rw [(d.split X.rep).proj_same hw] at hh
  have he : e.slot m i ⟨x,h⟩ ≠ 0 := by
    intro hz
    have hl : x ∈ d.W X.rep (m-1) := by
      rw [← e.empty]
      refine ⟨h,fun j _ => ?_⟩
      by_cases he : j = i
      · subst j
        exact hz
      exact hx j (fun h => he (Finset.mem_singleton.mp h))
    have hb : d.height a ≤ m-1 := (d.split X.rep).height_le ((d.split X.rep).bound hl) hw hn
    omega
  have hi : a = i.val := by
    apply p.induced_highest _ he
    refine ⟨slot_eigen e hw i,fun g hg => ?_⟩
    rw [← slot_action]
    exact congrArg (e.slot m i) (Subtype.ext ((X.act_rep g x).symm.trans (hh.2 g hg)))
  exact ⟨hi,hi ▸ hh⟩

omit [Algebra.FiniteType K A] in
theorem active_weight (sep : G.separating) {a : F.P} (p : F.Parameter a)
    {P : Submodule K B} (hs : Weights.Stable X.rep.onPoints P)
    {m : ℤ} {i : face d J} (x : d.W X.rep m)
    (hx : x.val ∈ P) (hy : x.val ∈ e.stage m {i})
    (hf : ∀ t, (e.slot m i x).val (p.u t) = t) :
    ∃ y : B, y ∈ P ∧ y ∈ e.stage m {i} ∧ y ∈ d.weight X.rep (i.val - a) ∧
      X.rep.action p.vector.val y ≠ 0 := by
  let s := d.split X.rep
  let v (b : F.P) : d.W X.rep m := ⟨s.proj b x.val,d.proj_W X x.property b⟩
  let D := (slotOne e m i).comp (raiseAt sep p.vector m)
  have hsum : ∑ b ∈ s.support x.val, v b = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact s.sum_proj x.val
  obtain ⟨b,hb⟩ : ∃ b, D (v b) ≠ 0 := by
    by_contra! hz
    have hh : D x = 1 := axis_derivative e sep p x hf
    rw [← hsum,map_sum,Finset.sum_eq_zero (fun b _ => hz b)] at hh
    exact zero_ne_one hh
  have hw := s.weight_proj b x.val
  have he : b + a = i.val := section_at_identity
    (slot_eigen e (x := raiseAt sep p.vector m (v b)) (derivative_weight p.vector_weight hw) i) hb
  refine ⟨(v b).val,s.proj_mem (S := P) (fun t _ => hs t) hx b,
    s.proj_mem (S := e.stage m {i}) (fun t _ => stable_stage e _ _ t) hy b,?_,?_⟩
  · rw [← he,add_sub_cancel_right]
    exact hw
  intro hz
  apply hb
  rw [show D = _ from rfl,LinearMap.comp_apply,
    show raiseAt sep p.vector m (v b) = 0 from Subtype.ext hz,map_zero]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem raised_top (sep : G.separating) (p : d.SectionData)
    {a b : F.P} {v : G.lie} (hv : F.T.Weight b v)
    {i : face d J} {y : B} (hy : y ∈ e.stage (d.height i.val) {i})
    (hw : y ∈ d.weight X.rep (i.val - a)) (ha : d.height a ≤ d.height b)
    (hn : X.rep.action v.val y ≠ 0) :
    b = a ∧ d.weights.Highest X.rep.onPoints i.val (X.rep.action v.val y) := by
  have ht := Representation.stable_of_points sep X.rep _ (stable_stage e _ _) hy v.val
  have hm : d.height i.val ≤ d.height (i.val - a + b) := by
    rw [d.height_add]
    have he := d.height_add (i.val - a) a
    rw [sub_add_cancel] at he
    omega
  obtain ⟨he,hh⟩ := top_slot e p ht (derivative_weight hv hw) hn hm
  exact ⟨add_left_cancel (he.trans (sub_add_cancel i.val a).symm),hh⟩


end PhaseTwo.Rep
