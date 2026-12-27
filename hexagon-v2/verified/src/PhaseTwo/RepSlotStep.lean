import PhaseTwo.RepSlotReduce

/-!
# A full layer followed by one induced section is full

The quotient functional and the slot map have the same target. At the new
height the former is onto and the kernel of the latter is contained in its
kernel. Finite dimensionality gives surjectivity onto the whole slot.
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

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (u : Upper d J X) (e : Rows d J X) (r : Retract X Y)

omit [Infinite K] in
theorem surj_of_kernel {M V : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : M →ₗ[K] V) (ha : Function.Surjective a) (hk : ∀ x, b x = 0 → a x = 0) :
    Function.Surjective b := by
  obtain ⟨c,hc⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  have hi : Function.Injective (b.comp c) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro v hv
    exact (Submodule.mem_bot K).mpr ((LinearMap.congr_fun hc v).symm.trans (hk (c v) hv))
  exact Function.Surjective.of_comp (g := c) (LinearMap.injective_iff_surjective.mp hi)

variable {u e} {P T : Submodule K B} (h : FullSlots u e P) (hex : d.Expansion)
    (p : d.SectionData) (le : P ≤ T) (ht : Weights.Stable X.rep.onPoints T)
    (hs : Weights.Stable X.rep.onPoints P)

include h hex p le ht hs in
theorem slot_step_new (i : face d J) [Module.Finite K (d.nabla i.val)]
    (hi : faceLine u i ∉ P)
    (hu : ∀ j : face d J, faceLine u j ∈ T → faceLine u j ∉ P → j = i)
    (f : T →ₗ[K] d.nabla i.val) (hf : Function.Surjective f)
    (hk : ∀ x : T, f x = 0 ↔ x.val ∈ P) (v : d.nabla i.val) :
    ∃ x : d.W X.rep (d.height i.val), x.val ∈ T ∧ e.slot _ i x = v ∧
      ∀ j, j ≠ i → e.slot _ j x = 0 := by
  let D := T ⊓ d.W X.rep (d.height i.val)
  let a := f.comp (Submodule.inclusion (show D ≤ T from inf_le_left))
  let b := (e.slot _ i).comp (Submodule.inclusion
    (show D ≤ d.W X.rep (d.height i.val) from inf_le_right))
  have ha : Function.Surjective a := by
    intro w
    obtain ⟨z,rfl⟩ := hf w
    by_cases hz : z.val ∈ P
    · exact ⟨0,(map_zero a).trans ((hk z).mpr hz).symm⟩
    obtain ⟨j,hj,hp,y,hy,_⟩ := active_slot h hex p le ht z.val z.property hz
    obtain rfl := hu j hj hp
    have hyT : y.val ∈ T := (sub_sub_cancel z.val y.val) ▸ T.sub_mem z.property (le hy)
    refine ⟨⟨y.val,hyT,y.property⟩,?_⟩
    exact (sub_eq_zero.mp ((map_sub f z ⟨y.val,hyT⟩).symm.trans
      ((hk _).mpr hy))).symm
  have hab (z : D) (hz : b z = 0) : a z = 0 := by
    apply (hk _).mpr
    by_contra hn
    obtain ⟨j,hj,hp,hh⟩ := active_component h hex p le ht hs
      ⟨z.val,z.property.2⟩ z.property.1 hn
    obtain rfl := hu j hj hp
    exact (hh.resolve_left (lt_irrefl _)) hz
  obtain ⟨z,hz⟩ := surj_of_kernel a b ha hab v
  obtain ⟨x,hx,hold,hnew⟩ := strip_slots h hex ⟨z.val,z.property.2⟩
  have hxT : x.val ∈ T := (sub_sub_cancel z.val x.val) ▸ T.sub_mem z.property.1 (le hx)
  refine ⟨x,hxT,(hnew i hi).trans hz,fun j hj => ?_⟩
  by_contra hn
  exact hj (hu j (faceLine_mem_of_slot u e p ht hxT hn) (fun hP => hn (hold j hP)))

include h hex p hs in
theorem slots_step [IsAlgClosed K] (fin : ∀ a, Module.Finite K (d.nabla a))
    (s : d.GoodStep X P T) : FullSlots u e T := by
  obtain ⟨hl,ht,hf⟩ := s
  rcases hf with rfl | ⟨a,_,f,hf,hk,he⟩
  · exact h
  intro i hi v
  by_cases hp : faceLine u i ∈ P
  · obtain ⟨x,hx,q⟩ := h i hp v
    exact ⟨x,hl hx,q⟩
  have ha := step_label u p ht f hk he i hi hp
  subst a
  let := fin i.val
  have ht' : Weights.Stable X.rep.onPoints T := fun g x hx =>
    (X.act_rep g x).symm ▸ ht g x hx
  exact slot_step_new h hex p hl ht' hs i hp
    (fun j hj hP => Subtype.ext (step_label u p ht f hk he j hj hP)) f hf hk v


end PhaseTwo.Rep
