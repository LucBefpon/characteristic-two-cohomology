import PhaseTwo.RepFaceLine

/-!
# Removing previously occurring sections

The full-section property for a stable subspace means that every highest
line in it has all the corresponding sections in the height quotient. To
pass from one filtration stage to the next, remove these old sections
one by one. This works without sorting the original good filtration.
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

def FullSlots (P : Submodule K B) : Prop :=
  ∀ i : face d J, faceLine u i ∈ P → ∀ f : d.nabla i.val,
    ∃ x : d.W X.rep (d.height i.val), x.val ∈ P ∧
      e.slot _ i x = f ∧ ∀ j, j ≠ i → e.slot _ j x = 0

theorem slots_bot : FullSlots u e ⊥ := by
  intro i hi
  exact (faceLine_ne u i ((Submodule.mem_bot K).mp hi)).elim

variable {u e} {P T : Submodule K B}

theorem strip_slots (h : FullSlots u e P) (hex : d.Expansion)
    {m : ℤ} (x : d.W X.rep m) :
    ∃ y : d.W X.rep m, x.val - y.val ∈ P ∧
      (∀ i, faceLine u i ∈ P → e.slot m i y = 0) ∧
      (∀ i, faceLine u i ∉ P → e.slot m i y = e.slot m i x) := by
  suffices hs : ∀ S ⊆ faceHeightRow hex J m, ∃ y : d.W X.rep m,
      x.val - y.val ∈ P ∧ (∀ i ∈ S, faceLine u i ∈ P → e.slot m i y = 0) ∧
      (∀ i, faceLine u i ∉ P → e.slot m i y = e.slot m i x) by
    obtain ⟨y,hy,hh,hk⟩ := hs _ (Finset.Subset.refl _)
    refine ⟨y,hy,fun i hi => ?_,hk⟩
    by_contra hn
    exact hn (hh i (mem_faceHeightRow.mpr (slot_height e hn)) hi)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨x,by rw [sub_self];exact P.zero_mem,
      fun i hi => (Finset.notMem_empty i hi).elim,fun _ _ => rfl⟩
  | insert i S _ ih =>
    intro hs
    obtain ⟨y,hy,hh,hk⟩ := ih (fun _ hj => hs (Finset.mem_insert_of_mem hj))
    by_cases hi : faceLine u i ∈ P
    · have hm := mem_faceHeightRow.mp (hs (Finset.mem_insert_self _ _))
      subst m
      obtain ⟨v,hv,hvi,hvj⟩ := h i hi (e.slot _ i y)
      refine ⟨y-v,?_,fun j hj hj' => ?_,fun j hj => ?_⟩
      · rw [Submodule.coe_sub,sub_sub_eq_add_sub,add_sub_right_comm]
        exact P.add_mem hy hv
      · rw [map_sub]
        by_cases he : j = i
        · subst j
          rw [hvi,sub_self]
        rw [hvj j he,sub_zero,hh j ((Finset.mem_insert.mp hj).resolve_left he) hj']
      rw [map_sub,hvj j (fun he => hj (he ▸ hi)),sub_zero,hk j hj]
    refine ⟨y,hy,fun j hj hj' => hh j ?_ hj',hk⟩
    exact (Finset.mem_insert.mp hj).resolve_left fun he => hi (he ▸ hj')

theorem step_label [IsAlgClosed K] (u : Upper d J X) (p : d.SectionData)
    {a : F.P} (ht : ∀ g : G.Point K, ∀ x ∈ T, X.act g x ∈ T)
    (f : T →ₗ[K] d.nabla a)
    (hk : ∀ x : T, f x = 0 ↔ x.val ∈ P)
    (hf : ∀ g x, f ⟨X.act g x.val,ht g _ x.property⟩ = inducedAct d.weights a g (f x))
    (i : face d J) (hi : faceLine u i ∈ T) (hp : faceLine u i ∉ P) : i.val = a := by
  let z : T := ⟨_,hi⟩
  have hh := faceLine_highest u i
  apply p.induced_highest (f := f z) _ (fun h => hp ((hk z).mp h))
  constructor
  · intro t h
    rw [← hf,← map_smul]
    exact congrArg f (Subtype.ext
      ((X.act_rep _ _).symm.trans ((d.weights.mem_eig _).mp hh.1 t h)))
  intro g hg
  rw [← hf]
  exact congrArg f (Subtype.ext ((X.act_rep _ _).symm.trans (hh.2 g hg)))


end PhaseTwo.Rep
