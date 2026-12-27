import PhaseTwo.RepFaceLine

/-!
# Good filtration for direct summands on a face

The projection either preserves an entire slot of a height row, or kills
it. Pulling back each stage of the face filtration gives a chain of induced
sections and equalities.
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

def faceStage (m : ℤ) (S : Finset (face d J)) : Submodule K C :=
  (e.stage m S).comap r.incl

variable (p : d.SectionData)

include u p in
theorem slot_proj {m : ℤ} (x : d.W X.rep m) (i : face d J) :
    e.slot m i (r.liftLevel d m ⟨r.proj x.val,r.proj_level x.property⟩) =
      if faceLine u i ∈ r.incl.range then e.slot m i x else 0 := by
  let y : d.W Y.rep m := ⟨r.proj x.val,r.proj_level x.property⟩
  split
  · rename_i hi
    have hk : (r.liftLevel d m y - x).val ∈ r.proj.ker := by
      change r.proj (r.incl (r.proj x.val) - x.val) = 0
      rw [map_sub,r.left_inv _,sub_self]
    apply sub_eq_zero.mp
    rw [← map_sub]
    by_contra hn
    have hz := faceLine_mem_of_slot u e p r.stable_ker hk hn
    obtain ⟨z,hz'⟩ := hi
    rw [LinearMap.mem_ker,← hz',r.left_inv z] at hz
    exact faceLine_ne u i (hz'.symm.trans (by rw [hz,map_zero]))
  rename_i hi
  by_contra hn
  exact hi (faceLine_mem_of_slot u e p r.stable_range ⟨y.val,rfl⟩ hn)

include u p in
theorem faceStage_proj {m : ℤ} {S : Finset (face d J)} {x : B}
    (hx : x ∈ e.stage m S) : r.proj x ∈ faceStage e r m S := by
  obtain ⟨h,hx⟩ := hx
  refine ⟨r.incl_level (r.proj_level h),fun i hi => ?_⟩
  refine (slot_proj u e r p ⟨x,h⟩ i).trans ?_
  rw [hx i hi,ite_self]

theorem faceStage_stable (m : ℤ) (S : Finset (face d J)) (g : G.Point K) (y : C)
    (hy : y ∈ faceStage e r m S) : Y.act g y ∈ faceStage e r m S := by
  change r.incl (Y.act g y) ∈ e.stage m S
  rw [← Y.act_rep,r.incl_act,X.act_rep]
  exact e.stable m S g _ hy

def faceEntry (m : ℤ) (S : Finset (face d J)) (i : face d J) :
    faceStage e r m S →ₗ[K] d.nabla i.val :=
  (e.entry m S i).comp ((r.incl.comp (faceStage e r m S).subtype).codRestrict _
    (fun y => y.property))

include u p in
theorem faceEntry_surj {m : ℤ} {S : Finset (face d J)} {i : face d J}
    (hm : d.height i.val = m) (hi : i ∈ S) (hr : faceLine u i ∈ r.incl.range) :
    Function.Surjective (faceEntry e r m S i) := by
  intro a
  obtain ⟨x,hx⟩ := e.entry_surj hm hi a
  refine ⟨⟨r.proj x.val,faceStage_proj u e r p x.property⟩,?_⟩
  exact (slot_proj u e r p ⟨x.val,x.property.choose⟩ i).trans ((ite_eq_left hr).trans hx)

include u p in
theorem faceStage_step (m : ℤ) (S : Finset (face d J)) (i : face d J)
    (hi : i ∉ S) (hm : d.height i.val = m) :
    d.GoodStep Y (faceStage e r m S) (faceStage e r m (insert i S)) := by
  have le : faceStage e r m S ≤ faceStage e r m (insert i S) :=
    Submodule.comap_mono (e.step m S i hi hm).1
  have hz (y : faceStage e r m (insert i S)) :
      faceEntry e r m (insert i S) i y = 0 ↔ y.val ∈ faceStage e r m S := by
    have hy : r.incl y.val ∈ e.stage m (insert i S) := y.property
    obtain ⟨hx,h⟩ := hy
    constructor
    · intro hzero
      refine ⟨hx,fun j hj => ?_⟩
      by_cases he : j = i
      · subst j
        exact hzero
      exact h j (by simp only [Finset.mem_insert,not_or];exact ⟨he,hj⟩)
    rintro ⟨_,h'⟩
    exact h' i hi
  refine ⟨le,faceStage_stable e r _ _,?_⟩
  by_cases hr : faceLine u i ∈ r.incl.range
  · refine Or.inr ⟨i.val,(faceToΛ d J i).property.2,faceEntry e r _ _ i,
      faceEntry_surj u e r p hm (Finset.mem_insert_self _ _) hr,hz,?_⟩
    intro g y
    have hy : r.incl y.val ∈ e.stage m (insert i S) := y.property
    refine Eq.trans ?_ (slot_action e m i ⟨r.incl y.val,hy.choose⟩ g)
    apply congrArg (e.slot m i)
    apply Subtype.ext
    change r.incl (Y.act g y.val) = X.act g (r.incl y.val)
    rw [← Y.act_rep,r.incl_act,X.act_rep]
  refine Or.inl (le_antisymm le ?_)
  intro y hy
  apply (hz ⟨y,hy⟩).mp
  by_contra hn
  have h : r.incl y ∈ e.stage m (insert i S) := hy
  exact hr (faceLine_mem_of_slot u e p r.stable_range (x := ⟨_,h.choose⟩) ⟨y,rfl⟩ hn)


end PhaseTwo.Rep
