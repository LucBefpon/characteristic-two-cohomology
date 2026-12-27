import PhaseTwo.CReviewKernelBase

/-!
# The part of each height row in a nested restriction kernel
-/

noncomputable section
namespace PhaseTwo.CReview.Kernel

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep LeviCheck
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {K A B C : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J L : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {f : B →ₐ[K] C}
    {P : d.Λ → Prop} {T U : Submodule K B}


structure Change (r : Orbit.Rows d J X) (s : Orbit.Rows d L Y) (f : B →ₐ[K] C) : Prop where
  sub : FaceData.face d L ≤ FaceData.face d J
  roots : L ⊆ d.roots
  equiv : PointEquivariant X Y f
  strict : ∀ m : ℤ, (d.W X.rep m).map f.toLinearMap = d.W Y.rep m
  graded : s.equiv.toAlgHom.comp (grRes equiv) =
    ((faceProj d L roots).comp (faceIncl d J)).comp r.equiv.toAlgHom

variable {r : Orbit.Rows d J X} {s : Orbit.Rows d L Y}
  {m : ℤ} {x : B} {S : Finset (FaceData.face d J)} {i : FaceData.face d J}

theorem slot (a : Change r s f) (hx : x ∈ d.W X.rep m) (i : FaceData.face d L) :
    s.slot m i ⟨f x,a.equiv.map_W hx⟩ = r.slot m ⟨i.val,a.sub i.property⟩ ⟨x,hx⟩ := by
  have he : s.equiv (grRes a.equiv (d.leading X m x hx)) =
      faceProj d L a.roots (faceIncl d J (r.equiv (d.leading X m x hx))) :=
    DFunLike.congr_fun a.graded _
  rw [grRes_leading] at he
  apply Subtype.ext
  rw [Orbit.Rows.slot_apply,Orbit.Rows.slot_apply,he,faceProj_coeff,
    faceIncl_coeff,faceToΛ_val,dite_eq_left (a.sub i.property)]

theorem lower_iff (a : Change r s f) (hx : x ∈ d.W X.rep m) :
    f x ∈ d.W Y.rep (m-1) ↔
      ∀ i : FaceData.face d J, i.val ∈ FaceData.face d L → r.slot m i ⟨x,hx⟩ = 0 := by
  rw [← s.empty]
  constructor
  · rintro ⟨_,h⟩ i hi
    exact (slot a hx ⟨i.val,hi⟩).symm.trans (h _ (Finset.notMem_empty _))
  intro h
  exact ⟨a.equiv.map_W hx,fun i _ => (slot a hx i).trans (h _ i.property)⟩

def part (r : Orbit.Rows d J X) (f : B →ₐ[K] C) (m : ℤ)
    (S : Finset (FaceData.face d J)) : Submodule K B :=
  r.stage m S ⊓ LinearMap.ker f.toLinearMap

theorem stable (a : Change r s f) (m : ℤ) (S : Finset (FaceData.face d J))
    (g : G.Point K) (x : B) (hx : x ∈ part r f m S) : X.act g x ∈ part r f m S := by
  refine ⟨r.stable m S g x hx.1,?_⟩
  change f (X.act g x) = 0
  rw [a.equiv,show f x = 0 from hx.2,map_zero]

theorem full (a : Change r s f) (e : d.Expansion) (m : ℤ) :
    part r f m ((faceHeightRow e J m).filter (fun i => i.val ∉ FaceData.face d L)) =
      d.W X.rep m ⊓ LinearMap.ker f.toLinearMap := by
  ext x
  constructor
  · exact fun hx => ⟨hx.1.choose,hx.2⟩
  intro hx
  have hz : f x = 0 := hx.2
  have hl := (lower_iff a hx.1).mp (by rw [hz]; exact Submodule.zero_mem _)
  have h : x ∈ r.stage m (faceHeightRow e J m) := (r.full e m).symm ▸ hx.1
  refine ⟨⟨hx.1,fun i hi => ?_⟩,hx.2⟩
  by_cases hm : i.val ∈ FaceData.face d L
  · exact hl i hm
  exact h.choose_spec i (fun hi' => hi (Finset.mem_filter.mpr ⟨hi',hm⟩))

def entry (r : Orbit.Rows d J X) (f : B →ₐ[K] C) (m : ℤ) (S : Finset (FaceData.face d J))
    (i : FaceData.face d J) : part r f m S →ₗ[K] d.nabla i.val :=
  (r.entry m S i).comp (Submodule.inclusion inf_le_left)

/-- A lift supported on one discarded label restricts to lower height.
Subtracting a strict lift at that lower height preserves its leading term. -/
theorem entry_surj (a : Change r s f) (hm : d.height i.val = m) (hi : i ∈ S)
    (hl : i.val ∉ FaceData.face d L) : Function.Surjective (entry r f m S i) := by
  intro y
  obtain ⟨⟨x,hx⟩,he⟩ := r.entry_surj hm (Finset.mem_singleton_self i) y
  obtain ⟨hx,hx'⟩ := hx
  change r.slot m i ⟨x,hx⟩ = y at he
  have hxy : f x ∈ d.W Y.rep (m-1) := by
    apply (lower_iff a hx).mpr
    intro j hj
    exact hx' j (fun h => hl (Finset.mem_singleton.mp h ▸ hj))
  rw [← a.strict] at hxy
  obtain ⟨z,hz,hzx⟩ := hxy
  change f z = f x at hzx
  rw [← r.empty] at hz
  obtain ⟨hz,hz'⟩ := hz
  let w : d.W X.rep m := ⟨x,hx⟩ - ⟨z,hz⟩
  have hw (j : FaceData.face d J) : r.slot m j w = r.slot m j ⟨x,hx⟩ := by
    rw [show w = _ from rfl,map_sub,hz' j (Finset.notMem_empty _),sub_zero]
  have hs : w.val ∈ part r f m S := by
    refine ⟨⟨w.property,fun j hj => (hw j).trans (hx' j ?_)⟩,?_⟩
    · intro h
      exact hj ((Finset.mem_singleton.mp h).symm ▸ hi)
    change f (x-z) = 0
    rw [map_sub,hzx,sub_self]
  exact ⟨⟨w.val,hs⟩,(hw i).trans he⟩

end PhaseTwo.CReview.Kernel
end
