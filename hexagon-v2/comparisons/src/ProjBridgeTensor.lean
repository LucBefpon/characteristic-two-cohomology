import ProjBridgeModules

/-! A local rank-one test for the sheaf tensor product. In particular,
no tensor-product assertion about sections on arbitrary opens is used. -/
noncomputable section
namespace ProjBridge.ModSheaf
open TopologicalSpace Char2Atlas
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {L M N D : ModSheaf P} {U V W : Opens Y}
    {p : Pairing L M N} (b : Pairing L M D) {x : L.obj U} {y : M.obj U}

namespace Pairing

def localMap (h : Frame (p.app U x y)) (i : V ≤ U) : N.obj V →ₗ[P.obj V] D.obj V :=
  (LinearMap.id.smulRight (D.res i (b.app U x y))).comp (h.trivial i).symm.toLinearMap

theorem localMap_res (h : Frame (p.app U x y)) (i : V ≤ U) (j : W ≤ V) (t : N.obj V) :
    D.res j (localMap b h i t) = localMap b h (j.trans i) (N.res j t) := by
  change D.res j ((h.trivial i).symm t • D.res i (b.app U x y)) =
    (h.trivial (j.trans i)).symm (N.res j t) • D.res (j.trans i) (b.app U x y)
  rw [D.scale, D.comp, h.natural]

theorem localMap_pair (hx : Frame x) (hy : Frame y) (h : Frame (p.app U x y))
    (i : V ≤ U) (s : L.obj V) (t : M.obj V) :
    localMap b h i (p.app V s t) = b.app V s t := by
  obtain ⟨a, rfl⟩ := (hx i).surjective s
  obtain ⟨c, rfl⟩ := (hy i).surjective t
  simp only [map_smul, LinearMap.smul_apply, p.natural, b.natural]
  have he : (h.trivial i).symm (N.res i (p.app U x y)) = 1 := by
    apply (h.trivial i).injective
    rw [LinearEquiv.apply_symm_apply, Frame.trivial_apply, one_smul]
  change c • a • ((h.trivial i).symm (N.res i (p.app U x y)) • D.res i (b.app U x y)) = _
  rw [he, one_smul]

theorem pure_local (h : Frame (p.app U x y)) (i : V ≤ U) (z : N.obj V) :
    ∃ (s : L.obj V) (t : M.obj V), p.app V s t = z := by
  obtain ⟨c, e⟩ := (h i).surjective z
  refine ⟨L.res i x, c • M.res i y, ?_⟩
  rw [map_smul, p.natural]
  exact e

variable {A : ι → Opens Y} {s : ∀ i, L.obj (A i)} {t : ∀ i, M.obj (A i)}
    (cov : ∀ y, ∃ i, y ∈ A i) (hs : ∀ i, Frame (s i)) (ht : ∀ i, Frame (t i))
    (h : ∀ i, Frame (p.app (A i) (s i) (t i)))

include cov hs ht h in
theorem lift_exists (U : Opens Y) (z : N.obj U) :
    ∃ d : D.obj U, ∀ i,
      D.res (inf_le_left : U ⊓ A i ≤ U) d =
        localMap b (h i) inf_le_right (N.res inf_le_left z) := by
  apply ExistsUnique.exists
  apply D.glue (fun i => U ⊓ A i) (fun _ => inf_le_left)
    (fun u => by obtain ⟨i, hi⟩ := cov u.val; exact ⟨i, u.property, hi⟩)
  intro i j
  rw [localMap_res, localMap_res, N.comp, N.comp]
  let k : (U ⊓ A i) ⊓ (U ⊓ A j) ≤ U := inf_le_left.trans inf_le_left
  obtain ⟨a, c, e⟩ := pure_local (h i) (inf_le_left.trans inf_le_right) (N.res k z)
  rw [← e, localMap_pair b (hs i) (ht i), localMap_pair b (hs j) (ht j)]

include cov hs ht h in
theorem tensor_of_frames : IsTensor p := by
  intro D b
  choose f hf using lift_exists b cov hs ht h
  have sep {U : Opens Y} {r z : D.obj U}
      (e : ∀ i, D.res (inf_le_left : U ⊓ A i ≤ U) r = D.res inf_le_left z) : r = z :=
    local_ext (fun i => U ⊓ A i) (fun _ => inf_le_left)
      (fun u => by obtain ⟨i, hi⟩ := cov u.val; exact ⟨i, u.property, hi⟩) e
  let g : Hom N D := {
    app U := {
      toFun := f U
      map_add' := by
        intro r z
        apply sep
        intro i
        rw [hf, map_add, map_add, map_add, hf, hf]
      map_smul' := by
        intro a z
        apply sep
        intro i
        dsimp only [RingHom.id_apply]
        rw [hf, N.scale, map_smul, D.scale, hf] }
    natural := by
      intro U V j z
      apply sep
      intro i
      let k : V ⊓ A i ≤ U ⊓ A i := inf_le_inf_right _ j
      change D.res _ (f V _) = D.res _ (D.res j (f U z))
      rw [hf, D.comp, ← D.comp (inf_le_left : U ⊓ A i ≤ U) k, hf, localMap_res, N.comp, N.comp] }
  refine ⟨g, ?_, ?_⟩
  · intro U u v
    apply sep
    intro i
    change D.res _ (f U _) = _
    rw [hf, ← p.natural, localMap_pair b (hs i) (ht i), b.natural]
  · intro q eq
    apply Hom.ext
    intro U z
    apply sep
    intro i
    change D.res _ (q.app U z) = D.res _ (f U z)
    rw [← q.natural, hf]
    obtain ⟨a, c, e⟩ := pure_local (h i) inf_le_right (N.res (inf_le_left : U ⊓ A i ≤ U) z)
    rw [← e, eq, localMap_pair b (hs i) (ht i)]

end Pairing
end ProjBridge.ModSheaf
end
