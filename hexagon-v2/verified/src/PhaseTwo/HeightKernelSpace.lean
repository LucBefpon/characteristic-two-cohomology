import PhaseTwo.HeightKernelUntwist
import PhaseTwo.HeightKernelStrict

/-! # The height filtration on the literal kernel of an algebra map -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open CharTwo.ExtensionA204.OrbitAndOrdinary LeviCheck
variable [CharP K 2] [Algebra.FiniteType K A]


def stage (red : L.Reductive) (U : L.AlgebraAction C) (f : C →ₐ[K] D) (m : ℤ) : Submodule K C :=
  LinearMap.ker f.toLinearMap ⊓ (half (height red U)).space m

theorem stage_mono (red : L.Reductive) (U : L.AlgebraAction C) (f : C →ₐ[K] D) :
    Monotone (stage red U f) :=
  fun _ _ h => inf_le_inf_left _ ((half (height red U)).mono h)

theorem exhaustive (red : L.Reductive) (U : L.AlgebraAction C) (f : C →ₐ[K] D) (x : C) :
    (∃ m : ℤ, x ∈ stage red U f m) ↔ f x = 0 := by
  refine ⟨fun ⟨_,hx⟩ => hx.1, fun hx => ?_⟩
  obtain ⟨m,hm⟩ := (half (height red U)).exhaustive x
  exact ⟨m,hx,hm⟩

theorem stage_stable (red : L.Reductive) {U : L.AlgebraAction C} {f : C →ₐ[K] D}
    (he : U.Equivariant Y f) (m : ℤ) (u : L.Dual) (x : C) (hx : x ∈ stage red U f m) :
    U.rep.action u x ∈ stage red U f m := by
  refine ⟨?_,height_stable red U _ _ _ hx.2⟩
  change f (U.rep.action u x) = 0
  have hh := (AlgebraAction.equivariant_action.mp he) u x
  exact hh.symm.trans (by rw [show f x = 0 from hx.1,map_zero])

variable [IsAlgClosed K]

theorem untwist_stage (red : L.Reductive) {U : L.AlgebraAction C}
    {Z : L.AlgebraAction (Untwist K C)} (f : C →ₐ[K] D) (d : F.Data) (m : ℤ)
    (h : d.W Z.rep m = Untwist.sub ((half (height red U)).space m)) :
    Untwist.sub (stage red U f m) =
      LinearMap.ker (Untwist.extend f).toLinearMap ⊓ d.W Z.rep m := by
  rw [h]
  exact Submodule.ext fun x => Iff.rfl

omit [IsAlgClosed K] in
theorem untwist_image {S : Submodule K C} {T : Submodule K D} (f : C →ₐ[K] D) :
    (Untwist.sub S).map (Untwist.extend f).toLinearMap = Untwist.sub T ↔ S.map f.toLinearMap = T := by
  constructor
  · intro h
    exact Submodule.ext fun x => Submodule.ext_iff.mp h (Untwist.of K _ x)
  intro h
  exact Submodule.ext fun x => Submodule.ext_iff.mp h x.val


end
end PhaseTwo.HeightKernel
