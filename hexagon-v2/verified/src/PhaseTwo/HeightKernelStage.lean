import PhaseTwo.HeightKernelRelative
import PhaseTwo.ABDegreeFinite

/-! # One finite stage contains every projection above the cutoff -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}


omit [IsAlgClosed K] in
theorem finite_orbit (V : L.Representation M) (x : M) :
    ∃ S : Submodule K M, Module.Finite K S ∧ Weights.Stable V.onPoints S ∧ x ∈ S := by
  classical
  let S := Submodule.span K (Set.range (fun g => V.onPoints g x))
  let e := Module.Basis.ofVectorSpace K A
  obtain ⟨I,hI⟩ := Bar.FiniteGroup.slices_finite e (V.coact x)
  let B := I.image (fun i => Bar.FiniteGroup.slice (e.coord i) (V.coact x))
  have hle : S ≤ Submodule.span K (B : Set M) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,rfl⟩
    change Bar.FiniteGroup.slice g.eval.toLinearMap (V.coact x) ∈ _
    rw [← hI I (Finset.Subset.refl I),map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Bar.FiniteGroup.slice_simple]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  have := Module.Finite.span_of_finite K B.finite_toSet
  refine ⟨S,Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle),?_,Submodule.subset_span ⟨1,?_⟩⟩
  · intro g
    change S ≤ S.comap (V.onPoints g)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h,rfl⟩
    exact Submodule.subset_span ⟨g*h,by simp only [map_mul,mul_apply_eq_comp]⟩
  simp only [map_one,one_apply_eq_self]

theorem finite_stage (J : GoodFiltrationSub d V S) (hx : Relative d V S m x) :
    ∃ n, Relative d V (J.stage n) m x := by
  obtain ⟨P,hP,hp,h⟩ := finite_orbit V x
  have : Module.Finite K ↥(P ⊓ S) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
  obtain ⟨n,hn⟩ := common_stage J (show P ⊓ S ≤ S from inf_le_right)
  exact ⟨n,fun g i hi => hn ⟨relative_mem hp h g i hi,hx g i hi⟩⟩


end
end PhaseTwo.HeightKernel
