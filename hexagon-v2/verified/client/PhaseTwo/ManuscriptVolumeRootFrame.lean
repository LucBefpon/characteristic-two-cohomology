import PhaseTwo.ManuscriptVolumeOrbit

/-!
# Linear frames for the quotient by an infinitesimal stabilizer
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open Module
variable {I U V W : Type} [Fintype I] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {D : V →ₗ[K] W} {v : I → V} {C : Submodule K V}

omit [IsAlgClosed K] in
theorem select [FiniteDimensional K U] (p : U →ₗ[K] V) (f : U →ₗ[K] W) :
    ∃ y : Fin (finrank K f.range) → U,
      LinearMap.range p ≤ f.ker.map p ⊔ Submodule.span K (Set.range (p ∘ y)) := by
  let b := Module.finBasis K f.range
  choose y hy using fun i => (b i).property
  refine ⟨y,?_⟩
  rintro _ ⟨u,rfl⟩
  let c := b.repr (f.rangeRestrict u)
  let t := ∑ i, c i • y i
  have hf : f t = f u := by
    have h := congrArg f.range.subtype (b.sum_repr (f.rangeRestrict u))
    rw [map_sum] at h
    dsimp only [t]
    rw [map_sum]
    simp only [map_smul,hy]
    simp only [map_smul,Submodule.subtype_apply] at h
    exact h
  refine Submodule.mem_sup.mpr ⟨_,⟨u-t,?_,rfl⟩,p t,?_,by rw [map_sub,sub_add_cancel]⟩
  · change u - t ∈ f.ker
    rw [LinearMap.mem_ker,map_sub,hf,sub_self]
  dsimp only [t]
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

structure Frame (D : V →ₗ[K] W) (v : I → V) : Prop where
  full : D.ker ⊔ Submodule.span K (Set.range v) = ⊤
  rank : finrank K D.range = Fintype.card I

omit [IsAlgClosed K] in
theorem frame_of_count [FiniteDimensional K V] (hc : C ≤ D.ker)
    (hs : C ⊔ Submodule.span K (Set.range v) = ⊤)
    (hd : finrank K D.range = Fintype.card I) :
    C = D.ker ∧ Frame D v := by
  refine ⟨Submodule.eq_of_le_of_finrank_le hc ?_,top_unique (hs.ge.trans (sup_le_sup_right hc _)),hd⟩
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.span K (Set.range v))
  rw [hs,finrank_top] at h₁
  have h₂ := D.finrank_range_add_finrank_ker
  have h₃ : finrank K (Submodule.span K (Set.range v)) ≤ Fintype.card I := finrank_range_le_card (R := K) v
  omega

omit [IsAlgClosed K] in
theorem Frame.rep (h : Frame D v) (u : V) : ∃ c : I → K, u - ∑ i, c i • v i ∈ D.ker := by
  have hu : u ∈ D.ker ⊔ Submodule.span K (Set.range v) := by rw [h.full]; trivial
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hz
  exact ⟨c,by rw [add_sub_cancel_right]; exact hx⟩

omit [IsAlgClosed K] in
theorem Frame.indep [FiniteDimensional K V] (h : Frame D v) :
    LinearIndependent K (D ∘ v) := by
  have ht : ⊤ ≤ Submodule.span K (Set.range (D.rangeRestrict ∘ v)) := by
    rintro ⟨_,u,rfl⟩ _
    obtain ⟨c,hc⟩ := h.rep u
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    refine ⟨c,Subtype.ext ?_⟩
    rw [LinearMap.mem_ker,map_sub,map_sum,sub_eq_zero] at hc
    change D.range.subtype (∑ i, c i • (D.rangeRestrict ∘ v) i) = D u
    rw [map_sum]
    simp only [Function.comp_apply,map_smul,Submodule.subtype_apply]
    simp only [map_smul] at hc
    exact hc.symm
  have hl := linearIndependent_of_top_le_span_of_card_eq_finrank ht h.rank.symm
  exact hl.map' D.range.subtype D.range.ker_subtype

omit [IsAlgClosed K] in
theorem Frame.matrix {D : G.lie →ₗ[K] W} {v : I → G.lie}
    (h : Frame D v) (w : I → G.lie) : ∃ M, Represents D.ker v w M := by
  choose c hc using fun i => h.rep (w i)
  exact ⟨Matrix.of fun i j => c j i,hc⟩

end
end PhaseTwo.ManuscriptVolume
