import PhaseTwo.CReviewKernelNested

/-!
# Change of presentation of a filtered kernel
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


variable {D : Type} [CommRing D] [Algebra K D] {Z : G.AlgebraAction D}
    {e : B ≃ₐ[K] D} {q : D →ₐ[K] C}

theorem Step.transfer (h : Step X P U T) (he : PointEquivariant X Z e.toAlgHom) :
    Step Z P (U.comap e.symm.toLinearMap) (T.comap e.symm.toLinearMap) := by
  obtain ⟨hu,hs,h⟩ := h
  have ha (g : G.Point K) (x : D) : e.symm (Z.act g x) = X.act g (e.symm x) := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (congrArg (Z.act g) (e.apply_symm_apply x).symm).trans (he g (e.symm x)).symm
  have hz (g : G.Point K) (x : D) (hx : x ∈ T.comap e.symm.toLinearMap) :
      Z.act g x ∈ T.comap e.symm.toLinearMap := by
    change e.symm (Z.act g x) ∈ T
    rw [ha]
    exact hs g _ hx
  refine ⟨Submodule.comap_mono hu,hz,?_⟩
  rcases h with h | ⟨i,hi,p,hp,hk,ht⟩
  · exact Or.inl (congrArg (Submodule.comap e.symm.toLinearMap) h)
  let j := (e.symm.toLinearMap.comp (T.comap e.symm.toLinearMap).subtype).codRestrict T
    (fun x => x.property)
  have hj : Function.Surjective j := by
    intro x
    have hx : e x.val ∈ T.comap e.symm.toLinearMap := by
      change e.symm (e x.val) ∈ T
      rw [AlgEquiv.symm_apply_apply]
      exact x.property
    exact ⟨⟨e x.val,hx⟩,Subtype.ext (e.symm_apply_apply _)⟩
  refine Or.inr ⟨i,hi,p.comp j,hp.comp hj,fun x => hk (j x),fun g x => ?_⟩
  exact (congrArg p (Subtype.ext (ha g x.val))).trans (ht g (j x))

theorem Good.transfer {sep : G.separating} (h : Good sep X P f)
    (he : PointEquivariant X Z e.toAlgHom) (hq : ∀ x, q (e x) = f x) :
    Good sep Z P q := by
  obtain ⟨hf,H,_,hs,_⟩ := h
  have ho : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨e x,hq x⟩
  refine of_steps sep ho (fun n => (H.stage n).comap e.symm.toLinearMap)
    ?_ (fun n => (hs n).transfer he) ?_
  · ext x
    rw [H.zero,Submodule.mem_comap,Submodule.mem_bot,Submodule.mem_bot]
    exact map_eq_zero_iff _ e.symm.injective
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  simp only [hq,Submodule.mem_comap,AlgEquiv.toLinearMap_apply,AlgEquiv.symm_apply_apply]
  exact ⟨fun hx => H.exhaustive x hx,fun ⟨n,hn⟩ => H.le n hn⟩

end PhaseTwo.CReview.Kernel
end
