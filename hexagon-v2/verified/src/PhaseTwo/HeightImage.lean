import PhaseTwo.HeightImageApplications
import PhaseTwo.HeightImageIrreducible

/-! # Exact graded Levi restriction for any reductive group in characteristic two -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightField CohomologyHeight
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))

local notation "L" => AlgebraicClosure K

/-- Fixing the Levi flag first, choose a common geometric position. For
all three cohomological presentations, over the original field, one has
the exact support test and the same criterion for the two graded
surjections and for strict surjectivity in ambient height. This works for
every height comparison on the target. -/
theorem classify {D : (H.extendField L).Flag} (d : D.Data) :
    ∃ (C : (G.extendField L).Flag) (u : C.Data) (w : D.P ≃ₗ[ℤ] C.P),
      Standard (ι.scalarExtension L) w d u ∧
      (∀ E : d.HeightIso ((H.extendField L).extUntwist (redH.extendField L).smooth),
        Characterization (half_preserves (HeightLevi.pullExt redH redG hι)) u w
          (read (H_base redH L) (layers_Ext (redH.extendField L) d) E)) ∧
      (∀ E : d.HeightIso ((H.extendField L).tateUntwist (redH.extendField L).smooth),
        Characterization (half_preserves (HeightLevi.pullT redH redG hι)) u w
          (read (T_base redH L) (layers_T (redH.extendField L) d) E)) ∧
      (∀ E : d.HeightIso ((H.extendField L).cupUntwist (redH.extendField L).smooth),
        Characterization (half_preserves (HeightLevi.pullH redH redG hι)) u w
          (read (BarH_base redH L) (layers_H (redH.extendField L) d) E)) := by
  obtain ⟨C,u,w,hs⟩ := standard (redH.extendField L) (redG.extendField L) hι d
  exact ⟨C,u,w,hs,
    characterize_Ext redH redG hι hs (half_preserves (HeightLevi.pullExt redH redG hι)),
    characterize_T redH redG hι hs (half_preserves (HeightLevi.pullT redH redG hι)),
    characterize_H redH redG hι hs (half_preserves (HeightLevi.pullH redH redG hι))⟩


variable (hp : ¬ Function.Injective ι.pull) (hir : AbsolutelyIrreducible G)

include redH redG hι hp hir in
theorem proper_components {D : (H.extendField L).Flag} (d : D.Data)
    {C : (G.extendField L).Flag} (u : C.Data) {w : D.P ≃ₗ[ℤ] C.P}
    (hs : Standard (ι.scalarExtension L) w d u) : WholeComponents d u w ↔ d.roots = ∅ := by
  obtain ⟨P,v,hv⟩ := hir
  have hu := irreducible_of_aligned (redG.extendField L) v u hv
  obtain ⟨b,hb⟩ := outside_nonempty (redH.extendField L) (redG.extendField L)
    hι.1 hs.torus d u (not_surjective (redG.extendField L) (proper_extension L hp))
  obtain ⟨hpos,hout⟩ := Finset.mem_sdiff.mp hb
  constructor
  · intro hc
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    exact hout (hc a ha (component_maximal hu (Finset.Subset.refl _)
      (image_mem (redG.extendField L) hι.1 hs.torus d u ha) hpos))
  intro he a ha
  rw [he] at ha
  exact (Finset.notMem_empty a ha).elim

include hp hir in
/-- In absolutely irreducible type a proper Levi restriction is surjective
on the intrinsic graded rings exactly when the Levi has no roots. -/
theorem proper_surjective_iff {D : (H.extendField L).Flag} (d : D.Data) :
    (Function.Surjective (half_preserves (HeightLevi.pullExt redH redG hι)).grMap ↔
      d.roots = ∅) ∧
    (Function.Surjective (half_preserves (HeightLevi.pullT redH redG hι)).grMap ↔
      d.roots = ∅) ∧
    (Function.Surjective (half_preserves (HeightLevi.pullH redH redG hι)).grMap ↔
      d.roots = ∅) := by
  obtain ⟨_,u,w,hs,hx,ht,hb⟩ := classify redH redG hι d
  have he := proper_components redH redG hι hp hir d u hs
  exact ⟨(hx (d.extRows (redH.extendField L))).graded.trans he,
    (ht (d.tateRows (redH.extendField L))).graded.trans he,
    (hb (CharTwo.theoremB L _ (redH.extendField L) D d).cohomological.choose).graded.trans he⟩

end
end PhaseTwo.HeightImage
