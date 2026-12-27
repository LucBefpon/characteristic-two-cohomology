import PhaseTwo.ManuscriptVolumeRootDiagonal

/-!
# Determinants and traces in three separate families of directions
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

variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]
    (C : Submodule K G.lie) (D : G.lie →ₗ[K] G.lie)
    (v : I → G.lie) (u : U → G.lie) (t : V → G.lie)

abbrev volumeDet {I : Type} [Fintype I] (M : Matrix I I K) := M.det

omit [IsAlgClosed K] in
theorem blocks_det (a : I → K) (c : K)
    (hv : ∀ i, D (v i) = a i • v i) (hu : ∀ i, D (u i) = c • u i)
    (ht : ∀ i, D (t i) = t i) :
    let w := Sum.elim v (Sum.elim u t)
    ∃ M, Represents C w (D ∘ w) M ∧ volumeDet M = (∏ i, a i) * c ^ Fintype.card U := by
  intro w
  refine diagonal_eigen (I := I ⊕ U ⊕ V) C (Sum.elim a (Sum.elim (fun _ => c) (fun _ => 1))) ?_ ?_
  · rintro (i|i|i)
    · exact hv i
    · exact hu i
    · exact (ht i).trans (one_smul K _).symm
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.prod_const,Finset.card_univ,one_pow,mul_one]

omit [IsAlgClosed K] in
theorem blocks_trace (a : I → K)
    (hv : ∀ i, D (v i) = a i • v i) (hu : ∀ i, D (u i) = 0)
    (ht : ∀ i, D (t i) = 0) (ha : ∑ i, a i = 0) :
    let w := Sum.elim v (Sum.elim u t)
    ∃ M, Represents C w (D ∘ w) M ∧ M.trace = 0 := by
  intro w
  refine diagonal_trace (I := I ⊕ U ⊕ V) C (Sum.elim a (fun _ => 0)) ?_ ?_
  · rintro (i|i|i)
    · exact hv i
    · exact (hu i).trans (zero_smul K _).symm
    · exact (ht i).trans (zero_smul K _).symm
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero,ha]

end
end PhaseTwo.ManuscriptVolume
