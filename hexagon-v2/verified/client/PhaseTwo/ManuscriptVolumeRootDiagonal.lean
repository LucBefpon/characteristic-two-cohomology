import PhaseTwo.ManuscriptVolumeRootFrame

/-!
# Diagonal matrices on the tangent quotient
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

variable {I B' : Type} [Fintype I] {C : Submodule K G.lie} {v w' : I → G.lie}

omit [IsAlgClosed K] in
theorem diagonal (a : I → K) (he : ∀ i, w' i = a i • v i) :
    Represents C v w' (Matrix.diagonal a) := by
  intro j
  rw [he,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Matrix.diagonal_apply_eq,sub_self]
  · exact C.zero_mem
  intro i _ hij
  rw [Matrix.diagonal_apply_ne a hij,zero_smul]

omit [IsAlgClosed K] in
theorem diagonal_eigen (C : Submodule K G.lie) (a : I → K)
    (he : ∀ i, w' i = a i • v i) {k : K} (hk : ∏ i, a i = k) :
    ∃ M, Represents C v w' M ∧ M.det = k :=
  ⟨_,diagonal a he,Matrix.det_diagonal.trans hk⟩

omit [IsAlgClosed K] in
theorem diagonal_trace (C : Submodule K G.lie) (a : I → K)
    (he : ∀ i, w' i = a i • v i) (hk : ∑ i, a i = 0) :
    ∃ M, Represents C v w' M ∧ M.trace = 0 :=
  ⟨_,diagonal a he,(Matrix.trace_diagonal _).trans hk⟩

omit [IsAlgClosed K] in
theorem prod_char (a : I → F.P) (x : TorusPoints K F.rank) :
    (∏ i, (character (a i) x : K)) = (character (∑ i, a i) x : K) := by
  suffices ∀ s : Finset I, (∏ i ∈ s, (character (a i) x : K)) =
      (character (∑ i ∈ s, a i) x : K) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,character_add,Units.val_mul]

omit [IsAlgClosed K] in
theorem axis_sum (T : G.Torus F.rank) {t : G.lie} (ht : t ∈ subgroupLie T.τ.range)
    {P : Finset F.P} (hp : ∀ i ∈ P, T.dChar i t = 0)
    (a : I → F.P) (ha : ∑ i, a i ∈ Submodule.span ℤ (P : Set F.P)) :
    ∑ i, T.dChar (a i) t = 0 := by
  let f := (T.differentialAt t ht).toIntLinearMap
  have hl : Submodule.span ℤ (P : Set F.P) ≤ f.ker :=
    Submodule.span_le.mpr fun i hi => LinearMap.mem_ker.mpr (hp i hi)
  have h := LinearMap.mem_ker.mp (hl ha)
  rw [map_sum] at h
  exact h

end
end PhaseTwo.ManuscriptVolume
