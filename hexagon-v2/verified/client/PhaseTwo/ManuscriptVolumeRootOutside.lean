import PhaseTwo.ManuscriptVolumeRootEigen

/-!
# The outside weight and the fixed torus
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

open CharTwo.Vertex CharTwo.Highest CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart Module
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

variable {p : dL.RootGroups} {q : d.RootGroups}
    {s : Pos dL → (↥dL.cascade → K)} {t : Tor dL → (Fin FL.rank → K)}

theorem outside_mem (red : G.Reductive) (redL : L.Reductive) (hj : OppositionStable d J)
    (hw : ∀ hs : d.RootSupport, ∀ a, w a = d.w₀ (w_J hs hj.1 a))
    (hf : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    (h : RootPosition d ι dL e w) :
    (∑ i : outside d J dL e, i.val) ∈ Submodule.span ℤ (levi_cascade dL e : Set F.P) := by
  obtain ⟨hs,hd,_⟩ := reductive_root_hypotheses d red
  obtain ⟨hu,_,hex,_⟩ := reductive_root_hypotheses dL redL
  let p := d.orderSectionData red
  have hc := cascade_push h (InvolutionCascade.of_w₀ hu.signed hex)
  have ht := delta_span hs hd p.opposes p.representative hj (hw hs) hc
  have he := eq_sub_iff_add_eq.mpr (outside_sum h hf)
  rw [he]
  exact Submodule.sub_mem _ ht (Submodule.sum_mem _ fun i hi => Submodule.subset_span hi)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem negative (h : RootPosition d ι dL e w) :
    Submodule.span ℤ (levi_cascade dL e : Set F.P) ≤ antiFixed w := by
  apply Submodule.span_le.mpr
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  exact (mem_antiFixed w _).mpr ((h.positive _).mp (dL.recursion.subset hi)).2

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem torus_det (h : RootPosition d ι dL e w) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1)
    (hx : (∑ i : outside d J dL e, i.val) ∈ Submodule.span ℤ (levi_cascade dL e : Set F.P))
    (C : Submodule K G.lie) (p : dL.RootGroups) (q : d.RootGroups)
    (s : Pos dL → (↥dL.cascade → K)) (t : Tor dL → (Fin FL.rank → K)) :
    let v := vec ι q p e J s t
    ∀ g ∈ fixed_torus F n, ∃ M, Represents C v (localAd g ∘ v) M ∧ volumeDet M = 1 := by
  intro v g hg
  obtain ⟨z,rfl⟩ := (norm_points hn hi).ge hg
  obtain ⟨u,hu,hc⟩ := hn z
  have hz (a : F.P) (ha : a ∈ Submodule.span ℤ (levi_cascade dL e : Set F.P)) :
      (character a (z*u) : K) = 1 := by
    rw [character_mul,← hc,LinearEquiv.coe_coe,(mem_antiFixed w _).mp (negative h ha),
      character_neg,mul_inv_cancel,Units.val_one]
  dsimp only
  rw [hu,← map_mul]
  obtain ⟨M,hM,he⟩ := eigen h (fun a ha => hz a (Submodule.subset_span ha)) C J p q s t
  exact ⟨M,hM,he.trans (by rw [hz _ hx,one_pow,one_mul])⟩

end
end PhaseTwo.ManuscriptVolume
