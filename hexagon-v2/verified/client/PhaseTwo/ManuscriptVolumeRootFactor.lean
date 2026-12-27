import PhaseTwo.ManuscriptVolumeRootWeight
import PhaseTwo.ManuscriptVolumeRootRotate

/-!
# Dilation of the Lie representative and its determinant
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

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem unit_root (c : Kˣ) (hc : ∃ s : K, s^2 = (c:K)) : ∃ s : Kˣ, s^2 = c := by
  obtain ⟨s,hs⟩ := hc
  have hn : s ≠ 0 := fun h => c.ne_zero (by rw [← hs,h,zero_pow (by decide : 2 ≠ 0)])
  exact ⟨Units.mk0 s hn,Units.ext (by rw [Units.val_pow_eq_pow_val];exact hs)⟩

theorem factor (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (hj : OppositionStable d J)
    (hw : ∀ hs : d.RootSupport, ∀ a, w a = d.w₀ (w_J hs hj.1 a))
    (hf : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    (h : RootPosition d ι dL e w)
    (r : dL.CascadeParameters) (c : Kˣ)
    (q : d.RootGroups) (p : dL.RootGroups)
    (s : Pos dL → (↥dL.cascade → K)) (t : Tor dL → (Fin FL.rank → K)) :
    let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
    let v := vec ι q p e J s t
    ∃ (u : G.Point K) (M : Matrix (Idx d J dL e) (Idx d J dL e) K),
      localAd u y.val = (c:K) • y.val ∧
      Represents (G.model.ad y.val).ker v (localAd u ∘ v) M ∧
      volumeDet M = ((c ^ (-(d.degree (deltaFace d J) / 2 - additive dL)) : Kˣ) : K) := by
  intro y v
  obtain ⟨j,rfl⟩ := unit_root c (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2))
  let z := (pullPoints K e.symm.toLinearMap (cocharacter dL.η j))⁻¹
  have hu : localAd (F.T.τ z) y.val = ((j ^ 2 : Kˣ) : K) • y.val := by
    change localAd (F.T.τ z) (ι.tangent r.X) = _ • ι.tangent r.X
    unfold z
    rw [map_inv,← h.matches,← map_inv,← Hom.adjoint_map,(r.formulas redL).scale j,
      map_smul,Units.val_pow_eq_pow_val]
  have hz (a : F.P) : character a z = j ^ (-deg dL e a) := by
    unfold z
    rw [character_inv,character_pull,character_pair,zpow_neg]
    rfl
  have hk (a : F.P) (ha : a ∈ levi_cascade dL e) :
      (character a z : K) = (↑(j ^ (-2:ℤ)) : K) := by rw [hz,deg_root redL ha]
  obtain ⟨M,hM,hdet⟩ := eigen h hk (G.model.ad y.val).ker J p q s t
  refine ⟨_,M,hu,hM,hdet.trans ?_⟩
  have he := (degree_det red redL hι hj hw hf h).2
  rw [hz,← Units.val_pow_eq_pow_val,← Units.val_mul,← zpow_natCast
    (j ^ (-2:ℤ)),← zpow_mul,← zpow_add,← zpow_natCast j 2,← zpow_mul]
  congr 2
  omega

end
end PhaseTwo.ManuscriptVolume
