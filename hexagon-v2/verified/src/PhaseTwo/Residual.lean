import PhaseTwo.ResidualSetup
import PhaseTwo.ResidualNull
import PhaseTwo.RepRoots

/-!
# Residual groups for the local models of Theorem C

The reduced fixed group M and the torus quotient M' are related by
a central isogeny of height at most one. The centralizer has exactly
the fixed roots, and its square-zero vectors map bijectively to those
of the quotient. No model over a perfect subfield is assumed.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [CharP K 2] [IsAlgClosed K] {r : ℕ} {T : G.Torus r} {θ : G.Hom G}

open _root_.PhaseTwo.Rep
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

variable [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n : G.Point K} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}

theorem Factors.models (h : Factors H T θ) (red : G.Reductive) :
    let hs := G.separating_of_smooth red.smooth
    let q := projection hs h.central
    letI := h.target_finite red
    (Hull.scheme H).Reductive ∧ (quotientGroup hs h.central).Reductive ∧
    CentralIsogeny (h.map hs) ∧ Function.Bijective ((h.map hs).point (R := K)) ∧
    Local.Squares (h.map hs).pull.toRingHom ∧
    (∀ (D : Type) [CommRing D] [Algebra K D] (x : G.Point D),
      q.point x = 1 ↔ x ∈ (T.splitMap.hom D).range) ∧
    Function.Surjective (q.point (R := K)) ∧
    Function.Surjective q.tangent ∧ q.tangent.ker = subgroupLie T.τ.range ∧
    Function.Bijective (lieImage q) := by
  intro hs q
  let := h.target_finite red
  exact ⟨h.source red,h.target red,h.central_isogeny red,h.bijective hs,h.squares hs,
    fun _ _ _ => fibre hs h.central,h.quotient_surjective hs,
    tangent_surjective hs h.central,tangent_kernel hs h.central,null_lift hs h.central⟩

theorem Anti.roots {hs : Function.Surjective π} (h : Anti F w n hs)
    (red : G.Reductive) (d : F.Data) (a : F.P) :
    let J := transverse (subtorus F.T hs)
    let U := Hull.torus J F.T (torus_subcentral F.T hs)
    (a ≠ 0 ∧ ∃ v : (Hull.scheme J).lie, v ≠ 0 ∧ U.Weight a v) ↔ a ∈ fixedRoots d w := by
  refine (subcentral_weights red d hs a).trans ?_
  rw [h.kernel,fixedRoots,Finset.mem_filter]

theorem transverse_groups (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n ^ 2 = 1) :
    ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
      let S := subtorus F.T hs
      let J := transverse S
      let U := Hull.torus J F.T (torus_subcentral F.T hs)
      Anti F w n hs ∧ (Hull.scheme J).Reductive ∧ IsLevi (Hull.incl J) ∧
      (∀ a, (a ≠ 0 ∧ ∃ v : (Hull.scheme J).lie, v ≠ 0 ∧ U.Weight a v) ↔ a ∈ fixedRoots d w) ∧
      ∃ θ : (Hull.scheme J).Hom (Hull.scheme J),
        (Hull.incl J).comp θ = (conjugate n).comp (Hull.incl J) ∧
        Factors (fixed θ) (inner S) θ := by
  obtain ⟨s,π,hs,h⟩ := anti_exists hn (inv_eq_of_mul_eq_one_right (by rwa [← pow_two]))
  obtain ⟨hred,hlev,_,he⟩ := h.realize red d hn hi
  exact ⟨s,π,hs,h,hred,hlev,h.roots red d,he⟩

end
end PhaseTwo.Residual
