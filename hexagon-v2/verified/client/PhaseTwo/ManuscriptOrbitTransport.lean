import PhaseTwo.ManuscriptOrbitPerpendicular
import CharTwo.VertexOrbitStabilizer

/-!
# Transport of the reduced Borel intersection

The matching element carries the Lie representative to the image of
the involution. Stability in the forward direction is enough to
transport the ideal in both directions by Noetherianity.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {S B H D : Subgroup (G.Point K)} {b : G.Point K}

theorem opposite_stability (h : ∀ g ∈ S, b*g*b⁻¹ ∈ S) {a : A} (ha : a ∈ Hull.ideal S) :
    (conjugate b).pull a ∈ Hull.ideal S := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let : WellFoundedGT (Ideal A) := IsNoetherian.wf (inferInstance : IsNoetherian A A)
  let I (g : G.Point K) := Hull.ideal (S.map (MulAut.conj g).toMonoidHom)
  obtain ⟨_,⟨g,rfl⟩,hmax⟩ := wellFounded_gt.has_min (Set.range I) ⟨_,1,rfl⟩
  have hle : I g ≤ I (g*b) := by
    intro f hf
    rintro _ ⟨x,hx,rfl⟩
    apply hf
    exact ⟨_,h x hx,by change g*(b*x*b⁻¹)*g⁻¹ = g*b*x*(g*b)⁻¹; group⟩
  have he : I g = I (g*b) := eq_of_le_of_not_lt hle (hmax _ ⟨_,rfl⟩)
  have hf : (conjugate (g*b)).pull a ∈ I g := by
    rw [he]
    rintro _ ⟨x,hx,rfl⟩
    rw [← Hom.point_eval,conjugate_at]
    convert ha x hx using 2
    apply congrArg Point.eval
    change (g*b)⁻¹ * (g*b*x*(g*b)⁻¹) * (g*b) = x
    group
  intro x hx
  have hv := hf _ ⟨x,hx,rfl⟩
  rw [← Hom.point_eval,conjugate_at] at hv ⊢
  convert hv using 2
  apply congrArg Point.eval
  change b⁻¹*x*b = (g*b)⁻¹*(g*x*g⁻¹)*(g*b)
  group

theorem transfer (sep : G.separating) (hb : b ∈ B) (hle : S ≤ D ⊓ B)
    (hc : ∀ g ∈ D, b*g*b⁻¹ ∈ H)
    (he : H ⊓ B = S) (hi : Hull.ideal H ⊔ Hull.ideal B = Hull.ideal S) :
    Hull.ideal D ⊔ Hull.ideal B = Hull.ideal S := by
  have hB (g : G.Point K) (hg : g ∈ B) : b*g*b⁻¹ ∈ B :=
    B.mul_mem (B.mul_mem hb hg) (B.inv_mem hb)
  have hs (g : G.Point K) (hg : g ∈ S) : b*g*b⁻¹ ∈ S := by
    rw [← he]
    exact ⟨hc g (hle hg).1,hB g (hle hg).2⟩
  refine le_antisymm (sup_le (fun _ ha g hg => ha g (hle hg).1)
    (fun _ ha g hg => ha g (hle hg).2)) ?_
  intro a ha
  have hm := opposite_stability hs ha
  rw [← hi] at hm
  obtain ⟨f,hf,g,hg,heq⟩ := Submodule.mem_sup.mp hm
  apply Submodule.mem_sup.mpr
  refine ⟨(conjugate b⁻¹).pull f,?_,(conjugate b⁻¹).pull g,?_,?_⟩
  · intro x hx
    rw [← Hom.point_eval,conjugate_at,inv_inv]
    exact hf _ (hc x hx)
  · intro x hx
    rw [← Hom.point_eval,conjugate_at,inv_inv]
    exact hg _ (hB x hx)
  rw [← map_add,heq]
  apply sep
  intro x
  rw [← Hom.point_eval,← Hom.point_eval,conjugate_at,conjugate_at,inv_inv]
  congr 2
  group

variable [CharP K 2] [IsAlgClosed K] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {J : Finset F.P}

theorem group_scheme (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J) :
    ((G.involutionAction red.smooth).schemeStabilizer (involutionEval n hi)).ideal.radical ⊔
      Hull.ideal F.plus = Hull.ideal (fixed_torus F n ⊔ upperOn d J) := by
  have he : (G.involutionAction red.smooth).stabilizer (involutionEval n hi) = central n := by
    ext g
    rw [mem_involution_stabilizer_iff,central,Subgroup.mem_centralizer_singleton_iff,
      Commute,SemiconjBy,mul_inv_eq_iff_eq_mul]
  rw [AlgebraAction.stabilizer_radical,he]
  exact (borel_scheme red hn hi ho hj).2

theorem lie_scheme (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    {v : G.lie} (hv : G.rsq v = 0) (hb : b ∈ F.plus)
    (he : localAd b v = (psiPoint red ⟨n,hi⟩).val)
    (hs : ∀ g ∈ fixed_torus F n ⊔ upperOn d J, localAd g v = v) :
    ((G.coneAction red.smooth).schemeStabilizer (coneEval v hv)).ideal.radical ⊔
      Hull.ideal F.plus = Hull.ideal (fixed_torus F n ⊔ upperOn d J) := by
  rw [AlgebraAction.stabilizer_radical]
  obtain ⟨hh,hI⟩ := borel_scheme red hn hi ho hj
  apply transfer (G.separating_of_smooth red.smooth) hb _ _ hh hI
  · intro g hg
    exact ⟨(mem_cone_stabilizer_iff red.smooth hv _).mpr (hs _ hg),(hh.ge hg).2⟩
  intro g hg
  rw [mem_cone_stabilizer_iff] at hg
  rw [← fixes_psi red hi,← he,← localAd_mul,inv_mul_cancel_right,localAd_mul,hg]

end PhaseTwo.ManuscriptOrbit
