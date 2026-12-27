import PhaseTwo.ManuscriptSteinbergDomain
import PhaseTwo.ManuscriptPicardCenter
import PhaseTwo.RepDTorus
import PhaseTwo.DerivedCenter

/-! # Locating torus-fixed points in the dense cell -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open _root_.PhaseTwo.Rep _root_.PhaseTwo.Derived CharTwo.PhaseTwo.AC
open CharTwo.Symbol
namespace Center
variable [IsAlgClosed K] [Algebra.FiniteType K A] {x : G.Point R}

theorem fixed [IsDomain A] (hc : G.GeometricallyConnected) (g : Geometry d)
    {b : G.Point K} (hb : ∀ t, b * F.T.τ t = F.T.τ t * b) : b ∈ F.T.τ.range := by
  let T := F.T
  let μ := d.twiceRho
  have hg (z : Kˣ) : T.flow μ z b = b := by
    rw [T.flow_eq,← hb,mul_inv_cancel_right]
  obtain ⟨_,⟨p,hp,q,hq,rfl⟩,_,⟨s,hs,y,hy,rfl⟩,he⟩ := Flags.meet hc g b
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hs
  have hu' := reverse_rising T (g := b⁻¹) (μ := μ) (fun z => by rw [map_inv,hg]) hu
  rw [inv_inv] at hu'
  have ht' : b * t * b⁻¹ ∈ T.τ.range := by
    obtain ⟨s,rfl⟩ := ht
    exact ⟨s,by rw [hb,mul_inv_cancel_right]⟩
  have hs' : b * (t * u) * b⁻¹ ∈ T.half μ := by
    have h := (T.half μ).mul_mem (T.torus_half _ ht') (T.rising_half _ hu')
    simpa only [mul_assoc,inv_mul_cancel_left] using h
  apply fixed_cell T hg
  refine ⟨_,(T.half μ).mul_mem ((T.half μ).inv_mem hs') hp,
    _,(T.half (-μ)).mul_mem hq ((T.half (-μ)).inv_mem hy),?_⟩
  dsimp only at he ⊢
  rw [mul_assoc _ p,← mul_assoc p,he]
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel,inv_mul_cancel,mul_one]

theorem ground [IsDomain A] (hc : G.GeometricallyConnected) (g : Geometry d) :
    Subgroup.center (G.Point K) ≤ F.T.τ.range :=
  fun _ hx => fixed hc g (fun _ => (Subgroup.mem_center_iff.mp hx _).symm)


end Center

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
