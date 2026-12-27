import PhaseTwo.ManuscriptPicardSectionReach

/-!
# The trace differential cuts out exactly the tangent image of the family
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

theorem complement {V W I : Type} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Module.Finite K W] (u : V →ₗ[K] W) (b : W →ₗ[K] V) (m : I → V)
    (hu : Function.Surjective u) (hm : ∀ i, u (m i) = 0)
    (hs : ∀ v, ∃ i w, v = m i + b w) {v : V} (hv : u v = 0) : ∃ i, v = m i := by
  have he : Function.Injective (u.comp b) := by
    apply LinearMap.injective_iff_surjective.mpr
    intro w
    obtain ⟨v,rfl⟩ := hu w
    obtain ⟨i,t,rfl⟩ := hs v
    exact ⟨t,by rw [LinearMap.comp_apply,map_add,hm,zero_add]⟩
  obtain ⟨i,t,rfl⟩ := hs v
  rw [map_add,hm,zero_add] at hv
  have ht : t = 0 := he (hv.trans (map_zero _).symm)
  exact ⟨i,by rw [ht,map_zero,add_zero]⟩

variable [IsAlgClosed K] [Algebra.FiniteType K A] {χ : Fin F.rank → A}

theorem Rotation.along_zero (r : Rotation D) (g : Geometry d)
    (hw : Power p (D.cells z)) (he : ∀ i, restrict p G (χ i) = 0)
    (x : G.lie) (s : Fin F.rank → K) :
    Depth.gradient χ (D.cells z).eval (rightTranslate (D.cells z) (along D z x s)) = 0 := by
  obtain ⟨w,h⟩ := r.reached g z x s
  funext i
  refine (h (χ i)).symm.trans ?_
  rw [←toPoint_eval (r.on g hw),he,map_zero,map_zero,Pi.zero_apply]

theorem kernel (g : Geometry d) (hr : d.RootRank)
    (hf : Depth.FullRank χ (D.cells z).eval)
    (h : ∀ x s, Depth.gradient χ (D.cells z).eval
      (rightTranslate (D.cells z) (along D z x s)) = 0)
    {v : tangentSpace (D.cells z).eval} (hv : ∀ i, v.val (χ i) = 0) :
    ∃ x s, v = rightTranslate (D.cells z) (along D z x s) := by
  obtain ⟨q⟩ := lines g hr D
  let e := rightTranslate (D.cells z)
  let u := Depth.gradient χ (D.cells z).eval
  let b := e.toLinearMap.comp (Fintype.linearCombination K (flank q z))
  let m (y : G.lie × (Fin F.rank → K)) := e (along D z y.1 y.2)
  have hu : Function.Surjective u := fun c => by
    obtain ⟨w,hw⟩ := hf c
    exact ⟨w,funext hw⟩
  have hs (w : tangentSpace (D.cells z).eval) : ∃ i t, w = m i + b t := by
    obtain ⟨w,rfl⟩ := e.surjective w
    obtain ⟨⟨x,s,t⟩,rfl⟩ := full g q z w
    refine ⟨(x,s),t,?_⟩
    rw [sweep_apply,map_add]
    rfl
  obtain ⟨⟨x,s⟩,hw⟩ := complement u b m hu (fun y => h y.1 y.2) hs (v := v) (_root_.funext hv)
  exact ⟨x,s,hw⟩

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
