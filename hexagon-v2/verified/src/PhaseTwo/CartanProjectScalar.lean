import PhaseTwo.CartanProjectAction
import PhaseTwo.CartanProjectProduct
import PhaseTwo.HeightCommutant

/-! # Characterization of the full height-preserving commutant by projection equations -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {R : Type} [CommRing R] [Algebra K R]
    {X : G.frobeniusTwist.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (p : Isomorphism d X J P)

theorem separate {x y : R} (h : ∀ i, project p i x = project p i y) : x = y := by
  apply read_ext p
  intro i
  rw [← at_index p i x,h,at_index]

theorem scalar_of_read (T : Module.End K R) (i : d.Λ) (c : K)
    (h : ∀ x, read d i (p.equiv (T x)) = c • read d i (p.equiv x)) :
    (project p i).comp T = c • project p i := by
  apply LinearMap.ext
  intro x
  apply read_ext p
  intro j
  rw [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,map_smul]
  by_cases he : j = i
  · rw [he,at_index,at_index,h]
  rw [away p he,away p he,smul_zero]

theorem of_scalar (T : Module.End K R) (c : d.Λ → K)
    (h : ∀ i, (project p i).comp T = c i • project p i) :
    X.rep.Intertwines X.rep T ∧ (∀ m x, x ∈ J m → T x ∈ J m) := by
  have he (i) (x) : project p i (T x) = c i • project p i x :=
    LinearMap.congr_fun (h i) x
  constructor
  · apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    apply separate p
    intro i
    have hi := (Bar.FiniteGroup.intertwines_all _ _ _).mp (rational p i) v
    rw [← hi,he,map_smul,hi,he]
  intro m x hx
  rw [row_iff p] at hx ⊢
  intro i hi
  rw [he,hx i hi,smul_zero]

variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist} (hs : UpperField.Matches F σ)
include red hs

theorem diagonal_iff (T : Module.End K R) :
    X.rep.Intertwines X.rep T ∧ (∀ m x, x ∈ J m → T x ∈ J m) ↔
      ∃ c : d.Λ → K, ∀ i, (project p i).comp T = c i • project p i := by
  refine ⟨fun h => ?_,fun ⟨c,h⟩ => of_scalar p T c h⟩
  obtain ⟨c,hc⟩ := HeightCommutant.ground red hs p T h.1 h.2
  exact ⟨c,fun i => scalar_of_read p T i _ (hc i)⟩

end
end PhaseTwo.WeightBlock
