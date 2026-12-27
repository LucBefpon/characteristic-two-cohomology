import PhaseTwo.ManuscriptTableGReflections
import PhaseTwo.ManuscriptBruhatMaximum
import PhaseTwo.ABComplementOdd

/-!
# A semisimple G₂ class at the short reflection

Use the coroot of the highest short root at a primitive cube root.
The long root groups centralize this torus point. Conjugation by the
opposite highest short root subgroup puts it into the proposed cell.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

namespace SemisimpleClass

variable {p : d.RootGroups} {z : Kˣ} {a : F.P} {x : G.lie}

def torus (z : Kˣ) : TorusPoints K F.rank := cocharacter (d.coroot (rt ht 2 1)) z

def toral (z : Kˣ) : G.Point K := F.T.τ (torus ht z)

theorem exists_unit (K : Type) [Field K] [IsAlgClosed K] [CharP K 2] :
    ∃ z : Kˣ, z ≠ 1 ∧ z ^ 3 = 1 :=
  ABComplement.odd_root K (d := 1) (by decide)

theorem chi (red : G.Reductive) (z : Kˣ) (i j : ℤ) :
    character (rt ht i j) (torus ht z) = z ^ i := by
  rw [torus,character_pair,pair_short ht red]

theorem order (red : G.Reductive) (h₁ : z ≠ 1) (h₃ : z^3 = 1) :
    toral ht z ∈ F.T.τ.range ∧ toral ht z ≠ 1 ∧ toral ht z ^ 3 = 1 := by
  refine ⟨⟨_,rfl⟩,?_,?_⟩
  · intro h
    have e : torus ht z = 1 := F.T.injective (h.trans (map_one F.T.τ).symm)
    have t := chi ht red z 1 0
    rw [e,character_one,zpow_one] at t
    exact h₁ t.symm
  rw [toral,← map_pow,torus,← cocharacter_pow,h₃]
  have h : cocharacter (d.coroot (rt ht 2 1)) (1 : Kˣ) = 1 := by
    funext i
    exact one_zpow _
  rw [h,map_one]

theorem fixed_long (red : G.Reductive) (h₃ : z^3 = 1) {i j : ℤ}
    (hi : i = 0 ∨ i = 3 ∨ i = -3) : character (rt ht i j) (torus ht z) = 1 := by
  rw [chi ht red]
  rcases hi with rfl|rfl|rfl
  · exact zpow_zero _
  · exact (zpow_natCast z 3).trans h₃
  rw [zpow_neg,show z^(3:ℤ) = 1 from (zpow_natCast z 3).trans h₃,inv_one]

theorem short_root (red : G.Reductive) : rt ht 2 1 ∈ d.roots :=
  (positive ht red _ _).mpr (by unfold Positive; decide)

theorem opposite_nontrivial (red : G.Reductive) (h₁ : z ≠ 1) (h₃ : z^3 = 1) :
    character (-rt ht 2 1) (torus ht z) ≠ 1 := by
  rw [character_neg,chi ht red,inv_ne_one]
  intro h
  have hz : z ^ 2 = 1 := (zpow_natCast z 2).symm.trans h
  rw [show 3 = 2 + 1 by rfl,pow_succ,hz,one_mul] at h₃
  exact h₁ h₃

theorem cell (red : G.Reductive) (h₁ : z ≠ 1) (h₃ : z^3 = 1)
    (r : d.Root (rt ht 2 1)) (hw : ∀ i, w i = d.rootReflection (rt ht 2 1) i) :
    r.minus.u 1 * toral ht z * (r.minus.u 1)⁻¹ ∈ doubleCell F w := by
  let c := character (-rt ht 2 1) (torus ht z)
  have hc : 1 + (c : K) ≠ 0 := by
    intro he
    have h : (c : K) = 1 := add_left_cancel (he.trans (CharTwo.add_self_eq_zero (1 : K)).symm)
    exact opposite_nontrivial ht red h₁ h₃ (Units.ext h)
  let u := Units.mk0 _ hc
  have hy : r.minus.u 1 * toral ht z * (r.minus.u 1)⁻¹ = r.minus.u u * toral ht z := by
    rw [r.minus.involution,mul_assoc]
    have e := r.minus.scales (torus ht z) 1
    rw [mul_one] at e
    change toral ht z * r.minus.u 1 * (toral ht z)⁻¹ = r.minus.u c at e
    rw [← eq_mul_inv_iff_mul_eq.mp e.symm,← mul_assoc,← r.minus.add]
    rfl
  have hi : F.Implements r.n w.toLinearMap := by
    rw [show w.toLinearMap = d.rootReflection (rt ht 2 1) from LinearMap.ext hw]
    exact r.implements
  let b := r.plus.u (↑(u⁻¹) : K)
  let t := F.T.τ (cocharacter (d.coroot (rt ht 2 1)) u)
  have hb : b ∈ F.plus := (r.positive _).1
  have hm : t ∈ F.plus := F.torus_plus ⟨_,rfl⟩
  have ht' : toral ht z ∈ F.plus := F.torus_plus ⟨_,rfl⟩
  refine ⟨r.n,hi,b,hb,t*b*toral ht z,F.plus.mul_mem (F.plus.mul_mem hm hb) ht',?_⟩
  rw [hy,r.gauss]
  simp only [b,t,mul_assoc]

end SemisimpleClass
end PhaseTwo.ManuscriptTable.GTwo
