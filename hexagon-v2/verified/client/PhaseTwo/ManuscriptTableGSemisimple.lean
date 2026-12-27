import PhaseTwo.ManuscriptTableGOpen
import PhaseTwo.ManuscriptTableG2

/-!
# The order-three semisimple class at the short reflection

The cell of the short reflection contains the open Borel orbit. It is
also the unique cell with dense intersection with this semisimple
conjugacy class. The order-three representative is a point of the
given maximal torus.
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

variable {t y : G.Point K} {v : F.P ≃ₗ[ℤ] F.P}

/-- The intersection of this double cell with the conjugacy class is
dense, by the vanishing test for regular functions on the group. -/
def DenseIntersection (F : G.Flag) (t : G.Point K) (v : F.P ≃ₗ[ℤ] F.P) : Prop :=
  ∀ a : A, (∀ z : G.Point K, IsConj t z → z ∈ doubleCell F v → z.eval a = 0) →
    ∀ z : G.Point K, IsConj t z → z.eval a = 0

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem conjugate_cell (hm : y ∈ doubleCell F w) {b : G.Point K} (hb : b ∈ F.plus) :
    b*y*b⁻¹ ∈ doubleCell F w := by
  obtain ⟨n,hn,u,hu,r,hr,rfl⟩ := hm
  exact ⟨n,hn,b*u,F.plus.mul_mem hb hu,r*b⁻¹,F.plus.mul_mem hr (F.plus.inv_mem hb),
    by simp only [mul_assoc]⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem meets_open (hc : IsConj t y) (ho : OpenAt F y)
    (hd : DenseIntersection F t v) : y ∈ doubleCell F v := by
  obtain ⟨a,ha,h⟩ := ho
  have hz : ¬ ∀ z : G.Point K, IsConj t z → z ∈ doubleCell F v → z.eval a = 0 :=
    fun he => ha (hd a he y hc)
  push Not at hz
  obtain ⟨z,hz,hm,hn⟩ := hz
  obtain ⟨b,hb,rfl⟩ := h z (hc.symm.trans hz) hn
  simpa only [inv_inv,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using
    conjugate_cell hm (F.plus.inv_mem hb)

theorem cell_dense (red : G.Reductive) (hc : IsConj t y) (ho : OpenAt F y)
    (hy : y ∈ doubleCell F w) : DenseIntersection F t w := by
  intro a ha z hz
  obtain ⟨g,rfl⟩ := isConj_iff.mp (hc.symm.trans hz)
  exact group_borel_dense red ho a (fun b hb =>
    ha _ (hc.trans (isConj_iff.mpr ⟨b,rfl⟩)) (conjugate_cell hy hb)) g

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem open_cell (hc : IsConj t y) (ho : OpenAt F y) (hy : y ∈ doubleCell F w) :
    ∃ n : G.Point K, F.Implements n w.toLinearMap ∧ OpenCell F t n := by
  obtain ⟨n,hn,b,hb,c,hc',rfl⟩ := hy
  exact ⟨n,hn,b,hb,c,hc',hc,ho⟩

theorem unique_label (red : G.Reductive) (d : F.Data)
    (hc : IsConj t y) (ho : OpenAt F y) (hy : y ∈ doubleCell F w) :
    (∀ v, DenseIntersection F t v ↔ v = w) ∧
      ∀ v : F.P ≃ₗ[ℤ] F.P,
        (∃ n : G.Point K, F.Implements n v.toLinearMap ∧ OpenCell F t n) ↔ v = w := by
  obtain ⟨n,hn,hc'⟩ := open_cell hc ho hy
  have hu : ∀ v : F.P ≃ₗ[ℤ] F.P,
      (∃ n : G.Point K, F.Implements n v.toLinearMap ∧ OpenCell F t n) ↔ v = w := by
    intro v
    exact ⟨fun ⟨m,hm,h⟩ => open_cell_unique red d hm hn h hc',fun e => e.symm ▸ ⟨n,hn,hc'⟩⟩
  exact ⟨fun v => ⟨fun h => (hu v).mp (open_cell hc ho (meets_open hc ho h)),
    fun e => e.symm ▸ cell_dense red hc ho hy⟩,hu⟩

theorem short_class (hs : DerivedCover.Semisimple G)
    (hw : ∀ i, w i = d.rootReflection (rt ht 2 1) i) :
    ∃ t ∈ F.T.τ.range, t ≠ 1 ∧ t^3 = 1 ∧
      (∃ y : G.Point K, IsConj t y ∧ OpenAt F y ∧ y ∈ doubleCell F w) ∧
      (∀ v, DenseIntersection F t v ↔ v = w) ∧
      ∀ v : F.P ≃ₗ[ℤ] F.P,
        (∃ n : G.Point K, F.Implements n v.toLinearMap ∧ OpenCell F t n) ↔ v = w := by
  let red := hs.reductive
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  let sc := ManuscriptLate.Classical.g2_weights hs ht
  obtain ⟨z,h₁,h₃⟩ := exists_unit K
  let r := p.root _ (short_root ht red)
  let t := toral ht z
  let y := r.minus.u 1 * t * (r.minus.u 1)⁻¹
  have hc : IsConj t y := isConj_iff.mpr ⟨_,rfl⟩
  have ho : OpenAt F y := open_at (borel_dense ht red sc (rank.spaces hd) h₃)
  have hy : y ∈ doubleCell F w := cell ht red h₁ h₃ r hw
  obtain ⟨hm,hn,he⟩ := order ht red h₁ h₃
  exact ⟨t,hm,hn,he,⟨y,hc,ho,hy⟩,unique_label red d hc ho hy⟩

end SemisimpleClass
end PhaseTwo.ManuscriptTable.GTwo
