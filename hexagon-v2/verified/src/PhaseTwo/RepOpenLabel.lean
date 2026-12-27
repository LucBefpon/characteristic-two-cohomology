import PhaseTwo.RepObstruction

/-!
# Uniqueness of the open Weyl label

We compare arbitrary normalizer representatives of Bruhat cells
meeting the open Borel orbit, without imposing an involution condition
on the chosen representative of the cell.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

def OpenCell (F : G.Flag) (y n : G.Point K) : Prop :=
  ∃ b ∈ F.plus, ∃ c ∈ F.plus, IsConj y (b*n*c) ∧ OpenAt F (b*n*c)

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem open_cell_self {n : G.Point K} (ho : OpenAt F n) : OpenCell F n n := by
  refine ⟨1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
  rw [one_mul,mul_one]
  exact ⟨IsConj.refl _,ho⟩

theorem open_conjugate (red : G.Reductive) {n m : G.Point K} (hc : IsConj n m)
    (hn : OpenAt F n) (hm : OpenAt F m) : ∃ b ∈ F.plus, b * n * b⁻¹ = m := by
  obtain ⟨f,hf,hu⟩ := hm
  have h : ¬ ∀ b ∈ F.plus, (b * n * b⁻¹).eval f = 0 := by
    intro he
    obtain ⟨g,hg⟩ := isConj_iff.mp hc
    exact hf (hg ▸ group_borel_dense red hn f he g)
  push Not at h
  obtain ⟨b,hb,hb'⟩ := h
  obtain ⟨c,hc',he⟩ := hu _ (hc.symm.trans (isConj_iff.mpr ⟨b,rfl⟩)) hb'
  exact ⟨c⁻¹*b,F.plus.mul_mem (F.plus.inv_mem hc') hb,by
    calc _ = c⁻¹ * (b*n*b⁻¹) * c := by group
         _ = m := by rw [← he]; group⟩

theorem open_cell_unique (red : G.Reductive) (d : F.Data) {y n m : G.Point K}
    {w v : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (hm : F.Implements m v.toLinearMap)
    (ho : OpenCell F y n) (hp : OpenCell F y m) : w = v := by
  obtain ⟨a,ha,b,hb,hc,hc'⟩ := ho
  obtain ⟨r,hr,s,hs,ht,ht'⟩ := hp
  obtain ⟨u,hu,he⟩ := open_conjugate red (hc.symm.trans ht) hc' ht'
  obtain ⟨x,hx,hh⟩ := exists_highest red d
  have hl := cell_lowest red hx hh (F.plus.mul_mem hu ha) hn
    (F.plus.mul_mem hb (F.plus.inv_mem hu))
  have h : (u*a)*n*(b*u⁻¹) = r*m*s := by simpa only [mul_assoc] using he
  rw [h] at hl
  exact sum_injective red d hn hm (hl.unique (cell_lowest red hx hh hr hm hs))

theorem open_label (red : G.Reductive) (d : F.Data) {y n : G.Point K}
    (hy : y ^ 2 = 1) {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F y n) :
    WeylInvolution d w ∧ Omega d w = ∅ ∧
      (∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) := by
  obtain ⟨m,hc,hi,hm,v,hv,_,x,hx,hh,hl⟩ := exists_open_normalizer red d y hy
  have h : OpenCell F y m := by
    refine ⟨1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨hc,hm⟩
  rw [open_cell_unique red d hn hv ho h]
  exact ⟨weyl_of_normalizer red d hv hi,minimal_omega_empty red hx hh hv hi hl,
    minimal_signs red hx hh hv hi hl⟩

theorem open_omega_empty (red : G.Reductive) (d : F.Data) {n : G.Point K}
    (hi : n ^ 2 = 1) {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (ho : OpenAt F n) : Omega d w = ∅ :=
  (open_label red d hi hn (open_cell_self ho)).2.1


end PhaseTwo.Rep
