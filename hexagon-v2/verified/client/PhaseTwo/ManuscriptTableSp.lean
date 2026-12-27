import PhaseTwo.ManuscriptTableSpCompare
import PhaseTwo.ManuscriptTableSpSeparate
import PhaseTwo.ManuscriptTableSpType
import PhaseTwo.ManuscriptMinusculeWeightLattice

/-! # §9, the Sp₄ table on simply connected groups of type C₂ -/
namespace PhaseTwo.ManuscriptTable
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.ManuscriptOrbit
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

universe v

namespace Sp

open CharTwo.DegreeTable

/-- The three rows after Corollary 9.3 and the qualification
“all nonidentity cases up to Weyl conjugacy”. The column order after J
is p, r, a, |Ω|, orbit dimension, differential rank, generators. -/
structure Table (red : G.Reductive) (B : Based d) : Prop where
  long : Entry.{v} red d B.long {B.β} 3 1 0 0 4 3 {B.ω₁}
  short : Entry.{v} red d B.short {B.α} 3 1 1 0 4 4 {B.ω₂}
  longest : Entry.{v} red d d.w₀ ∅ 4 2 0 0 6 4 {B.ω₁,B.ω₂}
  lengths : 0 < d.metric B.ω₂ B.ω₂ ∧ d.metric B.θ B.θ = 2 * d.metric B.ω₂ B.ω₂
  nonidentity : B.long ≠ LinearEquiv.refl ℤ F.P ∧ B.short ≠ LinearEquiv.refl ℤ F.P ∧
    d.w₀ ≠ LinearEquiv.refl ℤ F.P
  separate : ¬ WeylConjugate d B.long B.short ∧ ¬ WeylConjugate d B.long d.w₀ ∧
    ¬ WeylConjugate d B.short d.w₀
  exhaustive : ∀ {w : F.P ≃ₗ[ℤ] F.P}, WeylInvolution d w → w ≠ LinearEquiv.refl ℤ F.P →
    WeylConjugate d w B.long ∨ WeylConjugate d w B.short ∨ w = d.w₀

theorem table (red : G.Reductive) (B : Based d) : Table.{v} red B := by
  let h := (d.index_geometry red).1
  exact ⟨B.long_row red,B.short_row red,B.longest_row red,B.lengths h,
    B.nonidentity h (B.longest red),B.separate h (B.longest red),B.exhaustive h (B.longest red)⟩

/-- The printed face generators in the original basis of fundamental
weights. The simple roots here have indices 0 and 1 in the C₂ Cartan
matrix, corresponding to the short and long nodes respectively. -/
theorem type_table (red : G.Reductive) (ht : HasType d (typeC 2))
    (sc : DegreeTable.SimplyConnected ht) :
    let B := ofType ht sc red
    Table.{v} red B ∧
    Entry.{v} red d B.long {ht.simple 1} 3 1 0 0 4 3 {sc.omega 0} ∧
    Entry.{v} red d B.short {ht.simple 0} 3 1 1 0 4 4 {sc.omega 1} ∧
    Entry.{v} red d d.w₀ ∅ 4 2 0 0 6 4 {sc.omega 0,sc.omega 1} := by
  intro B
  have t := table.{v} red B
  obtain ⟨hα,hβ⟩ := ofType_simple ht sc red
  obtain ⟨h₁,h₂⟩ := ofType_weights ht sc red
  rw [← hα,← hβ,← h₁,← h₂]
  exact ⟨t,t.long,t.short,t.longest⟩

/-- The group-theoretic hypotheses also give the weight basis. -/
theorem sp_table (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G)
    (ht : HasType d (typeC 2)) :
    ∃ sc : DegreeTable.SimplyConnected ht, Table.{v} hs.reductive (ofType ht sc hs.reductive) := by
  obtain ⟨sc⟩ := ManuscriptMinuscule.weights ht hs hc
  exact ⟨sc,table _ _⟩

end Sp

end
end PhaseTwo.ManuscriptTable
