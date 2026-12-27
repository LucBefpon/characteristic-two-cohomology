import PhaseTwo.ManuscriptTableGSpectrum
import PhaseTwo.ManuscriptTableGLongest
import PhaseTwo.ManuscriptLateClassicalG2Source

/-!
# The G₂ table following Corollary 9.3

The final statement requires semisimplicity and the Cartan presentation
of type G₂. Fundamental weights are produced in the given lattice.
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

open _root_.PhaseTwo.ManuscriptTable.Sp (WeylConjugate)

universe v
variable {l s : F.P ≃ₗ[ℤ] F.P}

theorem different (red : G.Reductive) (sc : SimplyConnected ht)
    (hl : ∀ i, l i = d.rootReflection (rt ht 3 2) i)
    (hs : ∀ i, s i = d.rootReflection (rt ht 2 1) i) :
    l ≠ LinearEquiv.refl ℤ F.P ∧ s ≠ LinearEquiv.refl ℤ F.P ∧
    d.w₀ ≠ LinearEquiv.refl ℤ F.P ∧
    (¬ WeylConjugate d l s) ∧ (¬ WeylConjugate d l d.w₀) ∧ ¬ WeylConjugate d s d.w₀ := by
  have hL := Weyl.hasLong ht red hl
  have hS := Weyl.hasShort ht red hs
  have hW := Weyl.hasLongest ht red sc
  have hI := Weyl.ident ht
  have no {u v : F.P ≃ₗ[ℤ] F.P} {M N : Weyl.Mat} (hu : Weyl.Has ht u M)
      (hv : Weyl.Has ht v N)
      (h : ∀ i, Weyl.mm (Weyl.matrix i) M ≠ Weyl.mm N (Weyl.matrix i)) :
      ¬ WeylConjugate d u v := by
    rintro ⟨z,hz,he⟩
    obtain ⟨i,hi⟩ := Weyl.catalogue ht red sc (w := z)
      (reflections_signed_mem (reductive_root_hypotheses d red).1.signed hz)
    have h₁ := Weyl.trans ht hu hi
    rw [show u.trans z = z.trans v from LinearEquiv.ext he] at h₁
    exact h i (Weyl.matrix_unique ht h₁ (Weyl.trans ht hi hv))
  refine ⟨?_,?_,?_,no hL hS (by decide),no hL hW (by decide),no hS hW (by decide)⟩
  · rintro rfl
    exact (by decide : Weyl.matrix 1 ≠ Weyl.matrix 0) (Weyl.matrix_unique ht hL hI)
  · rintro rfl
    exact (by decide : Weyl.matrix 8 ≠ Weyl.matrix 0) (Weyl.matrix_unique ht hS hI)
  intro h
  rw [h] at hW
  exact (by decide : Weyl.matrix 7 ≠ Weyl.matrix 0) (Weyl.matrix_unique ht hW hI)

theorem group_cases (red : G.Reductive) (sc : SimplyConnected ht)
    (hl : ∀ i, l i = d.rootReflection (rt ht 3 2) i)
    (hs : ∀ i, s i = d.rootReflection (rt ht 2 1) i)
    {p q r : G.Point K}
    (hp : F.Implements p l.toLinearMap) (hp' : p^2 = 1)
    (hq : F.Implements q s.toLinearMap) (hq' : q^2 = 1)
    (hr : F.Implements r d.w₀.toLinearMap) (hr' : r^2 = 1)
    (y : G.Point K) (hi : y^2 = 1) (hy : y ≠ 1) :
    IsConj y p ∨ (IsConj y q ∧ IsConj y r) := by
  obtain ⟨n,hc,hn,_,w,hw,_⟩ := exists_open_normalizer red d y hi
  have hn' := (invol_iff _).mpr hn
  have he : w ≠ LinearEquiv.refl ℤ F.P := by
    intro he
    rw [Sp.trivial_lift red d hw hn' he,isConj_one_left] at hc
    exact hy hc
  have h := (same_dense ht red sc hs hq hq' hr hr').1
  rcases Weyl.exhaustive ht red sc hl hs (weyl_of_normalizer red d hw hn) he with h₁|h₂|h₃
  · exact .inl (hc.trans (h₁.lifts red hw hp hn' hp'))
  · have e := hc.trans (h₂.lifts red hw hq hn' hq')
    exact .inr ⟨e,e.trans h⟩
  subst w
  have e := hc.trans (conjugate_lifts red d hw hr hn ((invol_iff _).mp hr'))
  exact .inr ⟨e.trans h.symm,e⟩

theorem typeG2_table (hs : DerivedCover.Semisimple G) :
    let red := hs.reductive
    let sc := ManuscriptLate.Classical.g2_weights hs ht
    ∃ l s : F.P ≃ₗ[ℤ] F.P,
      (∀ i, l i = d.rootReflection (rt ht 3 2) i) ∧
      (∀ i, s i = d.rootReflection (rt ht 2 1) i) ∧
      Entry.{v} red d l {ht.simple 0} {ht.simple 0} 5 1 1 0 6 6 {sc.omega 1} ∧
      Entry.{v} red d s {ht.simple 1} ∅ 5 1 1 2 8 6 {sc.omega 0,sc.omega 1} ∧
      Entry.{v} red d d.w₀ ∅ ∅ 6 2 0 0 8 6 {sc.omega 0,sc.omega 1} ∧
      (∀ w : F.P ≃ₗ[ℤ] F.P, WeylInvolution d w → w ≠ LinearEquiv.refl ℤ F.P →
        WeylConjugate d w l ∨ WeylConjugate d w s ∨ w = d.w₀) ∧
      Weyl.Length ht s 5 ∧ ∀ w, WeylConjugate d w s →
        w = s ∨ Weyl.Length ht w 1 ∨ Weyl.Length ht w 3 := by
  intro red sc
  obtain ⟨l,hl,_,e⟩ := long_row.{v} ht red sc
  obtain ⟨s,hS,_,f⟩ := short_row.{v} ht red sc
  exact ⟨l,s,hl,hS,e,f,(longest_row.{v} ht red sc).2,
    fun _ => Weyl.exhaustive ht red sc hl hS,Weyl.unique_longest ht red sc hS⟩

end PhaseTwo.ManuscriptTable.GTwo
