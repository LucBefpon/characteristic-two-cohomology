import PhaseTwo.ManuscriptTableGMatrices
import PhaseTwo.ManuscriptTableGReflections
import PhaseTwo.ManuscriptTableSpLifts

/-!
# G₂ Weyl conjugacy in the table

The two simple reflections and one product of three simple reflections
supply all required conjugators. Each acts on the given character
lattice and belongs to the reflection monoid. Its normalizer lift is
therefore available for the group statement.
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

namespace Weyl

open _root_.PhaseTwo.ManuscriptTable.Sp (WeylConjugate)

variable {u l s : F.P ≃ₗ[ℤ] F.P} {M N P : Mat}

def Realized (M : Mat) : Prop :=
  ∃ v : F.P ≃ₗ[ℤ] F.P, v.toLinearMap ∈ d.reflections ∧ Has ht v M

section

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem product (h : Realized ht M) (k : Realized ht N) : Realized ht (mm M N) := by
  obtain ⟨v,hv,hm⟩ := h
  obtain ⟨u,hu,hn⟩ := k
  exact ⟨u.trans v,d.reflections.mul_mem hv hu,trans ht hn hm⟩

theorem reflShort : Realized ht (matrix 6) := by
  let p := ht.simple_mem_roots 0
  let r := d.rootReflection (ht.simple 0)
  exact ⟨rootReflectionEquiv d p,d.reflection_mem _ p,
    (congrArg r (short ht)).trans (refl₀ ht 1 0),
    (congrArg r (long ht)).trans (refl₀ ht 0 1)⟩

theorem reflLong : Realized ht (matrix 2) := by
  let p := ht.simple_mem_roots 1
  let r := d.rootReflection (ht.simple 1)
  exact ⟨rootReflectionEquiv d p,d.reflection_mem _ p,
    (congrArg r (short ht)).trans (refl₁ ht 1 0),
    (congrArg r (long ht)).trans (refl₁ ht 0 1)⟩

theorem triple : Realized ht (matrix 5) := by
  rw [show matrix 5 = mm (matrix 2) (mm (matrix 6) (matrix 2)) by decide]
  exact product ht (reflLong ht) (product ht (reflShort ht) (reflLong ht))

theorem matched (sc : SimplyConnected ht) (hw : Has ht w M) (hu : Has ht u N)
    (hp : Realized ht P) (h : mm P M = mm N P) : WeylConjugate d w u := by
  obtain ⟨v,hv,hp⟩ := hp
  have e := trans ht hw hp
  rw [h] at e
  exact ⟨v,hv,fun x => DFunLike.congr_fun (ext ht sc e (trans ht hp hu)) x⟩

private theorem possibilities (i : Fin 12) :
    mm (matrix i) (matrix i) = matrix 0 →
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 11 := by
  revert i
  decide

end

theorem hasLong (red : G.Reductive) (hl : ∀ i, l i = d.rootReflection (rt ht 3 2) i) :
    Has ht l (matrix 1) := by
  constructor
  · rw [short,hl,long_action ht red]
    rfl
  rw [long,hl,long_action ht red]
  rfl

theorem hasShort (red : G.Reductive) (hs : ∀ i, s i = d.rootReflection (rt ht 2 1) i) :
    Has ht s (matrix 8) := by
  constructor
  · rw [short,hs,short_action ht red]
    rfl
  rw [long,hs,short_action ht red]
  rfl

theorem hasLongest (red : G.Reductive) (sc : SimplyConnected ht) :
    Has ht d.w₀ (matrix 7) := by
  constructor
  · rw [negative ht red sc,short,neg]
    rfl
  rw [negative ht red sc,long,neg]
  rfl

theorem exhaustive (red : G.Reductive) (sc : SimplyConnected ht)
    (hl : ∀ i, l i = d.rootReflection (rt ht 3 2) i)
    (hs : ∀ i, s i = d.rootReflection (rt ht 2 1) i)
    (hw : WeylInvolution d w) (hne : w ≠ LinearEquiv.refl ℤ F.P) :
    WeylConjugate d w l ∨ WeylConjugate d w s ∨ w = d.w₀ := by
  obtain ⟨i,h⟩ := catalogue ht red sc hw.signed_mem
  have hL := hasLong ht red hl
  have hS := hasShort ht red hs
  rcases possibilities i (square ht h hw.involutive) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hne (ext ht sc h (ident ht))).elim
  · rw [ext ht sc h hL]
    exact .inl (WeylConjugate.refl d _)
  · exact .inl (matched ht sc h hL (triple ht) (by decide))
  · exact .inr (.inl (matched ht sc h hS (reflShort ht) (by decide)))
  · exact .inr (.inl (matched ht sc h hS (triple ht) (by decide)))
  · exact .inr (.inr (ext ht sc h (hasLongest ht red sc)))
  · rw [ext ht sc h hS]
    exact .inr (.inl (WeylConjugate.refl d _))
  exact .inl (matched ht sc h hL (reflLong ht) (by decide))

end Weyl
end PhaseTwo.ManuscriptTable.GTwo
