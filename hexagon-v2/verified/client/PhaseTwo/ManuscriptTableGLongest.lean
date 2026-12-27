import PhaseTwo.ManuscriptTableGExhaust

/-!
# Coxeter lengths in the short G₂ reflection class

The two generators are the two actual simple reflections indexed
by `ht.simpleEquiv`. A reduced word is certified by a lower bound
on *all* words, proved by induction using the twelve transition states.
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

def word (l : List (Fin 2)) : F.P ≃ₗ[ℤ] F.P :=
  (l.map (fun i => rootReflectionEquiv d (ht.simple_mem_roots i))).prod

def Length (w : F.P ≃ₗ[ℤ] F.P) (m : ℕ) : Prop :=
  (∃ l, word ht l = w ∧ l.length = m) ∧ ∀ l, word ht l = w → m ≤ l.length

private def generator : Fin 2 → Fin 12 := ![6,2]

private def step : Fin 2 → Fin 12 → Fin 12 :=
  ![![6,7,4,5,2,3,0,1,10,11,8,9],![2,3,0,1,5,4,9,8,7,6,11,10]]

private def spelling : Fin 12 → List (Fin 2) :=
  ![[],[1,0,1,0,1],[1],[0,1,0,1],[0,1],[1,0,1],[0],[0,1,0,1,0,1],[0,1,0,1,0],[1,0],[1,0,1,0],[0,1,0]]

private def run : List (Fin 2) → Fin 12
  | [] => 0
  | i::l => step i (run l)

private theorem next (i : Fin 2) (j : Fin 12) :
    mm (matrix (generator i)) (matrix j) = matrix (step i j) := by
  revert i j
  decide

private theorem bound (l : List (Fin 2)) : (spelling (run l)).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have h : ∀ (a : Fin 2) (b : Fin 12), (spelling (step a b)).length ≤
        (spelling b).length + 1 := by decide
    exact (h i (run l)).trans (Nat.add_le_add_right ih 1)

private theorem inj : ∀ i j, matrix i = matrix j → i = j := by decide

section

omit [IsAlgClosed K] [Algebra.FiniteType K A] [CharP K 2]

private theorem letter (i : Fin 2) : Has ht (rootReflectionEquiv d (ht.simple_mem_roots i))
    (matrix (generator i)) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · let r := d.rootReflection (ht.simple 0)
    exact ⟨(congrArg r (short ht)).trans (refl₀ ht 1 0),
      (congrArg r (long ht)).trans (refl₀ ht 0 1)⟩
  let r := d.rootReflection (ht.simple 1)
  exact ⟨(congrArg r (short ht)).trans (refl₁ ht 1 0),
    (congrArg r (long ht)).trans (refl₁ ht 0 1)⟩

private theorem action_word (l : List (Fin 2)) : Has ht (word ht l) (matrix (run l)) := by
  induction l with
  | nil => exact ident ht
  | cons i l ih =>
    rw [run,← next]
    exact trans ht ih (letter ht i)

private theorem action_spelling (i : Fin 12) :
    Has ht (word ht (spelling i)) (matrix i) := by
  have h : ∀ j, run (spelling j) = j := by decide
  simpa only [h] using action_word ht (spelling i)

private theorem length_word (sc : SimplyConnected ht) {i : Fin 12} (hw : Has ht w (matrix i)) :
    Length ht w (spelling i).length := by
  refine ⟨⟨_,ext ht sc (action_spelling ht i) hw,rfl⟩,?_⟩
  intro l hl
  subst w
  rw [inj _ _ (matrix_unique ht hw (action_word ht l))]
  exact bound l

end

private def conjugateIndex : Fin 12 → Fin 12 := ![8,5,8,5,6,6,5,8,8,5,6,6]

private theorem conjugateStep (j : Fin 12) :
    mm (matrix j) (matrix (conjugateIndex j)) = mm (matrix 8) (matrix j) := by
  revert j
  decide

theorem unique_longest (red : G.Reductive) (sc : SimplyConnected ht)
    {s : F.P ≃ₗ[ℤ] F.P} (hs : ∀ i, s i = d.rootReflection (rt ht 2 1) i) :
    Length ht s 5 ∧ ∀ w, WeylConjugate d w s → w = s ∨ Length ht w 1 ∨ Length ht w 3 := by
  have hS := hasShort ht red hs
  refine ⟨length_word ht sc hS,?_⟩
  rintro w ⟨v,hv,h⟩
  obtain ⟨j,hj⟩ := catalogue ht red sc (w := v)
    (reflections_signed_mem (reductive_root_hypotheses d red).1.signed hv)
  have hp := action_spelling ht (conjugateIndex j)
  have eq := trans ht hp hj
  rw [conjugateStep] at eq
  have he := ext ht sc eq (trans ht hj hS)
  have hh : word ht (spelling (conjugateIndex j)) = w := by
    apply LinearEquiv.ext
    intro x
    exact v.injective ((DFunLike.congr_fun he x).trans (h x).symm)
  rw [hh] at hp
  have hc : ∀ j, conjugateIndex j = 8 ∨ conjugateIndex j = 6 ∨ conjugateIndex j = 5 := by decide
  rcases hc j with hj|hj|hj <;> rw [hj] at hp
  · exact .inl (ext ht sc hp hS)
  · exact .inr (.inl (length_word ht sc hp))
  exact .inr (.inr (length_word ht sc hp))

end Weyl
end PhaseTwo.ManuscriptTable.GTwo
