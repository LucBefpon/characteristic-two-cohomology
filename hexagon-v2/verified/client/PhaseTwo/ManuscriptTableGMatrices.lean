import PhaseTwo.ManuscriptTableGRoots

/-!
# Exhausting the possibilities for the G₂ Weyl action

A lattice map preserving signed roots sends the two simple roots to
signed roots whose sum and whose linear combination with coefficients
3 and 2 are again signed roots. These four tests suffice to restrict
the matrix to twelve possibilities. The arithmetic is checked on the
finite root table.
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

abbrev Vec := ℤ × ℤ
abbrev Mat := Vec × Vec

def root : Fin 12 → Vec := ![
  (1,0),(0,1),(1,1),(2,1),(3,1),(3,2),
  (-1,0),(0,-1),(-1,-1),(-2,-1),(-3,-1),(-3,-2)]

def matrix : Fin 12 → Mat := ![
  ((1,0),(0,1)),((1,0),(-3,-1)),((1,1),(0,-1)),
  ((1,1),(-3,-2)),((2,1),(-3,-1)),((2,1),(-3,-2)),
  ((-1,0),(3,1)),((-1,0),(0,-1)),((-1,-1),(0,1)),
  ((-1,-1),(3,2)),((-2,-1),(3,1)),((-2,-1),(3,2))]

def mv (M : Mat) (x : Vec) : Vec :=
  (x.1*M.1.1+x.2*M.2.1,x.1*M.1.2+x.2*M.2.2)

def mm (M N : Mat) : Mat := (mv M N.1,mv M N.2)

def isRoot (v : Vec) : Prop := Positive v.1 v.2 ∨ Positive (-v.1) (-v.2)

instance decRoot (v : Vec) : Decidable (isRoot v) := by
  unfold isRoot Positive
  infer_instance

private theorem root_index (v : Vec) (h : isRoot v) : ∃ i, v = root i := by
  rcases v with ⟨x,y⟩
  change Positive x y ∨ Positive (-x) (-y) at h
  rcases h with h|h
  · rcases h with h|h|h|h|h|h
    · exact ⟨1,Prod.ext h.1 h.2⟩
    · exact ⟨0,Prod.ext h.1 h.2⟩
    · exact ⟨2,Prod.ext h.1 h.2⟩
    · exact ⟨3,Prod.ext h.1 h.2⟩
    · exact ⟨4,Prod.ext h.1 h.2⟩
    · exact ⟨5,Prod.ext h.1 h.2⟩
  rcases h with h|h|h|h|h|h
  · exact ⟨7,Prod.ext (neg_eq_iff_eq_neg.mp h.1) (neg_eq_iff_eq_neg.mp h.2)⟩
  · exact ⟨6,Prod.ext (neg_eq_iff_eq_neg.mp h.1) (neg_eq_iff_eq_neg.mp h.2)⟩
  · exact ⟨8,Prod.ext (neg_eq_iff_eq_neg.mp h.1) (neg_eq_iff_eq_neg.mp h.2)⟩
  · exact ⟨9,Prod.ext (neg_eq_iff_eq_neg.mp h.1) (neg_eq_iff_eq_neg.mp h.2)⟩
  · exact ⟨10,Prod.ext (neg_eq_iff_eq_neg.mp h.1) (neg_eq_iff_eq_neg.mp h.2)⟩
  · exact ⟨11,Prod.ext (neg_eq_iff_eq_neg.mp h.1) (neg_eq_iff_eq_neg.mp h.2)⟩

set_option maxHeartbeats 600000 in
private theorem admissible (a b : Fin 12) :
    isRoot (mv (root a,root b) (1,1)) →
    isRoot (mv (root a,root b) (3,2)) →
    ∃ i, (root a,root b) = matrix i := by
  revert b
  fin_cases a <;> decide

def value (v : Vec) : F.P := rt ht v.1 v.2

def Has (w : F.P ≃ₗ[ℤ] F.P) (M : Mat) : Prop :=
  w (ht.simple 0) = value ht M.1 ∧ w (ht.simple 1) = value ht M.2

section

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

variable {M N : Mat} {u : F.P ≃ₗ[ℤ] F.P}

theorem value_injective : Function.Injective (value ht) :=
  fun _ _ h => Prod.ext ((rt_eq ht).mp h).1 ((rt_eq ht).mp h).2

theorem apply (h : Has ht w M) (v : Vec) :
    w (value ht v) = value ht (mv M v) := by
  rw [value,rt,map_add,map_smul,map_smul,h.1,h.2,value,value,times,times,plus]
  rfl

theorem trans (hw : Has ht w M) (hu : Has ht u N) : Has ht (w.trans u) (mm N M) := by
  constructor
  · rw [LinearEquiv.trans_apply,hw.1,apply ht hu]
    rfl
  rw [LinearEquiv.trans_apply,hw.2,apply ht hu]
  rfl

theorem matrix_unique (hw : Has ht w M) (hn : Has ht w N) : M = N :=
  Prod.ext (value_injective ht (hw.1.symm.trans hn.1)) (value_injective ht (hw.2.symm.trans hn.2))

theorem ext (sc : SimplyConnected ht) (hw : Has ht w M) (hu : Has ht u M) : w = u := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨i,j,rfl⟩ := coordinates ht sc x
  exact (apply ht hw (i,j)).trans (apply ht hu (i,j)).symm

theorem ident : Has ht (LinearEquiv.refl ℤ F.P) (matrix 0) := ⟨short ht,long ht⟩

theorem square (hw : Has ht w M) (hi : Function.Involutive w) : mm M M = matrix 0 := by
  have h := trans ht hw hw
  rw [show w.trans w = LinearEquiv.refl ℤ F.P from LinearEquiv.ext hi] at h
  exact matrix_unique ht h (ident ht)

end

theorem catalogue (red : G.Reductive) (sc : SimplyConnected ht)
    (hw : ∀ {a : F.P}, a ∈ d.signedRoots → w a ∈ d.signedRoots) :
    ∃ i, Has ht w (matrix i) := by
  have him (v : Vec) (h : isRoot v) : w (value ht v) ∈ d.signedRoots :=
    hw ((signed ht red _ _).mpr h)
  have hex (i : Fin 2) : ∃ j, w (ht.simple i) = value ht (root j) := by
    obtain ⟨a,b,he⟩ := coordinates ht sc (w (ht.simple i))
    have h := hw ((d.mem_signedRoots _).mpr (Or.inl (ht.simple_mem_roots i)))
    rw [he] at h
    obtain ⟨j,hj⟩ := root_index (a,b) ((signed ht red _ _).mp h)
    exact ⟨j,he.trans (congrArg (value ht) hj)⟩
  obtain ⟨a,ha⟩ := hex 0
  obtain ⟨b,hb⟩ := hex 1
  have h : Has ht w (root a,root b) := ⟨ha,hb⟩
  have h' (v : Vec) (hv : isRoot v) : isRoot (mv (root a,root b) v) := by
    have e := him v hv
    rw [apply ht h] at e
    exact (signed ht red _ _).mp e
  obtain ⟨i,hi⟩ := admissible a b (h' _ (by decide)) (h' _ (by decide))
  exact ⟨i,hi ▸ h⟩

end Weyl
end PhaseTwo.ManuscriptTable.GTwo
