import PhaseTwo.ManuscriptTableGRows
import PhaseTwo.ManuscriptOrbitModelsDense
import PhaseTwo.OrbitFieldStabilizerCommon

/-!
# The missing G₂ label and the shared dense orbit

The short reflection fails the obstruction test. Its actual face is
the full monoid. Both orbit ideals therefore vanish. Equality of the
ideals implies conjugacy, including for the Lie representatives paired
with the two lifts.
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

universe v

variable {red : G.Reductive} {x y : Null G} {J L : Finset F.P}
    {P R B C M D : ℕ} {S : Set F.P}

theorem Entry.paired (e : Entry.{v} red d w J L P R B C M D S)
    (hn : F.Implements n w.toLinearMap) (hc : IsConj (expPoint red x).val n) :
    FaceConclusion.{v} red d L (lieAct red x) (lieU red x) ∧
      FaceConclusion.{v} red d L (groupAction red x) (groupU red x) := by
  obtain ⟨h,hj,rfl,hf⟩ := e.label
  rw [← e.surviving]
  exact deleted_face h hj hf hn hc

theorem Entry.dense (e : Entry.{v} red d w J ∅ P R B C M D S)
    (hn : F.Implements n w.toLinearMap) (hc : IsConj (expPoint red x).val n) :
    groupIdeal red x = ⊥ ∧ coneIdeal x = ⊥ := by
  obtain ⟨a,ha,hb⟩ := Models.dense red
  obtain ⟨I,⟨_,hy,_⟩,_⟩ := paired_face.{v} red d a
  have hx := (e.paired hn hc).1
  have he : FaceData.face d I ≤ FaceData.face d ∅ := by
    rw [(reductive_face_empty d red).1]
    exact face_le_Λ d I
  constructor
  · apply bot_unique
    intro f hf
    have hm := ((group_face_order red hx hy).mpr he) hf
    exact Ideal.mem_bot.mpr (ha.1 (((groupRes_zero red a f).mpr hm).trans (map_zero _).symm))
  apply bot_unique
  intro f hf
  have hm := ((face_order red hx hy).mpr he) hf
  exact Ideal.mem_bot.mpr (hb.1 (((quotient_zero a.property f).mpr hm).trans (map_zero _).symm))

/-- Failure of the printed condition for the short reflection rules out
both versions of the proposed singleton label. -/
theorem missing (red : G.Reductive) (sc : SimplyConnected ht) :
    (¬ ∃ x : Null G, FaceConclusion.{v} red d {ht.simple 1} (lieAct red x) (lieU red x)) ∧
    (¬ ∃ x : Null G, FaceConclusion.{v} red d {ht.simple 1}
      (groupAction red x) (groupU red x)) := by
  obtain ⟨w,_,hΩ,e⟩ := short_row.{v} ht red sc
  obtain ⟨h,hj,rfl,_⟩ := e.label
  have hne : Omega d (wOppFace h hj) ≠ ∅ := by rw [hΩ]; exact Finset.insert_ne_empty _ _
  have h := cor_pairs.{v} red h hj
  exact ⟨fun hx => hne (h.1.mp hx).2,fun hx => hne (h.2.1.mp hx).2⟩

theorem short_not_open (red : G.Reductive) (sc : SimplyConnected ht)
    (hw : ∀ i, w i = d.rootReflection (rt ht 2 1) i)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) : ¬ OpenAt F n := by
  intro ho
  have he := open_omega_empty red d hi hn ho
  rw [short_omega ht red sc hw] at he
  exact Finset.insert_ne_empty _ _ he

/-- The result is uniform over both choices of lifts and all Lie
points whose exponential is conjugate to the specified lift. -/
theorem same_dense (red : G.Reductive) (sc : SimplyConnected ht)
    (hw : ∀ i, w i = d.rootReflection (rt ht 2 1) i)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) {m : G.Point K}
    (hm : F.Implements m d.w₀.toLinearMap) (hj : m^2 = 1) :
    IsConj n m ∧ ∀ x y : Null G, IsConj (expPoint red x).val n → IsConj (expPoint red y).val m →
      groupIdeal red x = ⊥ ∧ coneIdeal x = ⊥ ∧ groupIdeal red y = ⊥ ∧ coneIdeal y = ⊥ ∧
      ∃ g : G.Point K, tr x g = y := by
  obtain ⟨u,hu,_,e⟩ := short_row.{0} ht red sc
  have he : u = w := LinearEquiv.ext fun i => (hu i).trans (hw i).symm
  subst u
  have e' := (longest_row.{0} ht red sc).2
  have hnt := e.dense hn (x := psiPoint red ⟨n,hi⟩) (by rw [expPoint_psiPoint])
  have hmt := e'.dense hm (x := psiPoint red ⟨m,hj⟩) (by rw [expPoint_psiPoint])
  have hc := OrbitFieldStabilizer.group_conjugate red (expPoint red (psiPoint red ⟨n,hi⟩))
    (expPoint red (psiPoint red ⟨m,hj⟩)) (hnt.1.trans hmt.1.symm)
  rw [expPoint_psiPoint,expPoint_psiPoint] at hc
  refine ⟨hc,?_⟩
  intro x y hx hy
  have h := e.dense hn hx
  have h' := e'.dense hm hy
  obtain ⟨g,hg⟩ := isConj_iff.mp ((hx.trans hc).trans hy.symm)
  refine ⟨h.1,h.2,h'.1,h'.2,g,(expEquiv red).injective ?_⟩
  exact Subtype.ext ((expPoint_equivariant red g x).trans hg)

end PhaseTwo.ManuscriptTable.GTwo
