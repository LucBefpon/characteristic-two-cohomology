import PhaseTwo.ManuscriptTableGOperators
import PhaseTwo.ManuscriptTableGSemisimple

/-!
# The two nontrivial G₂ orbits on each side

The three Weyl rows give two geometric classes. Their dimensions
separate them. The pairing transfers the classification to the nullcone.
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

variable {l s : F.P ≃ₗ[ℤ] F.P} {p q r : G.Point K}

theorem distinct (red : G.Reductive) (sc : SimplyConnected ht)
    (hl : ∀ i, l i = d.rootReflection (rt ht 3 2) i)
    (hs : ∀ i, s i = d.rootReflection (rt ht 2 1) i)
    (hp : F.Implements p l.toLinearMap) (hp' : p^2 = 1)
    (hq : F.Implements q s.toLinearMap) (hq' : q^2 = 1)
    (hr : F.Implements r d.w₀.toLinearMap) (hr' : r^2 = 1) :
    (¬ IsConj p q) ∧ (¬ IsConj p r) ∧ IsConj q r := by
  have hc := (same_dense ht red sc hs hq hq' hr hr').1
  have hn : ¬ IsConj p r := by
    obtain ⟨u,hu,_,e⟩ := long_row.{0} ht red sc
    have he : u = l := LinearEquiv.ext fun i => (hu i).trans (hl i).symm
    subst u
    let x := psiPoint red ⟨p,hp'⟩
    have hx : IsConj (expPoint red x).val p := by unfold x; rw [expPoint_psiPoint]
    have h₁ := (e.geometry hp hp' hx).2.2.1
    intro h
    have h₂ := ((longest_row.{0} ht red sc).2.geometry hr hr' (hx.trans h)).2.2.1
    exact (by norm_num : (6 : WithBot ℕ∞) ≠ 8) (by
      simpa only [Nat.cast_ofNat] using h₁.symm.trans h₂)
  exact ⟨fun h => hn (h.trans hc),hn,hc⟩

theorem tr_iff (red : G.Reductive) (x : Null G) (n : G.Point K) (hi : n^2 = 1) :
    IsConj (expPoint red x).val n ↔ ∃ g : G.Point K, tr x g = psiPoint red ⟨n,hi⟩ := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := isConj_iff.mp h
    refine ⟨g,(expEquiv red).injective (Subtype.ext ?_)⟩
    change (expPoint red (tr x g)).val = (expPoint red (psiPoint red ⟨n,hi⟩)).val
    rw [expPoint_psiPoint]
    exact (expPoint_equivariant red g x).trans hg
  rintro ⟨g,hg⟩
  refine isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm.trans ?_⟩
  change (expPoint red (tr x g)).val = n
  rw [hg,expPoint_psiPoint]

theorem lie_cases (red : G.Reductive) (sc : SimplyConnected ht)
    (hl : ∀ i, l i = d.rootReflection (rt ht 3 2) i)
    (hs : ∀ i, s i = d.rootReflection (rt ht 2 1) i)
    (hp : F.Implements p l.toLinearMap) (hp' : p^2 = 1)
    (hq : F.Implements q s.toLinearMap) (hq' : q^2 = 1)
    (hr : F.Implements r d.w₀.toLinearMap) (hr' : r^2 = 1)
    (x : Null G) (hx : x.val ≠ 0) :
    (∃ g : G.Point K, tr x g = psiPoint red ⟨p,hp'⟩) ∨
    (∃ g : G.Point K, tr x g = psiPoint red ⟨q,hq'⟩) ∧
    (∃ g : G.Point K, tr x g = psiPoint red ⟨r,hr'⟩) := by
  have he : (expPoint red x).val ≠ 1 := by
    intro hn
    have h : x = ⟨0,G.local_rsq_zero⟩ :=
      (expEquiv red).injective (Subtype.ext (hn.trans (expPoint_zero red).symm))
    exact hx (congrArg Subtype.val h)
  rw [← tr_iff,← tr_iff,← tr_iff]
  exact group_cases ht red sc hl hs hp hp' hq hq' hr hr' _ (expPoint red x).property he

end PhaseTwo.ManuscriptTable.GTwo
