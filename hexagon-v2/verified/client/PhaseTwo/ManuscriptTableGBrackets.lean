import PhaseTwo.ManuscriptTableGOmega

/-!
# The two G₂ brackets preceding the table

The integral magnitudes use the existing Chevalley root-string
normalization. The vanishing and nonvanishing assertions are also
proved directly in the Lie algebra of the given group.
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

/-- The two printed pairs have absolute Chevalley constants 1 and 2. -/
theorem coefficients :
    g2StringP ![3,2] ![-3,-1] + 1 = 1 ∧
    g2StringP ![2,1] ![-1,-1] + 1 = 2 := by decide

theorem strings (red : G.Reductive) (m : ℕ) :
    (rt ht (-3) (-1) - (m:ℤ) • rt ht 3 2 ∈ d.signedRoots ↔ m = 0) ∧
    (rt ht (-1) (-1) - (m:ℤ) • rt ht 2 1 ∈ d.signedRoots ↔ m ≤ 1) := by
  simp only [times,minus,signed ht red,Positive]
  constructor <;> omega

theorem short_pair (red : G.Reductive) (hw : ∀ i, w i = d.rootReflection (rt ht 2 1) i) :
    w (rt ht 3 2) = rt ht (-3) (-1) ∧
    w (rt ht (-3) (-1)) = rt ht 3 2 ∧
    rt ht 3 2 + rt ht (-3) (-1) = ht.simple 1 := by
  simp only [hw,short_action ht red,plus,long,rt_eq]
  decide

theorem long_pair (red : G.Reductive) (hw : ∀ i, w i = d.rootReflection (rt ht 3 2) i) :
    w (rt ht 2 1) = rt ht (-1) (-1) ∧
    w (rt ht (-1) (-1)) = rt ht 2 1 ∧
    rt ht 2 1 + rt ht (-1) (-1) = ht.simple 0 := by
  simp only [hw,long_action ht red,plus,short,rt_eq]
  decide

theorem dominant_theta (red : G.Reductive) : d.DominantRoot (rt ht 3 2) := by
  obtain ⟨h,hd,_⟩ := reductive_root_hypotheses d red
  refine ⟨h,hd,(positive ht red _ _).mpr (by unfold Positive; decide),?_⟩
  apply (d.dominant_iff_simple red _).mpr
  intro b hb
  obtain ⟨i,hi⟩ := ht.simpleEquiv.surjective ⟨b,hb⟩
  have he : ht.simple i = b := congrArg Subtype.val hi
  rw [← he]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [pair₀]
    decide
  rw [pair₁]
  decide

variable {p : d.RootGroups}

theorem short_bracket (red : G.Reductive) (sc : SimplyConnected ht) (h : p.RootSpaces) :
    G.model.ad (rootVec p (rt ht 3 2)) (rootVec p (rt ht (-3) (-1))) ≠ 0 := by
  have ht' := dominant_theta ht red
  have hγ : rt ht 3 2 ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inl ht'.root)
  have hδ : rt ht (-3) (-1) ∈ d.signedRoots := by
    rw [signed ht red]
    unfold Positive
    decide
  obtain ⟨g,hg⟩ := d.longest_normalizes
  change F.Implements g d.w₀.toLinearMap at hg
  have hus : ∀ β ∈ d.signedRoots, d.w₀ β ∈ d.signedRoots :=
    fun β hβ => by rw [negative ht red sc]; exact signed_neg hβ
  rw [ad_rootVec_ne_zero_iff_weyl h hg hus hγ hδ,negative ht red sc,negative ht red sc,
    rootVec_neg_pos h.support.signed p ht'.root,
    show -rt ht (-3) (-1) = rt ht 3 1 by rw [neg,rt_eq]; decide]
  have hρ : rt ht 3 1 ∈ d.signedRoots := by
    rw [signed ht red]
    unfold Positive
    decide
  have h₁ : Lattice.pair (rt ht 3 1) (d.coroot (rt ht 3 2)) = 1 :=
    pair_theta ht red 3 1
  have h₂ : rt ht 3 2 + rt ht 3 1 ∉ d.roots := by
    rw [plus,positive ht red]
    unfold Positive
    decide
  intro hz
  exact rootVec_ne h hρ (ht'.single_injective h₁ h₂ (rootVec_weight h.support.signed p hρ)
    (p := p) hz)

theorem long_bracket (red : G.Reductive) (sc : SimplyConnected ht) (h : p.RootSpaces)
    (hw : WeylInvolution d w) (hl : ∀ i, w i = d.rootReflection (rt ht 3 2) i) :
    G.model.ad (rootVec p (rt ht 2 1)) (rootVec p (rt ht (-1) (-1))) = 0 := by
  have hγ : rt ht 2 1 ∈ d.signedRoots := by
    rw [signed ht red]
    unfold Positive
    decide
  have hf : ht.simple 0 ∈ fixedRoots d w := by
    refine Finset.mem_filter.mpr ⟨(d.mem_signedRoots _).mpr (.inl (ht.simple_mem_roots _)),?_⟩
    rw [hl,short,long_action ht red,rt_eq]
    decide
  obtain ⟨he,_,hs⟩ := long_pair ht red hl
  by_contra hn
  have hm := (mem_Omega_iff_ad_ne_zero h (reductive_root_hypotheses d red).2.1 hw hf).mpr
    ⟨_,hγ,by rw [he,hs],by rw [he]; exact hn⟩
  rw [long_omega ht red sc hl] at hm
  exact Finset.notMem_empty _ hm

end PhaseTwo.ManuscriptTable.GTwo
