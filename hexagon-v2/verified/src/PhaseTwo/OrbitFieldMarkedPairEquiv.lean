import PhaseTwo.OrbitFieldMarkedPairQuotient

/-! The orbit correspondence on geometric conjugacy classes of rational points. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)
variable (h : SplitField.Marked G L)

include h in
theorem coneLabel_onto : Function.Surjective (coneLabel red) := by
  obtain ⟨r⟩ := representatives red h
  exact fun i => ⟨coneClass red (r.point i),Subtype.ext (r.cone i)⟩

include h in
theorem groupLabel_onto : Function.Surjective (groupLabel red) := by
  obtain ⟨r⟩ := representatives red h
  intro j
  refine ⟨groupClass red (r.partner (order red j)),Subtype.ext ?_⟩
  exact (r.group _).trans (congrArg Subtype.val ((order red).symm_apply_apply j))

def coneLabels : ConeClasses red ≃ coneClosures red :=
  Equiv.ofBijective (coneLabel red) ⟨(coneLabel red).injective,coneLabel_onto red h⟩

def groupLabels : GroupClasses red ≃ involutionClosures red :=
  Equiv.ofBijective (groupLabel red) ⟨(groupLabel red).injective,groupLabel_onto red h⟩

def correspondence : ConeClasses red ≃ GroupClasses red :=
  (coneLabels red h).trans ((order red).toEquiv.symm.trans (groupLabels red h).symm)

theorem correspondence_iff (p : Null G) (q : Invol G) :
    correspondence red h (coneClass red p) = groupClass red q ↔ Match red p q := by
  rw [correspondence,Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_eq]
  exact Subtype.ext_iff

theorem geometric_iff (D : Type) [Field D] [Algebra K D] [CharP D 2] [IsAlgClosed D]
    (p : Null G) (q : Invol G) :
    correspondence red h (coneClass red p) = groupClass red q ↔
      IsConj (expPoint (red.extendField D) (extendNull red D p)).val (extendPoint D q.val) :=
  (correspondence_iff red h p q).trans (match_iff red)

theorem correspondence_pair {p : Null G} {q : Invol G} (hp : Pair red p q) :
    correspondence red h (coneClass red p) = groupClass red q :=
  (correspondence_iff red h p q).mpr (pair_matches red hp)

theorem realizes_class (u : ConeClasses red) :
    ∃ (p : Null G) (q : Invol G), Pair red p q ∧ (∃! φ, Canonical red p φ) ∧
      coneClass red p = u ∧ groupClass red q = correspondence red h u := by
  obtain ⟨r⟩ := representatives red h
  let i := coneLabel red u
  have he : coneClass red (r.point i) = u := (coneLabel red).injective (Subtype.ext (r.cone i))
  have hc := r.canonical i
  exact ⟨_,_,r.paired i,⟨_,hc,fun _ hφ => LineField.unique red _ hφ hc⟩,he,
    (correspondence_pair red h (r.paired i)).symm.trans (congrArg _ he)⟩

end
end PhaseTwo.OrbitFieldMarkedPair
