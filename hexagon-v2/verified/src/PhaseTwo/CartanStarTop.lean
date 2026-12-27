import PhaseTwo.CartanStarWeight

/-! # The label is the unique weight of maximal height in its summand -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

section
variable {L A : Type} [Field L] [Infinite L] [CommRing A] [Algebra L A]
    {G : AffineGroup L A} {F : G.Flag} {d : F.Data}

theorem section_maximal (p : d.SectionData) {a b : F.P} {f : d.nabla b}
    (hf : f ∈ d.weights.eig (inducedAct d.weights b) a) (hn : f ≠ 0)
    (hh : d.height b ≤ d.height a) : a = b := by
  apply section_at_identity hf
  intro hz
  obtain ⟨x,hx⟩ := f.property.1
  change G.regular x = f.val at hx
  have he : x ∈ d.weights.eig G.regularL a := by
    intro t ht
    apply p.big.regular_injective
    funext g
    rw [G.regular_left,map_smul,hx,Pi.smul_apply,smul_eq_mul]
    exact congrArg (fun y : d.nabla b => y.val g) (hf t ht)
  have hm : x ∈ G.m ^ 1 := by
    rw [pow_one]
    change G.regular x 1 = 0
    rwa [hx]
  have hne : x ≠ 0 := by
    intro h
    apply hn
    apply Subtype.ext
    rw [← hx,h,map_zero]
    rfl
  have hu := inducedSpace_eig_order p.big (p.parameters.contracts p.positive)
    (d.mem_inducedSpace.mpr (hx.symm ▸ f.property)) he hne hm
  omega
end

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable [CharP K 2] {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {X : G.frobeniusTwist.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (p : GroundSection.Isomorphism d X J P)
variable [Algebra.FiniteType K A] (red : G.Reductive) (hs : UpperField.Matches F σ)
include red hs
open GroundSection GroundCharacter WeightBlock

theorem occurs_section (i : d.Λ) (a : F.P) :
    (∃ x : R, x ∈ space σ X a ∧ project p i x = x ∧ x ≠ 0) ↔
      ∃ f ∈ d.weights.eig (inducedAct d.weights i.val) a, f ≠ 0 := by
  let hd := (G.extendField L).separating_of_smooth (red.extendField L).smooth
  have he : d.schemeWeight (Induced.rep hd d.weights i.val) a =
      d.weights.eig (inducedAct d.weights i.val) a :=
    (d.schemeWeight_eq _ _).trans (congrArg (fun π => d.weights.eig π a)
      (Induced.onPoints hd d.weights i.val))
  have hh := section_rank hs red d i.val a
  rw [he] at hh
  let _ := (d.ext_character (red.extendField L)).finite_sections i
  let _ := HeightKernel.finite_intersection
    (Q := space σ G.frobeniusTwist.leftRegular a) (sections_finite red d i)
  rw [occurs_iff,← Submodule.ne_bot_iff,← Submodule.nontrivial_iff_ne_bot,
    ← Submodule.nontrivial_iff_ne_bot,← Module.finrank_pos_iff (R := K),
    ← Module.finrank_pos_iff (R := L),hh]

theorem highest (i : d.Λ) :
    ∃ x : R, x ∈ space σ X i.val ∧ project p i x = x ∧ x ≠ 0 := by
  obtain ⟨r,hr⟩ := root_structure L _ (red.extendField L) F d
  let q := r.sectionData hr (red.extendField L)
  let f := q.normalized i
  apply (occurs_section p red hs _ _).mpr
  refine ⟨f.f,(f.highest q.big.oppositeCell q.big.normalizes).1,?_⟩
  intro hz
  have h := f.norm
  rw [hz] at h
  exact zero_ne_one h

theorem highest_unique (i : d.Λ) {a : F.P} (hh : d.height i.val ≤ d.height a)
    {x : R} (hx : x ∈ space σ X a) (hp : project p i x = x) (hn : x ≠ 0) : a = i.val := by
  obtain ⟨f,hf,hne⟩ := (occurs_section p red hs i a).mp ⟨x,hx,hp,hn⟩
  obtain ⟨r,hr⟩ := root_structure L _ (red.extendField L) F d
  exact section_maximal (r.sectionData hr (red.extendField L)) hf hne hh

end
end PhaseTwo.CartanStar
