import PhaseTwo.ManuscriptEarlyCartanEquivalence

/-! # Integer gradings and highest lines in Proposition 7.1 -/

namespace PhaseTwo.Manuscript.Cartan
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open CharTwo.Vertex CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Manuscript.Hull
open CharTwo.Extension.FaceCartan (cartanFaceFamily cartanFace)
open AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {L : AddSubgroup F.P} {X : G.AlgebraAction B}
    {a b : F.P} {m n : ℤ} {x y : B}

variable {U : IndexedAlgebra K B ℤ} {ℓ : F.P → ℤ} {q : ℤ}

/-- The additive data of an internal ℤ-grading. No positivity or
connectedness assumption is made on the degrees. -/
structure Decomposition (U : IndexedAlgebra K B ℤ) where
  proj : ℤ → B →ₗ[K] B
  homogeneous (q : ℤ) (x : B) : proj q x ∈ U.space q
  on_pure {q : ℤ} {x : B} : x ∈ U.space q → ∀ p, proj p x = if p = q then x else 0
  decompose (x : B) : ∃ T : Finset ℤ, ∑ q ∈ T, proj q x = x

/-- The degree assigned to each highest line by the given grading. -/
def Placed (d : F.Data) (X : G.AlgebraAction B) (U : IndexedAlgebra K B ℤ)
    (ℓ : F.P → ℤ) : Prop :=
  ∀ a : F.P, ∀ x ∈ Highest d X.rep a, x ∈ U.space (ℓ a)

namespace Decomposition
variable (D : Decomposition U)

omit [IsAlgClosed K] in
theorem fixed (hx : x ∈ U.space q) : D.proj q x = x :=
  (D.on_pure hx q).trans (ite_eq_left rfl)

omit [IsAlgClosed K] in
include D in
theorem unique (hx : x ∈ U.space m) (hy : x ∈ U.space n) (hne : x ≠ 0) : m = n := by
  by_contra h
  exact hne ((D.fixed hx).symm.trans ((D.on_pure hy m).trans (ite_eq_right h)))

omit [IsAlgClosed K] in
theorem equivariant (hU : Canonical.Graded U X) (q : ℤ) :
    Equivariant X.rep X.rep (D.proj q) := by
  intro g x
  obtain ⟨T,hT⟩ := D.decompose x
  rw [X.act_rep,← hT,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.on_pure (hU g i _ (D.homogeneous i x)),D.on_pure (D.homogeneous i x)]
  split
  · rw [X.act_rep]
  exact (map_zero _).symm

end Decomposition

omit [IsAlgClosed K] in
theorem graded_stable (hU : Canonical.Graded U X) (q : ℤ) :
    CharTwo.Symbol.Weights.Stable X.rep.onPoints (U.space q) := by
  intro g x hx
  rw [X.act_rep]
  exact hU g q x hx

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

include red in
/-- A nonzero vector in a stable space can be bounded by the height of
a nonzero highest vector in that very space. -/
theorem highest_bound (d : F.Data) {S : Submodule K B}
    (hS : CharTwo.Symbol.Weights.Stable X.rep.onPoints S) (hx : x ∈ S) (hn : x ≠ 0) :
    ∃ a : F.P, x ∈ d.W X.rep (d.height a) ∧
      ∃ y ∈ S, y ≠ 0 ∧ y ∈ Highest d X.rep a := by
  obtain ⟨P,hp,hx'⟩ := small_orbit hS hx
  let _ := hp.2.1
  have hne : P ≠ ⊥ := fun h => hn ((Submodule.mem_bot K).mp (h ▸ hx'))
  let s := d.orderSectionData red
  obtain ⟨a,ha,y,hy,hy',hh⟩ := LeviCheck.top_weight d X.rep P hp.2.2 hne
    ((s.parameters.contracts s.positive).rational X.rep).1
  exact ⟨a,ha hx',y,hp.1 hy,hy',(highest_iff red).mpr hh⟩

namespace UpperIso
variable (e : UpperIso d J L X) (D : Decomposition U)
    (hU : Canonical.Graded U X) (hp : Placed d X U ℓ)

include e red D hU hp in
theorem placed_bound (hx : x ∈ U.space q) (hn : x ≠ 0) :
    ∃ i : d.Λ, x ∈ d.W X.rep (d.height i.val) ∧ ℓ i.val = q := by
  obtain ⟨a,ha,y,hy,hy',hh⟩ := highest_bound red d (graded_stable hU q) hx hn
  have hi := e.support red hh hy'
  exact ⟨⟨a,hi.1.1⟩,ha,D.unique (hp a y hh) hy hy'⟩

include e red D hU hp in
theorem positive (hl : ℓ = d.degree ∨ ℓ = d.height) (hq : q < 0)
    (hx : x ∈ U.space q) : x = 0 := by
  by_contra hn
  obtain ⟨i,_,hi⟩ := e.placed_bound red D hU hp hx hn
  rw [← hi] at hq
  rcases hl with rfl | rfl
  · exact hq.not_ge (d.degree_nonneg i)
  exact hq.not_ge (d.height_nonneg i)

/-- Positivity follows from the condition on highest lines. -/
def internal (hl : ℓ = d.degree ∨ ℓ = d.height) : Canonical.Internal U where
  proj q := (D.proj q).toAddMonoidHom
  homogeneous := D.homogeneous
  on_pure := D.on_pure
  decompose := D.decompose
  multiply := U.mul
  scalar c := by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ U.one
  positive hq hx := e.positive red D hU hp hl hq hx

end UpperIso

end
end PhaseTwo.Manuscript.Cartan
