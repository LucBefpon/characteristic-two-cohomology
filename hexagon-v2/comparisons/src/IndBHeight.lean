import IndBSumAction
import PhaseTwo.ManuscriptAB

/-!
The height associated graded as the external algebra of geometric
sections. The group action comes from the literal quotient stages.
There is a single comparison carrying both gradings on untwisted Ext.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup PhaseTwo
open scoped DirectSum TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K A B R S : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)
  (X : G.AlgebraAction B)
local notation "sep" => G.separating_of_smooth red.smooth

/-- The geometric assertion, with no reference to the coordinate
section sum or an action on that sum in its statement. -/
structure Height where
  iso : d.HeightSum X ≃ₐ[K] SectionAlgebra d red K
  family : ∀ (R : Type) [CommRing R] [Algebra K R],
    (R ⊗[K] d.HeightSum X) ≃ₐ[R] SectionAlgebra d red R
  base : ∀ (R : Type) [CommRing R] [Algebra K R] (x : d.HeightSum X) (i : d.Λ),
    family R ((1:R) ⊗ₜ[K] x) i = (iso x i).restrict (Algebra.ofId K R)
  natural : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (u : R →ₐ[K] S) (x : R ⊗[K] d.HeightSum X) (i : d.Λ),
    (family R x i).restrict u = family S (TensorProduct.map u.toLinearMap LinearMap.id x) i
  height : ∀ m z, (∀ i : d.Λ, d.height i.val ≠ m → iso z i = 0) ↔
    z ∈ (d.heightFiltration X).stepSummand m
  action : G.AlgebraAction (d.HeightSum X)
  induced : (d.heightFiltration X).StepInduced X action
  quotients : Representation.QuotientAction (d.heightFiltration X).stepQuotient
    action.rep X.rep (d.heightFiltration X).space (d.heightFiltration X).stepClass
  equivariant : ∀ (R : Type) [CommRing R] [Algebra K R] (u : G.Point R)
    (x : R ⊗[K] d.HeightSum X),
    family R (action.rep.onTest R u x) = sumAction d red R u (family R x)

structure Degrees (h : Height d red X) (P : ℕ → Submodule K B) : Prop where
  coefficients : ∀ (q : ℕ) (z : d.HeightSum X),
    (∀ i : d.Λ, d.degree i.val ≠ q → h.iso z i = 0) ↔
      z ∈ (d.heightFiltration X).stepPart (P q)
  sections : ∀ (q : ℕ) (i : d.Λ) (x : Piece d red K i), x ≠ 0 →
    (h.iso.symm (entry d red K i x) ∈ (d.heightFiltration X).stepPart (P q) ↔
      d.degree i.val = q)

variable {d X}

def heightOver (e : d.HeightSum X ≃ₐ[K] d.SectionSum)
    (R : Type) [CommRing R] [Algebra K R] :
    (R ⊗[K] d.HeightSum X) ≃ₐ[R] SectionAlgebra d red R :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e).trans (overSum d red R)

theorem heightOver_apply (e : d.HeightSum X ≃ₐ[K] d.SectionSum) (x : R ⊗[K] d.HeightSum X) :
    heightOver red e R x = overSum d red R (e.toLinearMap.baseChange R x) := by
  apply congrArg (overSum d red R)
  change Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e x = _
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem heightOver_natural (e : d.HeightSum X ≃ₐ[K] d.SectionSum)
    (f : R →ₐ[K] S) (x : R ⊗[K] d.HeightSum X) (i : d.Λ) :
    (heightOver red e R x i).restrict f =
      heightOver red e S (TensorProduct.map f.toLinearMap LinearMap.id x) i := by
  rw [heightOver_apply,heightOver_apply,overSum_natural,change_component]

theorem heightOver_base (e : d.HeightSum X ≃ₐ[K] d.SectionSum)
    (R : Type) [CommRing R] [Algebra K R] (x : d.HeightSum X) (i : d.Λ) :
    heightOver red e R ((1:R) ⊗ₜ[K] x) i =
      ((e.trans (groundSum d red)) x i).restrict (Algebra.ofId K R) := by
  rw [heightOver_apply,LinearMap.baseChange_tmul,overSum_tmul,AlgEquiv.trans_apply,groundSum_apply]
  exact (extend_ground d red i.val (e x i) R).symm

theorem liftHeight (e : d.HeightSum X ≃ₐ[K] d.SectionSum)
    (h : d.HeightPresentation X sep e) :
    ∃ H : Height d red X, H.iso = e.trans (groundSum d red) ∧
      ∀ (R : Type) [CommRing R] [Algebra K R], H.family R = heightOver red e R := by
  obtain ⟨Y,Z,hY,hZ,_,ht,_,hq,_⟩ := h.rational
  refine ⟨⟨e.trans (groundSum d red),heightOver red e,heightOver_base red e,
    fun f x i => heightOver_natural red e f x i,?_,Y,hY,hq,?_⟩,rfl,fun _ => rfl⟩
  · intro m z
    rw [←h.height]
    apply forall_congr'
    intro i
    rw [AlgEquiv.trans_apply,groundSum_apply]
    exact imp_congr_right fun _ => (ground d red i.val).map_eq_zero_iff
  intro R _ _ u x
  rw [heightOver_apply,heightOver_apply,←ht R u x,overSum_equivariant d red R hZ]

theorem liftDegrees (e : d.HeightSum X ≃ₐ[K] d.SectionSum)
    {P : ℕ → Submodule K B} (h : d.DegreePresentation X e P)
    (H : Height d red X) (he : H.iso = e.trans (groundSum d red)) : Degrees d red X H P := by
  constructor
  · intro q z
    rw [←h.coefficients]
    apply forall_congr'
    intro i
    rw [he,AlgEquiv.trans_apply,groundSum_apply]
    exact imp_congr_right fun _ => (ground d red i.val).map_eq_zero_iff
  intro q i x hx
  rw [he]
  change (e.symm ((groundSum d red).symm (entry d red K i x)) ∈ _ ↔ _)
  rw [groundSum_inverse_entry]
  exact h.sections q i _ ((ground d red i.val).symm.map_ne_zero_iff.mpr hx)

variable (d)

/-- The two actual Theorem B height presentations. Both are equivariant
over all test algebras. On Ext the very same isomorphism gives the
degree placement, including the converse for nonzero sections. -/
theorem theoremB_height :
    (∃ H : Height d red (G.extUntwist red.smooth),
      Degrees d red (G.extUntwist red.smooth) H (fun q => Untwist.sub (G.FirstExtq q))) ∧
    Nonempty (Height d red (G.tateUntwist red.smooth)) := by
  have b := (((Manuscript.theoremB K).presentations.at_group G red).2 F).2 d
  obtain ⟨e,he,de⟩ := b.ext_height_and_degree
  obtain ⟨t,ht⟩ := b.tate_height
  obtain ⟨E,hE,_⟩ := liftHeight red e he
  obtain ⟨T,_⟩ := liftHeight red t ht
  exact ⟨⟨E,liftDegrees red e de E hE⟩,⟨T⟩⟩

#print axioms liftHeight
#print axioms liftDegrees
#print axioms theoremB_height
end IndB.Borel
