import JointEightSourceAction

/-! B-canonicity on the original open. In the simple-root calculation
the same coefficient works on every open and for every parameter. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000

theorem pencil_along {S T : Space} {f : S ⟶ T} {σ ν : S.FromFrob} {ψ τ : T.FromFrob}
    (a : Along f σ ψ) (b : Along f ν τ) {t : T.obj ⊤} {u : S.obj ⊤} (h : f.app ⊤ t = u) :
    Along f (pencil σ ν u) (pencil ψ τ t) := by
  apply (along_iff _ _ _).mpr
  intro V s
  rw [pencil_apply,map_add,(along_iff _ _ _).mp a,(along_iff _ _ _).mp b,
    map_mul,← f.natural,h,pencil_apply]
  rfl

variable {K R A : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    {U : Set R} (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q]
    [IsFractionRing R Q]

theorem local_inverse (σ : Operator (openRings K Q U) 1) :
    Along (sourceIso K Q U).inv (localOperator Q U σ) (sourceEquiv σ) := by
  apply (along_iff _ _ _).mpr
  intro W s
  change Opens (zariski U) at W
  exact congrArg (fun t => (openCompare K Q (U := U) W).symm (σ.app W t))
    ((openCompare K Q (U := U) W).apply_symm_apply s).symm

variable [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {j : R →ₐ[K] A} {C : R →+ R} {H : Further X} (m : SourceAndTargets red d X j C H)

theorem marked_canonical :
    FrobBridge.Canonical d (translatedOpen Q (onSource_spec m Q).choose)
      (algebraMap K ((openSpec K (zariski (charts j))).obj ⊤)) (marked m) := by
  let := m.choose
  let := Base.localRings K R Q
  let a := marked_along Q m
  let b := marked_inverse m Q
  have k := (onSource_spec m Q).choose_spec.2.2.2.1
  refine ⟨(retract_iff_one _).mpr ?_,fun t => b.comp ((k.torus t).comp a),?_⟩
  · intro W
    apply (openCompare K Q (U := charts j) W).injective
    refine ((along_iff _ _ _).mp a W 1).trans ?_
    change (onSource m Q).app W (openCompare K Q (U := charts j) W 1) =
      openCompare K Q (U := charts j) W 1
    rw [map_one]
    exact (retract_iff_one _).mp k.retract W
  · intro β hb u
    obtain ⟨ν,hν⟩ := k.root β hb u
    obtain ⟨τ,rfl⟩ := (sourceEquiv (U := charts j) (Q := Q) (K := K)).surjective ν
    refine ⟨localOperator Q (charts j) τ,fun t => ?_⟩
    exact (pencil_along b (local_inverse Q τ)
      ((openCompare K Q (U := charts j) ⊤).symm.commutes t)).comp ((hν t).comp a)

#print axioms pencil_along
#print axioms local_inverse
#print axioms marked_canonical
end JointEight
end
