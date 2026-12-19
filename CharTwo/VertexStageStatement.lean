import CharTwo.VertexStageDiagram
import CharTwo.VertexStageDuality

/-!
# Rationality and scheme invariance for the canonical shift via finite stages

The shift input is the point-fixed algebraic generator only. In
particular no rationality of a dual action or scheme invariance of a
generator is used as a hypothesis.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K R A : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ}
    {X : G.AlgebraAction R} {h : Graded U X}

structure Verification (L : Internal U) (hd : G.separating) (Y : Tower h) (D : ℕ)
    [IsNoetherianRing R] [Module.Finite K (U.space 0)]
    [ht : ∀ j, Module.Finite K (LocalCohomology U D j)] : Prop where
  diagram : Diagram L hd Y
  duality : ∀ j, Duality L hd Y D j
  original : h.RationalShift D D
  limit : Direct.RationalShift h D D
  generator : ∃ (w : Omega U D D) (hw : Generates w),
    Fixed (Y.omegaRep hd D D) w ∧
    Fixed (Y.limit L hd D D) (dualEquiv U D D w) ∧
    (∀ i, (Y.limit L hd D (i+D)).TestMap X.rep
      ((U.space i).subtype.comp (generatorEquiv hw i).symm.toLinearMap)) ∧
    (∀ m, Fixed (Y.degreeDual L hd m D (-(D : ℤ)))
      (degreeCoordinate L m D D (dualEquiv U D D w))) ∧
    ∀ m (S : Type) [CommRing S] [Algebra K S] (g : G.Point S)
      (z : S ⊗[K] Degree U m D (-(D : ℤ))),
      pairing (1 ⊗ₜ[K] degreeCoordinate L m D D (dualEquiv U D D w))
          ((Y.degree m D (-(D : ℤ))).onTest S g z) =
        pairing (1 ⊗ₜ[K] degreeCoordinate L m D D (dualEquiv U D D w)) z

def Verified (L : Internal U) (h : Graded U X) (D : ℕ) : Prop :=
  ∃ (hd : G.separating) (_hn : IsNoetherianRing R) (_hf : Module.Finite K (U.space 0))
    (_ht : ∀ j, Module.Finite K (LocalCohomology U D j)),
    ∃! Y : Tower h, Verification L hd Y D

theorem verification [IsNoetherianRing R] (L : Internal U) (hd : G.separating)
    (hf : ∀ i, Module.Finite K (U.space i)) (Y : Tower h) {D : ℕ}
    [ht : ∀ j, Module.Finite K (LocalCohomology U D j)]
    (hs : h.FixedGenerator D D) : Verification L hd Y D := by
  refine ⟨diagram L hd Y,(fun j => duality L hd Y D j),Y.original L hd D D hf hs,
    Y.rational_shift L hd hf hs,?_⟩
  obtain ⟨w,hw,hg⟩ := hs
  have h₁ : Fixed (Y.omegaRep hd D D) w :=
    fixed_of_points hd fun g => (Y.omega_point hd D D g w).trans (hg g)
  have h₂ := Y.generator_fixed L hd hg
  exact ⟨w,hw,h₁,h₂,fun i => Y.generator_test L hd hw hg i,
    fun m => Y.fixed_degree L hd h₂ m,fun m => Y.invariant L hd h₂ m⟩

theorem verified [IsNoetherianRing R] (L : Internal U) (hd : G.separating)
    (hf : ∀ i, Module.Finite K (U.space i)) {D : ℕ}
    (hs : h.FixedGenerator D D) : Verified L h D := by
  obtain ⟨Y⟩ := tower L h hd
  obtain ⟨w,hw,hg⟩ := hs
  let ht := finite_top U hw hf
  exact ⟨hd,inferInstance,hf 0,ht,Y,verification L hd hf Y ⟨w,hw,hg⟩,fun Z _ => Tower.unique hd Z Y⟩

end
end CharTwo.Canonical.Stage
