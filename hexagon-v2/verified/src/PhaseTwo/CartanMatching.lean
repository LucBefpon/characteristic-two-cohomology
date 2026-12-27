import PhaseTwo.CartanChartNatural

/-! # The same labelled decomposition transported by an isomorphism -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
variable {S : Type} [CommRing S] [Algebra K S] {Y : G.AlgebraAction S}
    {U : ℤ → Submodule K S} {Q : ℕ → Submodule K S}
    (u : Chart X J P d) (v : Chart Y U Q d) (f : R ≃ₐ[K] S)
    (he : ∀ z, v.iso.equiv (Algebra.TensorProduct.map (AlgHom.id E E) f.toAlgHom z) =
      u.iso.equiv z)
variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)
variable [FiniteDimensional K E] [IsGalois K E]

structure Matching (u : Chart X J P d) (v : Chart Y U Q d) (f : R ≃ₐ[K] S)
    (red : G.Reductive) (hs : UpperField.Matches F σ) : Prop where
  coordinates : ∀ z, v.iso.equiv (GaloisBlock.extend E f z) = u.iso.equiv z
  projections : GaloisBlock.Preserves (u.system red hs) (v.system red hs) f
  move : ∀ τ i, (u.system red hs).move τ i = (v.system red hs).move τ i
  orbit : ∀ i, (u.system red hs).orbit i = (v.system red hs).orbit i
  ground : ∀ i x, f ((u.labels red hs ((u.system red hs).index i)).val x) =
    (v.labels red hs ((v.system red hs).index i)).val (f x)
  membership : ∀ i x, f x ∈ part (v.labels red hs ((v.system red hs).index i)) ↔
    x ∈ part (u.labels red hs ((u.system red hs).index i))

include he in
theorem matching : Matching u v f red hs where
  coordinates := coordinate u v f he
  projections := compatible u v f he red hs
  move := (compatible u v f he red hs).move
  orbit := (compatible u v f he red hs).orbit
  ground := carries_label u v f he red hs
  membership := carries_part u v f he red hs

end
end PhaseTwo.WeightBlock
