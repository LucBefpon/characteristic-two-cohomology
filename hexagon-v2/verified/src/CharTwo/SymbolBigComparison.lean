import CharTwo.SymbolOrbitSquares
import CharTwo.SymbolOrdinary
import CharTwo.SymbolSqueeze

/-!
# Comparison from ordinary representation theory and two orbit tests

The section ring on the puncture is a subalgebra of relative squares.
The stabilizer of the tangent vector forces the half-weight of every
highest vector to be self-dual. The two dimension bounds therefore
agree, giving the symbol isomorphism as soon as high-degree comparison
with the vertex is available.
-/
namespace CharTwo.AffineGroup.BigCell
open Symbol Vertex
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {W : Weights K (G.Point K) Λ} {r : Doubled W}
  {B : BigCell W} {o : Opposition r}

theorem Opposition.asymmetric (o : Opposition r) (m : ℕ) (j : o.Other m) :
    o.pair m j ≠ (o.pair m j).swap := by
  intro he
  have h := o.distinct m (a₁ := .inr (.inl j)) (a₂ := .inr (.inr j)) he
  cases h

theorem Ordinary.self_cover (D : B.Ordinary o) (j : Λ)
    (h : ∃ a : A, a ≠ 0 ∧ W.Highest G.regularL j a) (hm : B.Matched (j,j)) :
    ∃ m i, j = r.half m i := by
  obtain ⟨m,k,he⟩ := D.cover (j,j) h hm
  rcases k with i|i|i
  · exact ⟨m,i,congrArg Prod.fst he⟩
  · change (j,j) = o.pair m i at he
    exact (o.asymmetric m i (he.symm.trans (congrArg Prod.swap he))).elim
  · change (j,j) = (o.pair m i).swap at he
    exact (o.asymmetric m i ((congrArg Prod.swap he).symm.trans he)).elim

/-- Conditions on an actual order-two curve. The stabilizer test uses
only that `(1+w₀)T` fixes the velocity. -/
structure TestOrbit (B : BigCell W) (c : G.Arc K) [CharP K 2] [Algebra.FiniteType K A] : Prop where
  tangent : c.tangent ≠ 0
  cell : B.Open (c.specialize 1)
  dense : Arc.DenseBorel W c.tangent
  fixes : ∀ t ∈ W.torus, t * (B.n*t⁻¹*B.n)⁻¹ ∈ Arc.stabilizer W c.tangent

variable [CharP K 2] [Algebra.FiniteType K A] [IsDomain A]
  {c : G.Arc K} (D : B.Ordinary o) (h : B.TestOrbit c)

theorem TestOrbit.matched (h : B.TestOrbit c) {j : Λ} {a : A} (hn : a ≠ 0)
    (ha : W.Highest G.regularL j a)
    (ht : ∀ t ∈ baseTorus W (c.sectionImage h.tangent), W.χ j t = 1) :
    B.Matched (j,j) := by
  intro t hT
  let u := B.n*t⁻¹*B.n
  have hu : u ∈ W.torus := B.torus t hT
  have hf : t * u⁻¹ ∈ baseTorus W (c.sectionImage h.tangent) :=
    Arc.stabilizer_le h.tangent (W := W) (h.fixes t hT)
  have he : G.regularL t a = G.regularL (t * u⁻¹) (G.regularL u a) := by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right]
  rw [(W.mem_eig _).mp ha.1 t hT,(W.mem_eig _).mp ha.1 u hu,map_smul,
    (W.mem_eig _).mp ha.1 _ hf.1,ht _ hf,one_smul] at he
  exact smul_left_injective K hn he

include D in
theorem Ordinary.upper : Arc.Upper c h.tangent r where
  d := B.split
  up := B.up
  down := B.down
  dense := h.dense.sections h.tangent
  cover := by
    rintro j ⟨a,hn,ha⟩ ht
    exact D.self_cover j ⟨a,hn,ha⟩ (h.matched hn ha ht)

variable [IsReduced ↥(Puncture G.polyD)] (s : G.Smooth)
  (perfect : ∀ x : K, ∃ z, z^2 = x)

include D perfect in
theorem Ordinary.section_bijective :
    Function.Bijective (c.orbit.sectionMap s h.dense.dominant) :=
  Arc.section_bijective s h.dense.dominant perfect D.twoSided (D.at_open h.cell)
    (D.upper h) (c.section_squares s B.regular_injective h.tangent)

include s perfect in
theorem Ordinary.target_size (D : B.Ordinary o) (m : ℕ) :
    Module.finrank K (c.target h.tangent B.split m) =
      ∑ n ∈ Finset.range m, ∑ i, Module.finrank K (G.Induced W (r.half n i)) :=
  Arc.target_size s h.dense.dominant perfect D.twoSided (D.at_open h.cell)
    (D.upper h) (c.section_squares s B.regular_injective h.tangent) m

/-- The symbol isomorphism for the intrinsic powers of the augmentation
ideal on the inversion Tate quotient. -/
def Ordinary.symbolIso (high : SectionHigh G.polyD) : G.SymbolIso s :=
  Arc.symbolIsoOfTower s h.dense.dominant perfect D.twoSided (D.at_open h.cell)
    (D.upper h) (c.section_squares s B.regular_injective h.tangent) high

end
end CharTwo.AffineGroup.BigCell
