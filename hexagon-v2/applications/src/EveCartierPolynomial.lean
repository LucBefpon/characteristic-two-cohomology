import EveCartierDense
import CanonicalOrbitCartier

/-!
# A polynomial coefficient test for the actual dense operator

Use the perfect functional of a polynomial normalization of the raw
cup ring. Compare the two released absolute operators by adjunction,
then test all outputs after multiplication by arbitrary elements of the
raw ring. No trace or volume identification is part of the input.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Vertex CharTwo.Vertex.Injective CharTwo.Vertex.FRegular
open CharTwo.AffineGroup CharTwo.AffineGroup.Flag PhaseTwo.Trace
open PhaseTwo.ManuscriptVolume (Perfect)
open PhaseTwo.ManuscriptEmbedding (cupMap cup_bijective)
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K σ R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [Fintype σ]
    [CommRing R] [Algebra (MvPolynomial σ K) R]
    {m : R →ₗ[MvPolynomial σ K] MvPolynomial σ K}

omit [CharP K 2] [IsAlgClosed K] [Fintype σ] in
theorem perfect_of_adjoint (hm : Function.Bijective (Coind.adjoint (A := R) m)) :
    Perfect m := by
  intro f
  obtain ⟨x,hx⟩ := hm.surjective (Coind.ofLin f)
  have e (z : R) : m (z*x) = f z :=
    congrArg (fun u : Coind (MvPolynomial σ K) R (MvPolynomial σ K) => u z) hx
  refine ⟨x,fun z => (congrArg m (mul_comm _ _)).trans (e z),fun y hy => hm.injective ?_⟩
  apply Coind.ext
  intro z
  change m (z*y) = m (z*x)
  rw [e,mul_comm,hy]

theorem relative_linear (m : R →ₗ[MvPolynomial σ K] MvPolynomial σ K)
    (p : MvPolynomial σ K) (x : R) :
    ((cartier K σ).comp m.toAddMonoidHom) ((algebraMap _ R p)^(2^1 : ℕ)*x) =
      p * ((cartier K σ).comp m.toAddMonoidHom) x := by
  change cartier K σ (m ((algebraMap (MvPolynomial σ K) R p)^2*x)) = p * cartier K σ (m x)
  rw [← map_pow,← Algebra.smul_def,map_smul,smul_eq_mul,cartier_mul]

theorem recover_eq [CharP R 2] (hm : Function.Bijective (Coind.adjoint (A := R) m)) :
    recoverOperator (e := 1) m hm (relative_linear m) =
      CanonicalOrbit.operator (perfect_of_adjoint hm) := by
  apply AddMonoidHom.ext
  intro x
  apply (recoverOperator_iff (e := 1) (relative_linear m) m hm _ _).mpr
  intro z
  change cartier K σ (m (z^2*x)) = m (z * CanonicalOrbit.operator _ x)
  rw [mul_comm,CanonicalOrbit.operator_spec]

theorem polynomial_generator [CharP R 2] (hf : Perfect m)
    {T : R →+ R} (hT : Generator T) : Generator (CanonicalOrbit.operator hf) := by
  have hs (S : R →+ R) (h : FLinear 1 S) : ∃ a, ∀ x, S x = CanonicalOrbit.operator hf (a*x) := by
    obtain ⟨a,ha,_⟩ := CanonicalOrbit.operator_generator hf S h
    exact ⟨a,fun x => (ha x).symm⟩
  obtain ⟨a,ha⟩ := hs _ hT.linear
  obtain ⟨z,hz⟩ := hT.onto
  exact ⟨CanonicalOrbit.operator_linear hf,⟨a*z,(ha z).symm.trans hz⟩,hs⟩

variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {B : G.Flag} {d : B.Data}

/-- The perfect functional is available from the same normalization
used by PhaseTwo.Trace.normalized. -/
theorem cup_presentation (red : G.Reductive) (d : B.Data) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → G.H), d.D = Fintype.card ι ∧
      letI := (MvPolynomial.aeval (R := K) r).toRingHom.toAlgebra
      ∃ f : G.H →ₗ[MvPolynomial ι K] MvPolynomial ι K, Function.Bijective (Coind.adjoint (A := G.H) f) := by
  obtain ⟨⟨n,ι,I,hι,hI,w,r,g,b,τ,P,he,_,ht⟩,hdom⟩ := d.cup_normalization red
  refine ⟨ι,hι,r,he,?_⟩
  let := (MvPolynomial.aeval (R := K) r).toRingHom.toAlgebra
  have hm (p : MvPolynomial ι K) : algebraMap (MvPolynomial ι K) G.H p = MvPolynomial.aeval r p := rfl
  exact ⟨P.linearCoord hm b,P.adjoint_bijective hm G.cupInternal ht⟩

/-- A test in the polynomial ring, with raw input t and output scalar
b². Its right hand side identifies the actual public Tate operator. -/
theorem polynomial_test [CharP G.H 2] [Algebra (MvPolynomial σ K) G.H]
    (red : G.Reductive) (q : d.RootGroups)
    {f : G.H →ₗ[MvPolynomial σ K] MvPolynomial σ K} (hf : Perfect f) :
    let t := (cupMap red (multiplier red q)).val
    ∃ b : K, b ≠ 0 ∧ CanonicalOrbit.operator hf t = algebraMap K G.H (b^2) ∧
      ∀ S : Untwist K G.T →+ Untwist K G.T,
        (∀ (x : Untwist K G.T) (y : G.H),
          cartier K σ (f (t * (cupMap red x).val * y^2)) =
            f (y * ((b^2) • (cupMap red (S x)).val))) ↔ S = denseOperator red d := by
  intro t
  obtain ⟨C,v,z,h⟩ := frame_at red q (QuotAtlas.dense_row red q).choose
  have hg := polynomial_generator hf (invariant_cup red d).choose_spec.1
  obtain ⟨b,hb,h₁,_,hD⟩ := cup_trace (red := red) h hg (multiplier_scalar (red := red) h q)
  let D := (FrobBridge.coordinated red d).choose_spec.choose_spec.choose
  have hc (x : Untwist K G.T) : D (cupMap red x) =
      cupMap red (PhaseTwo.ManuscriptEmbedding.sectionMap C z x) := by
    rw [← coordinated_eq (red := red) h]
    exact (FrobBridge.coordinated red d).choose_spec.choose_spec.choose_spec.2.2.1 x
  have formula (x : Untwist K G.T) (y : G.H) :
      cartier K σ (f (t * (cupMap red x).val * y^2)) =
        f (y * ((b^2) • (cupMap red (denseOperator red d x)).val)) := by
    have ht := (hD _).mp hc (cupMap red x)
    rw [hc] at ht
    rw [← CanonicalOrbit.operator_spec hf,ht,dense_eq (red := red) h]
  refine ⟨b,hb,h₁,fun S => ⟨fun hs => ?_,?_⟩⟩
  · apply AddMonoidHom.ext
    intro x
    have he := CanonicalOrbit.separates hf (fun y => (hs x y).symm.trans (formula x y))
    have he' := congrArg (fun u : G.H => (b^2)⁻¹ • u) he
    rw [inv_smul_smul₀ (pow_ne_zero 2 hb),inv_smul_smul₀ (pow_ne_zero 2 hb)] at he'
    exact (cup_bijective red).1 ((Untwist.of K G.H).symm.injective he')
  rintro rfl
  exact formula

#print axioms perfect_of_adjoint
#print axioms recover_eq
#print axioms polynomial_generator
#print axioms cup_presentation
#print axioms polynomial_test
end EveCartier
end
