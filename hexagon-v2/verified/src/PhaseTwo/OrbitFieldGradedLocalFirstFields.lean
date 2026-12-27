import PhaseTwo.OrbitFieldGradedLocalHalf
import PhaseTwo.GaloisProjectionFixed

/-! # Exact tests on degree one for separable and purely inseparable fields -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


open GaloisAction GaloisProjection
variable [CharP K 2] {D : IntermediateField K L}

theorem Defined.ground [IsGalois K D] [IsReduced (L ⊗[K] A)]
    {z : L ⊗[K] A} (hz : Defined D z) {a : A}
    (ha : z^2 = (1:L) ⊗ₜ[K] a) : ∃ y : A, z = (1:L) ⊗ₜ[K] y := by
  obtain ⟨u,rfl⟩ := hz
  have hi := (up_extends (K := K) (E := D) (L := L) (A := A)).injective
  have := isReduced_of_injective _ hi
  have he : u^2 = (1:D) ⊗ₜ[K] a := hi (by rw [map_pow,ha,up_one])
  have ht : ∀ σ : D ≃ₐ[K] D, σ.toLinearMap.rTensor A u = u := by
    intro σ
    apply SquarePair.sq_injective K
    rw [tensor_permute,← map_pow,he,permute_tmul,map_one]
  exact ⟨_,by rw [← fixed_one u ht,up_one]⟩

def SquareFirst (v : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n) : Prop :=
  ∀ x ∈ piece K m 1, ∃ y, (v ((1:L) ⊗ₜ[K] x))^2 = (1:L) ⊗ₜ[K] y

variable {q : A →ₐ[K] K} {v : L ⊗[K] Tangent (RingHom.ker q) →ₐ[L] L ⊗[K] Tangent n}

omit [CharP K 2] in
theorem GroundFirst.square (h : GroundFirst v) : SquareFirst v := by
  intro x hx
  obtain ⟨y,hy⟩ := h x hx
  exact ⟨y^2,by rw [hy,sq,Algebra.TensorProduct.tmul_mul_tmul,one_mul,sq]⟩

theorem Comparison.ground_iff [Normal K L] [Algebra.FiniteType K A] (hv : Comparison v) :
    GroundFirst v ↔ SquareFirst v ∧
      ∃ D : IntermediateField K L, FiniteDimensional K D ∧ IsGalois K D ∧ Realizes D v := by
  constructor
  · intro h
    refine ⟨h.square,hv.galois_iff.mpr ?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := h x hx
    exact ⟨(1:separableClosure K L) ⊗ₜ[K] y,by rw [up_one,hy]⟩
  rintro ⟨hs,D,_,hg,hd⟩ x hx
  have := hv.reduced
  obtain ⟨_,ha⟩ := hs x hx
  exact ((hv.realizes_iff D).mp hd x hx).ground ha

variable {w : AlgebraicClosure K ⊗[K] Tangent (RingHom.ker q) →ₐ[AlgebraicClosure K]
    AlgebraicClosure K ⊗[K] Tangent n}

theorem Comparison.square_iff (hw : Comparison w) :
    SquareFirst w ↔ Realizes (roots K) w := by
  rw [hw.realizes_iff]
  have := hw.reduced
  refine ⟨fun h x hx => ?_,fun h x hx => ground_sq_of_defined roots_square (h x hx)⟩
  obtain ⟨a,ha⟩ := h x hx
  exact defined_of_ground_sq (SquareField.contains Set.univ) ha

theorem Comparison.pure_iff [Algebra.FiniteType K A] (hw : Comparison w) :
    SquareFirst w ↔ ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      IsPurelyInseparable K E ∧ (∀ z : E, ∃ c : K, z^2 = algebraMap K E c) ∧ Realizes E w := by
  refine ⟨fun h => ?_,?_⟩
  · have hd := (hw.realizes_iff _).mp (hw.square_iff.mp h)
    let := tangent_finite K (RingHom.ker q)
    obtain ⟨S,hS,hs⟩ := scope_finite w (roots K) (fun x => show x ∈ scope w (roots K) by
      rw [generated q (scope w _) hd]; trivial)
    let E := IntermediateField.adjoin K (S : Set (AlgebraicClosure K))
    have hle : E ≤ roots K := IntermediateField.adjoin_le_iff.mpr fun _ hz => hS _ hz
    have he (z : E) : ∃ c : K, z^2 = algebraMap K E c := by
      obtain ⟨c,hc⟩ := roots_square (⟨z.val,hle z.property⟩ : roots K)
      exact ⟨c,Subtype.ext (congrArg (fun t : roots K => t.val) hc)⟩
    have hf : FiniteDimensional K E :=
      IntermediateField.finiteDimensional_adjoin (fun c _ => Algebra.IsIntegral.isIntegral c)
    obtain ⟨u,hu⟩ := scope_top w E (hs E fun _ hc => IntermediateField.subset_adjoin K _ hc)
    refine ⟨E,hf,?_,he,u,hw.descend hu,hu⟩
    apply (isPurelyInseparable_iff_pow_mem K 2).mpr
    intro z
    obtain ⟨c,hc⟩ := he z
    exact ⟨1,c,by rw [pow_one,hc]⟩
  rintro ⟨E,_,_,he,hv⟩ x hx
  exact ground_sq_of_defined he ((hw.realizes_iff E).mp hv x hx)

end
end PhaseTwo.OrbitFieldGradedLocal
