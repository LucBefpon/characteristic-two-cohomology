import PhaseTwo.ManuscriptDegreesStandard
import CharTwo.RankMinor

/-! # A principal open on which a family of linear maps still gives a basis -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {H : ℤ → S → Prop} (L : Grading (algebraMap K S) H)
    {ι σ : Type} [Fintype ι] [Fintype σ] {v : ι → S} {ℓ : σ → S}

section
variable {V W : Type} [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup W] [Module K W]

theorem basis_open (e : Module.Basis σ K W) (b : Module.Basis ι K V)
    (m : ι → W →ₗ[K] V) {x : W} (h : ∀ i, m i x = b i) :
    ∃ f : MvPolynomial σ K, aeval (e.repr x) f = 1 ∧
    ∀ y : W, aeval (e.repr y) f ≠ (0 : K) → Submodule.span K (Set.range fun i => m i y) = ⊤ := by
  let M := Matrix.of (fun i j => ∑ k, C (b.coord i (m j (e k))) * X k)
  let A (y : W) := Matrix.of (fun i j => b.coord i (m j y))
  have ha (y : W) : aeval (e.repr y) M.det = (A y).det := by
    rw [AlgHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change aeval (e.repr y) (∑ k, C (b.coord i (m j (e k))) * X k) = b.coord i (m j y)
    conv_rhs => rw [←e.sum_repr y]
    rw [map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul,aeval_C,aeval_X,map_smul,map_smul,smul_eq_mul,mul_comm]
    rfl
  refine ⟨M.det,?_,?_⟩
  · rw [ha,show A x = 1 from ?_,Matrix.det_one]
    ext i j
    change b.repr (m j x) i = (1 : Matrix ι ι K) i j
    rw [h,Module.Basis.repr_self,Finsupp.single_apply,Matrix.one_apply,eq_comm]
    simp [eq_comm]
  intro y hy
  rw [ha] at hy
  let g : V →ₗ[K] ι → K := LinearMap.pi b.coord
  have hi : LinearIndependent K (fun i => m i y) :=
    LinearIndependent.of_comp g (Matrix.linearIndependent_cols_of_det_ne_zero hy)
  exact hi.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis b).symm
end

theorem of_finite [IsDomain S] [IsAlgClosed K] (h : Normalized (L.part 1) ℓ)
    (v : σ → S) (hv : ∀ i, v i ∈ L.part 1) (hf : (aeval (R := K) v).toRingHom.Finite) :
    Normalized (L.part 1) v := by
  have hs : StrictMono (PrimeSpectrum.comap (aeval (R := K) v).toRingHom) := by
    let := (aeval (R := K) v).toRingHom.toAlgebra
    let : Module.Finite (MvPolynomial σ K) S := hf
    let := Algebra.IsIntegral.of_finite (MvPolynomial σ K) S
    exact fun p q hpq => Ideal.IsIntegral.under_lt_under (R := MvPolynomial σ K)
      (I := p.asIdeal) (J := q.asIdeal) hpq
  have he := finite_embedding_dim (aeval (R := K) ℓ).toRingHom h.2.1 h.2.2
  have hd : ringKrullDim K = ↑(0 : ℕ) := by
    rw [Nat.cast_zero,←ringKrullDimZero_iff_ringKrullDim_eq_zero]
    infer_instance
  refine ⟨hv,Local.injective_of_dim hs ?_,hf⟩
  rw [he,Local.mvpoly_dim σ hd,add_zero]


end Generic

end
end PhaseTwo.ManuscriptDegrees
