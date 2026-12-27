import PhaseTwo.ManuscriptEarlyLongBlocks

/-! # Derivatives of the affine block, numerator and denominator -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype J] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

variable {R ι : Type} [CommRing R] [Algebra K R] {x : R →ₐ[K] K}
    {v : ι → tangentSpace x} {z : (R →ₐ[K] K) → W} {dz : ι → W}

theorem deriv_ad {a b : (R →ₐ[K] K) → G.lie} {da db : ι → G.lie}
    (ha : DAt v a da) (hb : DAt v b db) :
    DAt v (fun t => G.model.ad (a t) (b t))
      (fun i => G.model.ad (a x) (db i) + G.model.ad (da i) (b x)) := by
  let := G.finite_lie
  let k := squarePair G + (squarePair G).flip
  have he (a b : G.lie) : k a b = G.model.ad a b := squarePair_symm G a b
  refine (ha.bilin hb k).congr (fun _ => he _ _) (fun i => ?_)
  rw [he,he]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem deriv_lower (B : Block G W) (hz : DAt v z dz) :
    DAt v (fun t => B.L (z t)) (fun i => B.lower (dz i)) :=
  ((DAt.const v B.F).add (hz.lin B.lower)).congr (fun _ => rfl) (fun _ => zero_add _)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem deriv_upper (B : Block G W) (hz : DAt v z dz) :
    DAt v (fun t => B.U (z t)) (fun i => B.upper (dz i)) :=
  ((DAt.const v B.E).add (hz.lin B.upper)).congr (fun _ => rfl) (fun _ => zero_add _)

theorem deriv_num (B : Block G W) (m : W →ₗ[K] G.lie) (hz : DAt v z dz) :
    DAt v (fun t => B.num m (z t)) (fun i => B.b (dz i) +
      B.γ (G.model.ad (m (z x)) (m (dz i)))) :=
  (hz.lin B.b).add ((hz.lin m).rsq.lin B.γ)

theorem deriv_den (B : Block G W) (hz : DAt v z dz) :
    DAt v (fun t => B.den (z t))
      (fun i => B.readH (G.model.ad (B.L (z x)) (B.upper (dz i)) +
        G.model.ad (B.lower (dz i)) (B.U (z x)))) := by
  have h := deriv_ad (deriv_lower B hz) (deriv_upper B hz)
  refine ((DAt.const v (1 : K)).add ((h.sub (DAt.const v B.H)).lin B.readH)).congr
    (fun _ => rfl) (fun i => ?_)
  rw [zero_add,sub_zero]

omit [CharP K 2] [Fintype I] in
theorem deriv_prod {p : I → (R →ₐ[K] K) → K} {dp : I → ι → K}
    (h : ∀ i, DAt v (p i) (dp i)) (S : Finset I) :
    ∃ d, DAt v (fun t => ∏ i ∈ S, p i t) d ∧
      (∀ j, (∀ i, dp i j = 0) → d j = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨_,DAt.const v (1 : K),fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨d,hd,he⟩ := ih
    simp only [Finset.prod_insert hi]
    refine ⟨_,(h i).smul hd,fun j hj => ?_⟩
    rw [he j hj,hj,smul_zero,zero_smul,add_zero]

end
end PhaseTwo.Manuscript.Long
