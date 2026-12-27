import PhaseTwo.ManuscriptEmbeddingChartBound

/-!
# Separating coefficient products without increasing the degree bound
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {J : Type} [Field J] [Algebra K J] (f : Polynomial E →ₐ[K] J)
    (M : Submodule K E)

def Gaussian (L : Submodule K E) : Prop :=
  ∀ p q : Polynomial E, (∀ n, (p*q).coeff n ∈ L) → ∀ i j, p.coeff i * q.coeff j ∈ L

theorem gaussian_linear (U : Subalgebra K J) [IsFractionRing U J] [IsNoetherianRing U]
    [IsIntegrallyClosed U] : Gaussian (linearPart f U) := by
  intro p q h i j
  let u : E →ₐ[K] J := f.comp Polynomial.CAlgHom
  let c := f Polynomial.X
  have hs (x : E) : sectionMap f x = c * u x := rfl
  have hi (n : ℕ) : (Polynomial.C c * p.map u * q.map u).coeff n ∈ U := by
    rw [mul_assoc,←Polynomial.map_mul,Polynomial.coeff_C_mul,Polynomial.coeff_map]
    exact h n
  have he := gauss hi i j
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_map,Polynomial.coeff_map,mul_assoc] at he
  change sectionMap f (p.coeff i * q.coeff j) ∈ U
  rw [hs,map_mul]
  exact he

variable [IsAlgClosed K] [CharP K 2]
    {T : Subalgebra K E} [IsFractionRing T E]

theorem gaussian_cone (hf : Function.Injective f) (hs : ∀ z, ∃ p q, z = f p / f q)
    (hM : M.FG) (h1 : (1 : E) ∈ M) (hg : T ≤ Algebra.adjoin K (M : Set E)) :
    ∃ L : Submodule K E, L.FG ∧ M ≤ L ∧ Gaussian L := by
  let := cone_field f M hf hs h1 hg
  let := cone_finite f M hM
  obtain ⟨U,_,_,_,hu,a,ha,hc⟩ := normalization (cone f M)
  exact ⟨linearPart f U,bound f M hf hM U ha hc,fun _ hx => hu (cone_mem f M hx),
    gaussian_linear f U⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
