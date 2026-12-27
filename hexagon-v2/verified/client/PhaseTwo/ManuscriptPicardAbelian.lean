import PhaseTwo.ManuscriptPicardPerfect
import CharTwo.SymbolIntegralWeights
import CharTwo.VertexSchemeLattice

/-!
# Character separation on an abelian quotient

For a normal subgroup supplemented by a torus, each torus eigenfunction
fixed on right cosets is a scalar multiple of a character.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Projective CharTwo.Symbol
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {ρ : CharTwo.Symbol.Action K (G.Point K) V} {v : V} {D : Set V}
    {a : A} {p : ℕ}

variable {S : Subgroup (G.Point K)} [S.Normal] {r : ℕ} {T : G.Torus r}
    [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]

omit [Algebra.FiniteType K A] [IsDomain A] in
theorem coset_eigen (hT : T.τ.range ⊔ S = ⊤) (ha : Fixed S a)
    {i : Lattice r} (hi : a ∈ (T.weightData 0).eig G.regularL i) (x : G.Point K) :
    ∃ c : K, ∀ y : G.Point K, (x*y).eval a = c*y.eval a := by
  obtain ⟨t,ht,s,hs,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show x ∈ T.τ.range ⊔ S by rw [hT];trivial)
  refine ⟨T.χ i t⁻¹,fun y => ?_⟩
  have he : t*s*y = t*y*(y⁻¹*s*y) := by group
  have hs' : y⁻¹*s*y ∈ S := by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem (H := S) _ hs y⁻¹
  have hw : G.regularL t⁻¹ a = T.χ i t⁻¹ • a := hi _ (T.τ.range.inv_mem ht)
  rw [he,ha _ _ hs']
  simpa only [left,inv_inv,map_smul,smul_eq_mul] using congrArg y.eval hw

theorem fixed_eigen (hT : T.τ.range ⊔ S = ⊤) (ha : Fixed S a)
    {i : Lattice r} (hi : a ∈ (T.weightData 0).eig G.regularL i) {x : G.Point K}
    (hx : ∀ χ : G.NaturalCharacter, χ.hom K x = 1) :
    x.eval a = (1 : G.Point K).eval a := by
  let u := (1 : G.Point K).eval a
  by_cases hu : u = 0
  · obtain ⟨c,h⟩ := coset_eigen hT ha hi x
    simpa only [mul_one,show (1 : G.Point K).eval a = 0 from hu,mul_zero] using h 1
  have hs : G.separating := fun _ _ h => test_eq K (fun e => h ⟨e⟩)
  have hg : G.GroupLike (u⁻¹ • a) := by
    apply GroupLike.of_points hs
    · rw [map_smul,smul_eq_mul]
      exact inv_mul_cancel₀ hu
    intro g k
    obtain ⟨c,h⟩ := coset_eigen hT ha hi g
    have hg : g.eval a = c*u := by simpa only [mul_one] using h 1
    simp only [map_smul,smul_eq_mul,h k,hg]
    calc
      _ = (u⁻¹*u) * (u⁻¹*(c*k.eval a)) := by rw [inv_mul_cancel₀ hu,one_mul]
      _ = _ := by ring
  have v : x.eval (u⁻¹ • a) = 1 := congrArg Units.val (hx hg.functorial)
  rw [map_smul,smul_eq_mul] at v
  exact (inv_mul_eq_one₀ hu).mp v |>.symm

theorem fixed_characters (hT : T.τ.range ⊔ S = ⊤) (ha : Fixed S a) {x : G.Point K}
    (hx : ∀ χ : G.NaturalCharacter, χ.hom K x = 1) :
    x.eval a = (1 : G.Point K).eval a := by
  let d := T.torusSplit 0
  rw [←d.sum_proj a,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact fixed_eigen hT (ha.span (d.proj_mem (fun t _ => orbitSpan_stable G a t)
    (Vertex.orbit_mem G a) i)) (d.weight_proj i a) hx

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
