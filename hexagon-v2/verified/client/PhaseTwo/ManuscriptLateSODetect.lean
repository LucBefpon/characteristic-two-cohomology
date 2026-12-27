import PhaseTwo.ManuscriptLateSOReference
import PhaseTwo.ManuscriptLateSOScheme

/-! # Corollary 12.4, detecting functions on the orthogonal rank locus -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite
variable [CharP K 2]

def sym (g : Sp.Mat n R) (r : ℕ) : Mat n R := g.val * Sp.origin n r R * g.val.transpose

def test [Algebra K R] (g : Sp.Mat n R) (r : ℕ) (alt : Bool) : Polys K n →ₐ[K] R :=
  evaluation K (pointP (sym g r)) (pointV (sym g r) alt)

theorem test_ordinary (g : Sp.Mat n K) (r : ℕ) (alt : Bool) :
    ∃ p : RankRing K n r →ₐ[K] K, p.comp (Minors.proj K n r) = evalMatrix (sym g r) ∧
      p.comp (Pf.principalMap K n r alt) = test g r alt := by
  have h : rankIdeal K n r ≤ RingHom.ker (evalMatrix (K := K) (sym g r)) := by
    rw [rank_test,Symplectic.value,variableMatrix_eval]
    exact Sp.origin_rank g r
  let p := Ideal.Quotient.liftₐ (rankIdeal K n r) (evalMatrix (K := K) (sym g r)) (fun _ ha => h ha)
  refine ⟨p,rfl,?_⟩
  have he : (Pf.ordinary K n r).map p = sym g r :=
    Matrix.ext fun i j => evalMatrix_X (K := K) _ i j
  rw [Pf.principalMap,Pf.eval_comp,Pf.point_map,Pf.vector_point_map,he]
  rfl

theorem detects [IsAlgClosed K] (f : Polys K n)
    (h : ∀ g : Sp.Mat n K, test g r alt f = 0) :
    f ∈ Pf.rankIdeal K n r alt := by
  rw [← Pf.principal_kernel]
  change Pf.principalMap K n r alt f = 0
  obtain ⟨b,hb⟩ := Ideal.Quotient.mkₐ_surjective K (rankIdeal K n r) (Pf.principalMap K n r alt f)
  obtain ⟨x,hx⟩ := Sp.realizes_matrix (Z := Sp.origin n r K) (gram_transpose _ _) (Sp.origin_square n r K)
  rw [← hb]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← Sp.orbit_kernel hx]
  apply (Sp.orbit_zero x b).mpr
  apply (Sp.group K n).separating_of_smooth (Sp.reductive K n).smooth
  intro g
  have he := Sp.orbitPull_test hx g
  rw [Sp.origin_map] at he
  let m := Sp.points K n K g
  obtain ⟨p,hp,ht⟩ := test_ordinary m r alt
  rw [map_zero,← AlgHom.comp_apply,he]
  change evalMatrix (sym m r) b = 0
  change Minors.proj K n r b = _ at hb
  rw [← hp,AlgHom.comp_apply,hb,← AlgHom.comp_apply,ht]
  exact h m

omit [CharP K 2] in
theorem test_map [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S)
    (g : Sp.Mat n R) (r : ℕ) (alt : Bool) :
    φ.comp (test g r alt) = test (Sp.Mat.map n φ.toRingHom g) r alt := by
  have he : (sym g r).map φ = sym (Sp.Mat.map n φ.toRingHom g) r := by
    change φ.toRingHom.mapMatrix (sym g r) = _
    rw [sym,map_mul,map_mul,Sp.origin_map,Sp.trans_map]; rfl
  rw [test,Pf.eval_comp,Pf.point_map,Pf.vector_point_map,he]; rfl

end
end PhaseTwo.ManuscriptLate.SO
