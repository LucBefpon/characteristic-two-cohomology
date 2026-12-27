import PhaseTwo.ManuscriptLateSpPaths

/-! # Proposition 12.1, geometric connectedness of the symplectic groups

Restrict the separating regular functions of two closed subsets to the
polynomial paths. Their product cannot vanish identically when the
endpoints are separated.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Polynomial
variable {L : Type} [Field L] [Algebra K L]

def specialize (K : Type) [Field K] [Algebra K L] (s : L) : L[X] →ₐ[K] L :=
  (aeval s : L[X] →ₐ[L] L).restrictScalars K

theorem specialize_apply (s : L) (p : L[X]) : specialize K s p = eval s p :=
  congrFun (coe_aeval_eq_eval s) p

theorem path_regular {f : (group K n).Point L → L} (hf : (group K n).Regular f)
    (p : (group K n).Point L[X]) :
    ∃ q : L[X], ∀ t : L, f (Point.extend (specialize K t) p) = q.eval t := by
  obtain ⟨m,z,c,h⟩ := hf
  refine ⟨∑ i, C (c i) * p.eval (z i),fun t => ?_⟩
  rw [h,eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    change _ * specialize K t (p.eval _) = _
    rw [eval_mul,eval_C,specialize_apply]

theorem path [CharP L 2] (x : (group K n).Point L) :
    ∃ p : (group K n).Point L[X], Point.extend (specialize K (0 : L)) p = 1 ∧
      Point.extend (specialize K 1) p = x := by
  obtain ⟨q,hq,hx⟩ := joined (points K n L x)
  let p := (points K n L[X]).symm q
  have he (s : L) : points K n L (Point.extend (specialize K s) p) = Mat.map n (evalRingHom s) q := by
    have h : q = points K n L[X] p := ((points K n _).apply_symm_apply _).symm
    rw [h]
    exact Subtype.ext (Matrix.ext fun i j => specialize_apply (K := K) s (p.eval (entry K n i j)))
  refine ⟨p,(points K n L).injective ?_,(points K n L).injective ?_⟩
  · rw [he,hq,map_one]
  rw [he,hx]

theorem connected (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    (group K n).GeometricallyConnected := by
  intro L _ _ _
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let G := group K n
  have side (U V : Set (G.Point L)) (hU : G.Closed U) (hV : G.Closed V)
      (cover : Set.univ ⊆ U ∪ V) (ho : (1 : G.Point L) ∉ V) : Set.univ ⊆ U := by
    intro x _
    by_contra hn
    obtain ⟨f,hf,hfx,hfu⟩ := hU x hn
    obtain ⟨g,hg,hgo,hgv⟩ := hV 1 ho
    obtain ⟨p,hp,hx⟩ := path x
    obtain ⟨r,hr⟩ := path_regular hf p
    obtain ⟨s,hs⟩ := path_regular hg p
    have hz : r*s = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul,eval_zero,←hr,←hs]
      rcases cover (Set.mem_univ (Point.extend (specialize K t) p)) with h|h
      · rw [hfu _ h,zero_mul]
      rw [hgv _ h,mul_zero]
    rcases mul_eq_zero.mp hz with h|h
    · exact hfx (by rw [←hx,hr,h,eval_zero])
    exact hgo (by rw [←hp,hs,h,eval_zero])
  refine ⟨⟨1,Set.mem_univ _⟩,fun U V hU hV cover disj => ?_⟩
  by_cases h : (1 : G.Point L) ∈ V
  · right
    apply side V U hV hU (by rw [Set.union_comm]; exact cover)
    intro h'
    have he : (1 : G.Point L) ∈ Set.univ ∩ U ∩ V := ⟨⟨Set.mem_univ _,h'⟩,h⟩
    exact Set.notMem_empty _ (disj ▸ he)
  exact Or.inl (side U V hU hV cover h)

end
end PhaseTwo.ManuscriptLate.Sp
