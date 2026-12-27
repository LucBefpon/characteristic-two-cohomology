import PhaseTwo.ManuscriptEarlySpecialGeneration

/-! # Polynomial paths over the geometric field -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open Polynomial
variable {L : Type} [Field L]

theorem map_transvection {R S : Type} [CommRing R] [CommRing S]
    (p : R →+* S) {i j : I n} (h : i ≠ j) (z : R) :
    Matrix.SpecialLinearGroup.map p (Matrix.SpecialLinearGroup.transvection h z) =
      Matrix.SpecialLinearGroup.transvection h (p z) := by
  apply Matrix.SpecialLinearGroup.ext
  intro u v
  change p (((1 : Matrix (I n) (I n) R) + Matrix.single i j z) u v) = _
  simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply, Matrix.one_apply]
  split <;> simp

variable (K) [Algebra K L]

def atScalar (t : L) : L[X] →ₐ[K] L := (aeval t : L[X] →ₐ[L] L).restrictScalars K

theorem atScalar_apply (t : L) (p : L[X]) : atScalar K t p = eval t p :=
  congrFun (coe_aeval_eq_eval t) p

variable (n : ℕ)

theorem path [NeZero n] (x : Mat n L) :
    ∃ p : Mat n L[X], (matrices K n).map (atScalar K (0 : L)) p = 1 ∧
      (matrices K n).map (atScalar K (1 : L)) p = x := by
  induction x using transvection_induction with
  | htransvec i j hij c =>
    refine ⟨Matrix.SpecialLinearGroup.transvection hij (X * C c), ?_, ?_⟩
    · change Matrix.SpecialLinearGroup.map (atScalar K (0 : L)).toRingHom _ = (1 : Mat n L)
      rw [map_transvection, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, atScalar_apply,
        eval_mul, eval_X, zero_mul, Matrix.SpecialLinearGroup.transvection_coeff_zero]
    · change Matrix.SpecialLinearGroup.map (atScalar K (1 : L)).toRingHom _ = _
      rw [map_transvection, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, atScalar_apply,
        eval_mul, eval_X, one_mul, eval_C]
      rfl
  | hmul x y hx hy =>
    obtain ⟨p, hp, hx⟩ := hx
    obtain ⟨q, hq, hy⟩ := hy
    refine ⟨p * q, ?_, ?_⟩
    · exact (map_mul ((matrices K n).map (atScalar K (0 : L))) p q).trans
        ((congrArg₂ (· * ·) hp hq).trans (one_mul _))
    exact (map_mul ((matrices K n).map (atScalar K (1 : L))) p q).trans (congrArg₂ (· * ·) hx hy)

theorem path_regular {f : (matrices K n).obj L → L} (hf : (matrices K n).Regular f)
    (p : (matrices K n).obj L[X]) :
    ∃ q : L[X], ∀ t : L, f ((matrices K n).map (atScalar K t) p) = q.eval t := by
  obtain ⟨n, z, c, h⟩ := hf
  refine ⟨∑ i, C (c i) * (z i).app L[X] p, fun t => ?_⟩
  rw [h, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_mul, eval_C, (z i).natural, atScalar_apply]

theorem connected [NeZero n] [Infinite L] :
    (matrices K n).Connected (Set.univ : Set ((matrices K n).obj L)) := by
  let F := matrices K n
  have side (U V : Set (F.obj L)) (hU : F.Closed U) (hV : F.Closed V)
      (cover : Set.univ ⊆ U ∪ V) (ho : (1 : F.obj L) ∉ V) : Set.univ ⊆ U := by
    intro x _
    by_contra hn
    obtain ⟨f, hf, hfx, hfu⟩ := hU x hn
    obtain ⟨g, hg, hgo, hgv⟩ := hV 1 ho
    obtain ⟨p, hp, hx⟩ := path K n (L := L) x
    obtain ⟨r, hr⟩ := path_regular K n hf p
    obtain ⟨s, hs⟩ := path_regular K n hg p
    have hz : r * s = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul, eval_zero, ← hr, ← hs]
      rcases cover (Set.mem_univ ((matrices K n).map (atScalar K t) p)) with h | h
      · rw [hfu _ h, zero_mul]
      rw [hgv _ h, mul_zero]
    rcases mul_eq_zero.mp hz with h | h
    · exact hfx (by rw [← hx, hr, h, eval_zero])
    exact hgo (by rw [← hp, hs, h, eval_zero])
  refine ⟨⟨1, Set.mem_univ _⟩, fun U V hU hV cover disj => ?_⟩
  by_cases h : (1 : F.obj L) ∈ V
  · right
    apply side V U hV hU (by rw [Set.union_comm]; exact cover)
    intro h'
    have he : (1 : F.obj L) ∈ Set.univ ∩ U ∩ V := ⟨⟨Set.mem_univ _, h'⟩, h⟩
    exact Set.notMem_empty _ (disj ▸ he)
  exact Or.inl (side U V hU hV cover h)

end
end PhaseTwo.Manuscript.Special
