import TFBridgeRankOne

/-! # A maximal torus for the direct spin group, with no spare-index assumption -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup
open Clifford Direct
open _root_.PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (tuple)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing R] [Algebra K R]
    {n : ℕ} {alt : Bool}
attribute [local instance] Direct.finite

/-- A matrix commuting with the rank-one chart has no off-diagonal entries.
The diagonal parameters of the given Clifford realizer then put it in the chart. -/
theorem rank_one_central (k : Fin 1) (x : (group K 1 false).Point K)
    (h : ∀ t, (rank_one K k).hom K t * x = x * (rank_one K k).hom K t) :
    x ∈ ((rank_one K k).hom K).range := by
  let P := (linear K 1 false).rep K x
  let d := fun b => P b b
  have e : P = Matrix.diagonal d := by
    ext b c
    rw [Matrix.diagonal_apply]
    split
    · next hbc => subst c; rfl
    next hbc =>
      obtain ⟨t,ht⟩ := distinct_weights (K := K) k hbc
      have eq := congrArg ((linear K 1 false).rep K) (h t)
      rw [map_mul,map_mul,rank_one_diag,diagMap_eq] at eq
      have z := congrArg (fun N : Mat 1 K => N b c) eq
      rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm ((linear K 1 false).rep K x b c)] at z
      exact (mul_eq_zero.mp (show ((weight k t b).val - (weight k t c).val) * P b c = 0
        by rw [sub_mul,sub_eq_zero]; exact z)).resolve_left (sub_ne_zero.mpr ht)
  have hx : Realizes (Matrix.diagonal d) (toMatrix ((π K 1 false).point x)) :=
    e ▸ (linear K 1 false).realizes x
  obtain ⟨t,ht⟩ := diagonal_parameters k hx
  refine ⟨t,Direct.faithful ?_⟩
  rw [rank_one_diag,diagMap_eq]
  exact (congrArg Matrix.diagonal (funext ht)).symm.trans e.symm

theorem rank_one_torus (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (k : Fin 1) :
    ∃ T : (group K 1 false).Torus 1, T.Maximal ∧ T.splitMap = rank_one K k := by
  let f := rank_one K k
  let m := linear K 1 false
  let o := allOnes 1
  have hc : Subgroup.centralizer ((f.hom K).range : Set ((group K 1 false).Point K)) =
      (f.hom K).range := by
    apply le_antisymm
    · intro x hx
      exact rank_one_central k x (fun t => Subgroup.mem_centralizer_iff.mp hx _ ⟨t,rfl⟩)
    rintro _ ⟨t,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨s,rfl⟩
    rw [← map_mul,← map_mul,mul_comm]
  have read (i : Fin 1) : ∃ a : Direct.ring K 1 false, ∀ t, (f.hom K t).eval a = (t i : K) := by
    refine ⟨m.rep _ (group K 1 false).generic o o,fun t => ?_⟩
    have h := (linear K 1 false).at_point ((rank_one K k).hom K t)
    rw [rank_one_diag,diagMap_eq] at h
    have e := congrArg (fun P : Mat 1 K => P o o) h
    rw [Matrix.diagonal_apply_eq,show o = allOnes 1 from rfl,weight_top] at e
    rw [Subsingleton.elim i k]
    exact e
  let T : (group K 1 false).Torus 1 := {
    τ := f.hom K
    regular := f.regular
    coordinates := read
    closed := hc ▸ Hull.centralizer_closed ((f.hom K).range : Set ((group K 1 false).Point K)) }
  refine ⟨T,?_,SplitMap.ext fun t => DFunLike.congr_fun T.splitMap_ground t⟩
  intro j U h
  apply le_antisymm _ h
  rintro _ ⟨s,rfl⟩
  apply rank_one_central
  intro t
  obtain ⟨v,hv⟩ := h (show (rank_one K k).hom K t ∈ T.τ.range from ⟨t,rfl⟩)
  change U.τ v = (rank_one K k).hom K t at hv
  rw [← hv,← map_mul,← map_mul,mul_comm]

/-- The formula specifies a maximal torus on the original direct group. -/
theorem direct_torus (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (k : Fin n) (he : alt = true → 2 ≤ n) :
    ∃ T : (group K n alt).Torus n, T.Maximal ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin n → Sˣ),
        (linear K n alt).rep S (T.splitMap.hom S t) = diagMap k S t := by
  by_cases hn : n = 1
  · have ha : alt = false := Bool.eq_false_iff.mpr (by intro e; have := he e; omega)
    subst alt n
    obtain ⟨T,hT,ht⟩ := rank_one_torus K k
    exact ⟨T,hT,fun S _ _ t => by rw [ht,rank_one_diag]⟩
  obtain ⟨l,hl⟩ : ∃ l : Fin n, k ≠ l := by
    by_cases e : k.val = 0
    · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val h; simp [e] at this⟩
    exact ⟨⟨0,by omega⟩,fun h => e (congrArg Fin.val h)⟩
  have ht := Direct.torus_test (K := K) (alt := alt) hl
  have eq : ht.torus.splitMap = Direct.torus alt K hl :=
    SplitMap.ext fun t => DFunLike.congr_fun ht.torus.splitMap_ground t
  exact ⟨ht.torus,ht.maximal,fun S _ _ t => by rw [eq]; exact torus_diag alt K hl t⟩

variable {k : Fin n} {T : (group K n alt).Torus n}
    (ht : ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin n → Sˣ),
      (linear K n alt).rep S (T.splitMap.hom S t) = diagMap k S t)
include ht

theorem agrees {l : Fin n} (h : k ≠ l) : T.splitMap = Direct.torus alt K h := by
  apply SplitMap.ext
  intro t
  apply Direct.faithful
  rw [ht,torus_diag,diagMap_eq]

theorem diagonal_action (t : Fin n → Rˣ) (i : Fin n) (b : Bool) :
    (toMatrix ((π K n alt).point (T.splitMap.hom R t))).mulVec (slot R alt i b) =
      (if b then (multiplier k t i)⁻¹ else multiplier k t i).val • slot R alt i b := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  have h := (linear K n alt).realizes (T.splitMap.hom R t)
  rw [ht,diagMap_eq] at h
  exact scaled_slot h i b

theorem diagonal_mark (hn : 0 < n) (he : alt = true → 2 ≤ n)
    (u : Rˣ) (hu : u.val^2 = 1) :
    T.splitMap.hom R (tuple k u) = (axis K hn he).point u.val hu := by
  have e : u⁻¹ = u := inv_eq_of_mul_eq_one_right (Units.ext (show u.val*u.val = 1 by rwa [← sq]))
  apply Direct.faithful
  rw [ht,diagMap_eq,show (linear K n alt).rep R ((axis K hn he).point u.val hu) = u.val • 1
    from (scalar_lift K hn he hu).choose_spec.2]
  ext x y
  simp [Matrix.diagonal_apply,Matrix.one_apply,unit_weight,e,mul_ite]

#print axioms rank_one_central
#print axioms rank_one_torus
#print axioms direct_torus
#print axioms agrees
#print axioms diagonal_action
#print axioms diagonal_mark
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
