import EveSpinExact
import CharTwo.SymbolIndexCharts

/-! Align the coordinate system of SignedImage with the existing vector
flag. Use the actual integral change of chart of the same embedded torus. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open _root_.PhaseTwo.DerivedCover
open CharTwo.AffineGroup.Flag
open Direct (exponents)
variable [IsAlgClosed K] [Algebra.FiniteType K A] {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

private def cochange (e : CharTwo.Lattice n ≃ₗ[ℤ] CharTwo.Lattice m) :
    CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice n where
  toFun := dualMap e.toLinearMap
  invFun := dualMap e.symm.toLinearMap
  left_inv v := by
    funext i
    change pair (e.symm (unitVector i)) (dualMap e.toLinearMap v) = v i
    rw [dual_pair,LinearEquiv.coe_coe,e.apply_symm_apply,flip_pair,pair_unit]
  right_inv v := by
    funext i
    change pair (e (unitVector i)) (dualMap e.symm.toLinearMap v) = v i
    rw [dual_pair,LinearEquiv.coe_coe,e.symm_apply_apply,flip_pair,pair_unit]
  map_add' v z := funext fun i => pair_add _ _ _
  map_smul' t v := by
    funext i
    change pair (e (unitVector i)) (t • v) = t * pair (e (unitVector i)) v
    rw [flip_pair,smul_pair,flip_pair]

variable (M : Orthogonal.Vector d n alt)

/-- The original flag uses the opposite sign on each projected e column. -/
theorem vector_chart (E : Identification (vectorAxis M)) (k : Fin n) :
    J.rank = n ∧ ∃ c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n, weights c k = (fun i => -M.c.u i) ∧
      ∀ v i, exponents k (c v) i = -pair (M.c.u i) v := by
  let π₀ := projection M.red M.family
  have hn := M.c.size
  obtain ⟨T,hT,ht,_⟩ := marked_torus E k (fun _ => by omega)
  obtain ⟨B,C,hB,hC,hBC⟩ := T.opposite_pair (T.structureCriteria M.red hT) M.red
  let D := onTorus T hT hB hC hBC
  have ground (t) (i : Fin n) (b : Bool) :
      (toMatrix (π₀.point (T.τ t))).mulVec (slot K alt i b) =
        (if b then (Direct.multiplier k t i)⁻¹ else Direct.multiplier k t i).val •
          slot K alt i b := by
    have h := ht K t i b
    rw [T.splitMap_ground] at h
    exact h
  have same : T.τ.range = J.T.τ.range := by
    ext x
    exact (diagonal_iff (F := D) (vectorAxis M) M.red (fun t i b => ⟨_,ground t i b⟩) x).trans
      (diagonal_iff (F := J) (vectorAxis M) M.red (fun t i b => ⟨_,vector_ground M t i b⟩) x).symm
  let F := onTorus T hT J.positive J.negative (J.opposite.trans same.symm)
  obtain ⟨q⟩ := ChartChange.exists_of_subgroups (F := F) (E := J) M.red same rfl
  let e : CharTwo.Lattice n ≃ₗ[ℤ] J.P := q.e
  have hp (t) : J.T.τ t = T.τ (pullPoints K e.toLinearMap t) := q.pull t
  have hE (i : Fin n) : e (chart k i) = -M.c.u i := by
    by_contra hz
    obtain ⟨t,hu⟩ := Lattice.separate (K := K) hz
    have hh := vector_slots M t i false
    rw [hp] at hh
    have h := (ground _ i false).symm.trans hh
    apply hu
    rw [← LinearEquiv.coe_coe,← character_pull,chart_char]
    exact slot_scalar i false h
  let c := cochange e
  have hc (v : J.Y) (i : Fin n) : exponents k (c v) i = -pair (M.c.u i) v := by
    rw [← chart_pair]
    change pair (chart k i) (dualMap e.toLinearMap v) = _
    rw [dual_pair,LinearEquiv.coe_coe,hE,neg_pair]
  refine ⟨?_,c,?_,hc⟩
  · simpa only [Flag.Y,CharTwo.Lattice,Module.finrank_pi,Fintype.card_fin] using c.finrank_eq
  funext i j
  have he := (weights_pair c k i (unitVector j)).trans (hc _ i)
  rw [pair_unit,pair_unit] at he
  exact he

theorem vector_exponents {k : Fin n} {c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n}
    (hc : ∀ v i, exponents k (c v) i = -pair (M.c.u i) v)
    (S : Type) [CommRing S] [Algebra K S] (v : J.Y) (z : Sˣ) (i : Fin n) (b : Bool) :
    (toMatrix ((projection M.red M.family).point (J.T.splitMap.hom S (fun j => z ^ v j)))).mulVec
      (slot S alt i b) =
      (if b then (z ^ exponents k (c v) i)⁻¹ else z ^ exponents k (c v) i).val •
        slot S alt i b := by
  rw [vector_slot,eval_cochar,hc]
  cases b <;> simp [Orthogonal.Chain.weight,neg_pair,zpow_neg]

#print axioms vector_chart
#print axioms vector_exponents
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
