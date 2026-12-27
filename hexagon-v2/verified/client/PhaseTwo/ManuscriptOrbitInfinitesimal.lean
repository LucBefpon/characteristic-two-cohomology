import CharTwo.SymbolCoordinates
import CharTwo.GeoCongruence
import CharTwo.VertexOrbitStabilizer
import CharTwo.BarStabilizerLift
import CharTwo.VertexSmooth

/-!
# Infinitesimal subgroups for the Borel maps in Proposition 8.7

We keep the ideal of each subgroup. A tangent vector vanishes on the
ideal before reduction. An arbitrary scalar with square zero therefore
gives a point in the same subgroup.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.Geometric CharTwo.Stabilizer
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}
    {U V W : G.SubgroupEquations} {v : G.lie} {x : G.Point R}

def inter (U V : G.SubgroupEquations) : G.SubgroupEquations where
  ideal := U.ideal ⊔ V.ideal
  points R _ _ := U.points R ⊓ V.points R
  test R _ _ x := by rw [Subgroup.mem_inf,U.test,V.test,sup_le_iff]

def closed (H : Subgroup (G.Point K)) : G.SubgroupEquations where
  ideal := Hull.ideal H
  points R _ _ := ((Hull.incl H).point (R := R)).range
  test _ _ _ _ := Hull.points _ _

def tangent (U : G.SubgroupEquations) : Submodule K G.lie where
  carrier := {v | ∀ a ∈ U.ideal, v.val.lin a = 0}
  zero_mem' := fun a _ => by change (0 : Module.Dual K A) a = 0; rfl
  add_mem' := fun {v w} hv hw a ha => by
    change v.val.lin a + w.val.lin a = 0
    rw [hv a ha,hw a ha,zero_add]
  smul_mem' := fun c v hv a ha => by
    change c • v.val.lin a = 0
    rw [hv a ha,smul_zero]

theorem tangent_closed (H : Subgroup (G.Point K)) :
    tangent (closed H) = subgroupLie H := by
  ext v
  exact Iff.rfl

theorem tangent_inter (U V : G.SubgroupEquations) :
    tangent (inter U V) = tangent U ⊓ tangent V := by
  ext v
  constructor
  · intro hv
    exact ⟨fun a ha => hv a (Submodule.mem_sup_left ha),
      fun a ha => hv a (Submodule.mem_sup_right ha)⟩
  rintro ⟨hu,hv⟩ a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add,hu b hb,hv c hc,zero_add]

theorem tangent_le (h : U.ideal ≤ V.ideal) : tangent V ≤ tangent U :=
  fun _ hv a ha => hv a (h ha)

theorem points_le (h : U.ideal ≤ V.ideal) : V.points R ≤ U.points R :=
  fun x hx => (U.test R x).mpr (h.trans ((V.test R x).mp hx))

theorem linear_point (hv : v ∈ tangent U) {c : R} (hc : c^2 = 0) :
    ∃ z ∈ U.points R, ∀ a : A, z.eval a - (1 : G.Point R).eval a = v.val.lin a • c := by
  let f := algebraMap K R
  let p : A →ₐ[K] R := {
    toFun a := f (G.ε a) + f (v.val.lin a) * c
    map_zero' := by simp only [map_zero,zero_mul,add_zero]
    map_one' := by rw [map_one,map_one,((mem_lie _).mp v.property).one,map_zero,zero_mul,add_zero]
    map_add' a b := by
      simp only [map_add,add_mul]
      ring
    map_mul' a b := by
      simp only [v.property a b,map_mul,map_add]
      linear_combination -f (v.val.lin a) * f (v.val.lin b) * hc
    commutes' k := by
      rw [AlgHom.commutes,Algebra.algebraMap_self_apply,
        Algebra.algebraMap_eq_smul_one (A := A),map_smul,((mem_lie _).mp v.property).one,
        smul_zero,map_zero,zero_mul,add_zero] }
  refine ⟨⟨p⟩,(U.test _ _).mpr ?_,?_⟩
  · intro a ha
    change f (G.ε a) + f (v.val.lin a) * c = 0
    rw [U.counit _ ha,hv a ha,map_zero,zero_mul,add_zero]
  intro a
  change f (G.ε a) + f (v.val.lin a) * c - f (G.ε a) = _
  rw [add_sub_cancel_left,Algebra.smul_def]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem coordinates (D : Submodule K G.lie) :
    ∃ (n : ℕ) (u : Fin n → G.lie) (f : Fin n → A),
      (∀ i, u i ∈ D) ∧
      ∀ v ∈ D, ∀ a : A, v.val.lin a = ∑ i, v.val.lin (f i) * (u i).val.lin a := by
  let := G.finite_lie
  let b := Module.finBasis K D
  have h (i) : ∃ a : A, ∀ v : D, v.val.val.lin a = b.repr v i := by
    obtain ⟨g,hg⟩ := (b.coord i).exists_extend
    obtain ⟨a,rfl⟩ := G.jetCovector_surjective g
    exact ⟨a,fun v => DFunLike.congr_fun hg v⟩
  choose f hf using h
  refine ⟨_,fun i => (b i).val,f,fun i => (b i).property,?_⟩
  intro v hv a
  let x : D := ⟨v,hv⟩
  have he := congrArg ((G.jetCovector a).comp D.subtype) (b.sum_repr x).symm
  rw [map_sum] at he
  refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,smul_eq_mul,← hf]
  rfl

end PhaseTwo.ManuscriptOrbit
