import PhaseTwo.DerivedCoverGeneration

/-!
# The abstract group over the derived subgroup and its scalar torus
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

namespace Principal
variable (q : Principal d)

def reciprocal (i : Node d) : (Node d → Kˣ) →* Kˣ where
  toFun z := (z i)⁻¹
  map_one' := inv_one
  map_mul' z t := mul_inv (z i) (t i)

variable [IsAlgClosed K]

theorem scalar_condition (z : Node d → Kˣ) (i : Node d) :
    G.rightPull (scTorusMap d K z) (q.P.f i) = ((reciprocal i z : K)^q.P.n) • q.P.f i := by
  rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground]
  change G.regularR (F.T.τ (corootProduct d K z)) (q.P.f i) = _
  rw [(q.minor i).torus,character_neg,q.torus,← inv_pow,Units.val_pow_eq_pow_val]
  rfl

variable [IsDomain A] [IsIntegrallyClosed A]

def fullT : (Node d → Kˣ) →* Lift q.P := Lift.scalarMap (scTorusMap d K) reciprocal q.scalar_condition

def X : Subgroup (Lift q.P) := Subgroup.normalClosure (Set.range q.fullT)

def torusX : (Node d → Kˣ) →* q.X :=
  q.fullT.codRestrict q.X (fun z => Subgroup.subset_normalClosure ⟨z,rfl⟩)

theorem nofinite : NoFiniteImage q.X := normal_torus_no_finite q.fullT

def toG : q.X →* G.Point K := (Lift.proj q.P).comp q.X.subtype

theorem torus_mul (z : Node d → Kˣ) (p : Lift q.P) (i : Node d) :
    (q.fullT z * p).u i =
      ((reciprocal i z : K) * ↑(((reciprocal i z)^q.P.n)⁻¹)) • G.rightPull (scTorusMap d K z) (p.u i) := by
  apply mul_left_cancel₀ (Minor.right_ne (q.fullT z).g (q.P.nonzero i))
  rw [Lift.mul_u]
  change ((z i)⁻¹ : Kˣ).val • q.P.f i * G.rightPull (scTorusMap d K z) (p.u i) =
    G.rightPull (scTorusMap d K z) (q.P.f i) * _
  rw [q.scalar_condition,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← mul_smul,
    mul_left_comm,← Units.val_pow_eq_pow_val,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
  rfl


variable [CharP K 2] [Algebra.FiniteType K A]

theorem range_toG (red : G.Reductive) :
    q.toG.range = _root_.commutator (G.Point K) := by
  rw [toG,MonoidHom.range_comp,Subgroup.range_subtype,X,
    Subgroup.map_normalClosure _ _ (Lift.proj_surj q.P),← Set.range_comp]
  exact sc_normal red d

theorem projection (red : G.Reductive) :
    ∃ π : q.X →* (Hull.scheme (_root_.commutator (G.Point K))).Point K,
      Function.Surjective π ∧ ∀ x, (Hull.incl (_root_.commutator (G.Point K))).point (π x) = x.val.g := by
  let U := _root_.commutator (G.Point K)
  let e := (Hull.incl U).point (R := K)
  have he : q.toG.range = e.range := (q.range_toG red).trans (derived_range red).symm
  have hi : Function.Injective e := Hull.point_inj U
  have h (x : q.X) : q.toG x ∈ e.range := by rw [← he]; exact ⟨x,rfl⟩
  choose f hf using fun x => MonoidHom.mem_range.mp (h x)
  let π : q.X →* (Hull.scheme U).Point K :=
    { toFun := f
      map_one' := hi (by rw [hf,map_one,map_one])
      map_mul' := fun x y => hi (by rw [hf,map_mul,map_mul,hf,hf]) }
  refine ⟨π,?_,hf⟩
  intro y
  obtain ⟨x,hx⟩ := (show e y ∈ q.toG.range by rw [he]; exact ⟨y,rfl⟩)
  exact ⟨x,hi ((hf x).trans hx)⟩

end Principal
end
end PhaseTwo.DerivedCover

