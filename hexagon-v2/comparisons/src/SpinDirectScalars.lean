import SpinDirectGraph

/-!
# Detection over the dual numbers and descent to every scalar
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford CharTwo.OrbitOpen
attribute [local instance] special_finite tensor_finiteType
variable [CharP K 2] [IsAlgClosed K]


omit [CharP K 2] [IsAlgClosed K] in
theorem faithful_specialize {r : R} (hr : r^2 = 0) (hne : r ≠ 0) :
    Function.Injective (specialize K r hr) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b h
  rw [dual_expand b] at h
  rw [map_add,map_mul,specialize_epsilon,AlgHom.commutes,AlgHom.commutes] at h
  have he (c : K) (e : r * algebraMap K R c = 0) : c = 0 := by
    rw [mul_comm,← Algebra.smul_def] at e
    exact (smul_eq_zero.mp e).resolve_right hne
  have e := congrArg (r * ·) h
  rw [mul_add,← mul_assoc,← sq,hr,zero_mul,add_zero,mul_zero] at e
  have h₀ := he _ e
  rw [h₀,map_zero,zero_add] at h
  conv => lhs; rw [dual_expand b]
  rw [h₀,he _ h,map_zero,mul_zero,add_zero]

omit [CharP K 2] [IsAlgClosed K] in
theorem scalar_realizes {r : R} (hr : r^2 = 1) :
    Realizes (r • (1 : Mat n R)) (1 : End n alt R) := by
  have h := scalar_norm (Realizes.one (n := n) (alt := alt)) r
  rw [hr,one_smul,map_smul,rev_one] at h
  exact ⟨by rw [map_smul,rev_one];exact h,by rw [map_smul,rev_one];exact h,
    Realizes.one.acts.scalar⟩

/-- Descent through an injection uses that the graph is cut out by equations. -/
theorem descend_scalar (u : R →ₐ[K] S) (hu : Function.Injective u) {r : R} (hr : r^2 = 1)
    (x : (group K n alt).Point S) (hx : (π K n alt).point x = 1)
    (hx' : (linear K n alt).rep S x = u r • (1 : Mat n S)) :
    ∃ y : (group K n alt).Point R, (π K n alt).point y = 1 ∧
      (linear K n alt).rep R y = r • (1 : Mat n R) := by
  let H := special K n alt
  let L := spinorGL K n
  let f := Graph.both (Hom.id H)
  obtain ⟨z,hz⟩ := value_exists (K := K) (scalar_realizes (n := n) (alt := alt) hr)
  let w : (prodGroup H L).Point R := ((prodCoordinates H L).points R).symm (1,z)
  have e := ((prodCoordinates H L).points R).apply_symm_apply (1,z)
  have e₁ : (fstHom H L).point w = 1 := congrArg Prod.fst e
  have e₂ : (sndHom H L).point w = z := congrArg Prod.snd e
  have hw : Point.extend u w = (Hull.incl f.range).point x := by
    apply Product.point_ext H L
    · rw [CoverCommutator.extend_point,e₁,map_one]
      exact hx.symm
    rw [CoverCommutator.extend_point,e₂]
    apply value_injective
    rw [value_extend,hz]
    exact (scalar_map u.toRingHom r).trans hx'.symm
  have hin : InSubgroup f.range w := by
    have h := (Hull.points f.range _).mp (show Point.extend u w ∈
      ((Hull.incl f.range).point (R := S)).range from ⟨x,hw.symm⟩)
    intro b hb
    apply hu
    rw [map_zero]
    exact h b hb
  obtain ⟨y,hy⟩ := (Hull.points f.range _).mpr hin
  exact ⟨y,(congrArg (fstHom H L).point hy).trans e₁,
    (congrArg (fun a => value ((sndHom H L).point a)) hy).trans
      ((congrArg value e₂).trans hz)⟩

theorem universal_scalar (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (hn : 0 < n)
    (he : alt = true → 2 ≤ n) :
    ∃ x : (group K n alt).Point (DualRing K), (π K n alt).point x = 1 ∧
      (linear K n alt).rep _ x = unitJet K • (1 : Mat n (DualRing K)) := by
  obtain ⟨T,_,_,r,hr,hne,x,hx,hx'⟩ := detected K hn he
  apply descend_scalar (specialize K (r-1) (deviation K hr))
    (faithful_specialize _ (sub_ne_zero.mpr hne)) (unitJet_sq K) x hx
  rw [unitJet,map_add,map_one,specialize_epsilon,add_comm,sub_add_cancel,hx']

#print axioms universal_scalar

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
