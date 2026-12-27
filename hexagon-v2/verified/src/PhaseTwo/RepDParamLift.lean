import PhaseTwo.RepDCommLift

/-!
# Polynomial lifts of a root parameter

Choose a toral element of the derived subgroup acting on the parameter
with nontrivial eigenvalue. A commutator recovers the parameter, after
rescaling by the inverse of this eigenvalue minus one.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Derived
open scoped commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 225000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} {Y : AffineGroup K B}
    {ρ : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))}

open Polynomial

variable [IsAlgClosed K]

theorem parameter_curve (u : F.Parameter a) (ha : a ≠ 0) :
    ∃ v : (Hull.scheme (_root_.commutator (G.Point K))).Point K[X],
      ∀ t : K, (Hull.incl _).point (Point.extend (aeval t) v) = u.u t := by
  choose p hp using u.regular
  let f : A →ₐ[K] K[X] :=
    { toFun := p
      map_zero' := Polynomial.funext fun t => by rw [hp,map_zero,eval_zero]
      map_one' := Polynomial.funext fun t => by rw [hp,map_one,eval_one]
      map_add' := fun b c => Polynomial.funext fun t => by rw [hp,eval_add,hp,hp,map_add]
      map_mul' := fun b c => Polynomial.funext fun t => by rw [hp,eval_mul,hp,hp,map_mul]
      commutes' := fun k => Polynomial.funext fun t => by
        change (p (algebraMap K A k)).eval t = (C k).eval t
        rw [hp,(u.u t).eval.commutes,eval_C,Algebra.algebraMap_self_apply] }
  have hm : InSubgroup (_root_.commutator (G.Point K)) (⟨f⟩ : G.Point K[X]) := by
    intro b hb
    apply Polynomial.funext
    intro t
    exact (hp b t).trans (hb _ (parameter_mem u ha t))
  obtain ⟨v,hv⟩ := (Hull.points _ _).mpr hm
  refine ⟨v,fun t => ?_⟩
  change Point.extend (aeval t) ((Hull.incl _).point v) = _
  rw [hv]
  apply Point.ext
  apply AlgHom.ext
  intro b
  change aeval t (p b) = _
  rw [coe_aeval_eq_eval,hp]

variable [Algebra.FiniteType K B]

theorem parameter_lift (hρ : CentralIsogeny ρ) (u : F.Parameter a)
    {s : TorusPoints K F.rank} (hs : F.T.τ s ∈ _root_.commutator (G.Point K))
    (hn : character a s ≠ 1) :
    ∃ v : Y.Point K[X], ∀ t : K,
      (Hull.incl _).point (ρ.point (Point.extend (aeval t) v)) = u.u t := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hn (character_zero s)
  obtain ⟨v,hv⟩ := parameter_curve u ha
  have hS : F.T.τ s ∈ (Hull.embed (_root_.commutator (G.Point K))).range := by
    rw [Hull.embed_range]
    exact Hull.le _ hs
  obtain ⟨w,hw⟩ := hS
  obtain ⟨y,rfl⟩ := hρ.point_surjective w
  obtain ⟨z,hz⟩ := cover_commutator_lift hρ y v
  let c := (character a s : K) - 1
  have hc : c ≠ 0 := sub_ne_zero.mpr fun h => hn (Units.ext h)
  refine ⟨Point.extend (aeval (X * C c⁻¹)) z,fun t => ?_⟩
  let x := t / c
  have he : (aeval t).comp (aeval (X * C c⁻¹)) = aeval x := by
    rw [← aeval_algHom,coe_aeval_eq_eval,eval_mul,eval_X,eval_C,← div_eq_mul_inv]
  change (Hull.incl _).point (Point.extend ((aeval t).comp (aeval (X * C c⁻¹))) (ρ.point z)) = _
  rw [he,hz,commutatorElement_def,map_mul,map_mul,map_inv,map_mul,map_inv,extend_base,
    map_mul,map_mul,map_inv,map_mul,map_inv,hv]
  have hy : (Hull.incl _).point (base K (ρ.point y)) = F.T.τ s := hw
  rw [extend_base,hy,u.scales]
  have hi : (u.u x)⁻¹ = u.u (-x) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← u.add,add_neg_cancel,u.zero]
  rw [hi,← u.add,← sub_eq_add_neg,← sub_one_mul]
  change u.u (c * (t / c)) = _
  rw [mul_div_cancel₀ _ hc]

end PhaseTwo.Rep
