import PhaseTwo.ABComplementPunctured

/-! # Equivalence of the coordinatewise and scheme limits over the ground field -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}


variable [Infinite K]

theorem start_ray (T : G.Torus r) (η : Lattice r) (z : Kˣ) (x : G.Point K) :
    start (ray T η) z x = T.flow η z x := by
  rw [start,MulAut.conj_apply,scale_ray,flow_loop]

theorem limit_ground :
    LimitOver (ray T η) x y ↔ Limit T η x y := by
  constructor
  · rintro ⟨p,hp⟩ a
    refine ⟨p.eval a,congrArg (fun g => g.eval a) hp.zero,fun z => ?_⟩
    have h := hp.value (AlgHom.id K K) z
    rw [start_ray] at h
    exact congrArg (fun g => g.eval a) h
  intro h
  choose p hp ep using h
  let f : A →ₐ[K] K[X] :=
    { toFun := p
      map_one' := poly_units_ext fun z => by rw [ep,map_one,eval_one]
      map_zero' := poly_units_ext fun z => by rw [ep,map_zero,eval_zero]
      map_mul' := fun a b => poly_units_ext fun z => by rw [ep,map_mul,eval_mul,ep,ep]
      map_add' := fun a b => poly_units_ext fun z => by rw [ep,map_add,eval_add,ep,ep]
      commutes' := fun t => poly_units_ext fun z => by
        rw [ep,AlgHom.commutes,Algebra.algebraMap_self_apply]
        change t = (C t).eval (z : K)
        rw [eval_C] }
  refine ⟨⟨f⟩,path_ground (Point.ext (AlgHom.ext hp)) (fun z => ?_)⟩
  rw [start_ray]
  exact Point.ext (AlgHom.ext fun a => ep a z)

end
end PhaseTwo.ABComplement
