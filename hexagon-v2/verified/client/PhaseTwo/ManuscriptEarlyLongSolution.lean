import PhaseTwo.ManuscriptEarlyLongCycles
import PhaseTwo.ManuscriptEarlyLongOrigin
import PhaseTwo.ManuscriptEarlyLongSquare

/-! # The simultaneous correction solves the germ equation -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype J] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

variable {m : W →ₗ[K] G.lie} {B : I → Block G W}
    (s : Blocks m B hy P)
open scoped Classical
variable {R ι : Type} [CommRing R] [Algebra K R] {x : R →ₐ[K] K}
    {v : ι → tangentSpace x} {z : (R →ₐ[K] K) → W} {dz : ι → W}

namespace Blocks

omit [Fintype J] in
include s in
theorem row_field (hz : DAt v z (fun _ => P.sq (z x))) (i : I) :
    DAt v (fun t => row m B i (z t))
      (fun _ => G.model.ad (m (z x)) (row m B i (z x))) := by
  have hd : DAt v (fun t => common B (z t)) (fun _ => 0) := s.prod_cycle hz _
  have h := (hd.square.smul (deriv_lower (B i) hz)).add
    ((s.coeff_cycle hz i).smul (deriv_upper (B i) hz))
  refine h.congr (fun _ => rfl) (fun j => ?_)
  rw [zero_smul,add_zero,zero_smul,add_zero,s.lower_cycle,s.upper_cycle,row,map_add,
    map_smul,map_smul]

omit [Fintype J] in
include s in
theorem lift_field (hz : DAt v z (fun _ => P.sq (z x))) :
    DAt v (fun t => lift m B (z t)) (fun _ => slope m B P (z x)) := by
  have hd : DAt v (fun t => common B (z t)) (fun _ => 0) := s.prod_cycle hz _
  have h := (hd.square.smul (hz.lin m)).add
    (DAt.sum Finset.univ (fun i _ => s.row_field hz i))
  refine h.congr (fun _ => rfl) (fun j => ?_)
  rw [zero_smul,add_zero,slope,map_sum]

def solution : Lift hy P where
  f := lift m B
  d := common B
  slope := slope m B P
  rep := representative m B
  at_zero := s.lift_zero
  d_zero := common_zero _
  regular := by
    obtain ⟨_,h⟩ := deriv_common B (coordVec_dAt P.basis (id : tangentSpace (O K J) → _))
    exact h.reg
  first := deriv_lift_zero m B (coordVec_dAt _ _) (coords_zero P)
  along w := by
    have h := coordVec_dAt P.basis (fun _ : Unit => fieldAt P w)
    have h' : DAt (fun _ : Unit => fieldAt P w) (coordVec P.basis)
        (fun _ => P.sq (coordVec P.basis (P.atVector w))) :=
      h.congr (fun _ => rfl) (fun _ => by rw [fieldAt_dir,coords_at])
    have ht := s.lift_field h'
    rw [coords_at] at ht
    exact ht
  square := s.square
  ker := s.ker
  disj := s.disj
  gen := s.gen

theorem slice [IsAlgClosed K] (s : Blocks m B hy P) : Nonempty (Slice.Data hy P) :=
  s.solution.slice

end Blocks

end
end PhaseTwo.Manuscript.Long
