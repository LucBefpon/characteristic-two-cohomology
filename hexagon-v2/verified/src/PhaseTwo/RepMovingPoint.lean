import PhaseTwo.RepMoving
import PhaseTwo.RepObstruction
import AstraSprint.TheoremD

/-!
# The canonical paired point belongs to the dense orbit of its moving Levi

Here the subgroup is the identity component of the centralizer of the
fixed torus of the specified normalizer, without conjugating it first.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem tr_mul (x : Null G) (g h : G.Point K) :
    tr (tr x h) g = tr x (g * h) := Subtype.ext (localAd_mul g h x.val).symm

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem tr_cancel (x : Null G) (g : G.Point K) :
    tr (tr x g) g⁻¹ = x := by
  rw [tr_mul,inv_mul_cancel]
  exact Subtype.ext (localAd_one _)

omit [IsAlgClosed K] in
theorem moving_dense (red : G.Reductive) {x : Null G}
    (h : DenseConeOrbit red x) (g : G.Point K) : DenseConeOrbit red (tr x g) := by
  apply h.mono
  rintro _ ⟨k,rfl⟩
  refine ⟨k * g⁻¹,?_⟩
  have he : (k * g⁻¹).eval.comp (pull red (tr x g)) = k.eval.comp (pull red x) := by
    apply AlgHom.ext
    intro b
    rw [AlgHom.comp_apply,AlgHom.comp_apply,pull_apply,pull_apply,tr_mul,inv_mul_cancel_right]
  exact PrimeSpectrum.ext (congrArg (fun f : G.Cone →ₐ[K] K => RingHom.ker f) he)

theorem dense_levi_lift {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}
    (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι) (x : Null G)
    (h : RootPosition d ι dL e w) {m : L.Point K} (hmi : m⁻¹ = m)
    (himp : FL.Implements m dL.w₀.toLinearMap) (hym : ι.point m = (expPoint red x).val) :
    ∃ z : Null L, lieImage ι z = x ∧ DenseConeOrbit redL z ∧
      FL.Implements (expPoint redL z).val dL.w₀.toLinearMap := by
  obtain ⟨r⟩ := dL.cascadeParameters_exist redL
  obtain ⟨_,hx,_,o⟩ := r.manuscript redL
  have hc : IsConj m r.n := conjugate_cascade redL r himp hmi
    (fun a ha => h.negative a ((dL.mem_signedRoots _).mpr (.inl ha)))
  let X : Null L := ⟨r.X,hx⟩
  obtain ⟨g,hg⟩ := isConj_iff.mp (hc.trans (exp_cascade_conjugate redL r hx)).symm
  let z := tr X g
  have he : (expPoint redL z).val = m := (expPoint_equivariant redL g X).trans hg
  have hd : DenseConeOrbit redL X := dense_of_row (x := X) o.lie
  refine ⟨z,?_,moving_dense redL hd g,?_⟩
  · apply (expEquiv red).injective
    apply Subtype.ext
    change (expPoint red (lieImage ι z)).val = (expPoint red x).val
    rw [show (expPoint red (lieImage ι z)).val = ι.point (expPoint redL z).val from
      expPoint_levi redL red ι hι z,he,hym]
  rw [he]
  exact himp

theorem moving_point (red : G.Reductive) (d : F.Data) (x : Null G)
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements (expPoint red x).val w.toLinearMap) :
    let H := moving_group F (expPoint red x).val
    let L := Hull.scheme H
    let ι := Hull.incl H
    ∃ redL : L.Reductive, IsLevi ι ∧ F.T.τ.range ≤ H ∧
      ∃ (FL : L.Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P) (z : Null L),
        RootPosition d ι dL e w ∧ lieImage ι z = x ∧ DenseConeOrbit redL z ∧
        FL.Implements (expPoint redL z).val dL.w₀.toLinearMap := by
  intro H L ι
  let y := (expPoint red x).val
  have hi : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (expPoint red x).property)
  obtain ⟨redL,hι,ht,hm,FL,dL,e,h,himp⟩ := moving_data red d hn hi
  let m := Hull.member H hm
  have hmi : m⁻¹ = m := by
    apply Hull.point_inj H
    rw [map_inv,Hull.incl_member]
    exact hi
  have hym : ι.point m = (expPoint red x).val := Hull.incl_member H hm
  obtain ⟨z,hz,hd,hz'⟩ := dense_levi_lift red redL hι x h hmi himp hym
  exact ⟨redL,hι,ht,FL,dL,e,z,h,hz,hd,hz'⟩

end PhaseTwo.Rep
