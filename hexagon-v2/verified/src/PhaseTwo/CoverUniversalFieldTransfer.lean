import PhaseTwo.CoverCommutator
import PhaseTwo.DerivedCoverDef
import PhaseTwo.RepDScalarDescent
import CharTwo.GeoTransport

/-!
# Descent of a geometric lift through a central isogeny

The two transports to the double field tensor agree on the perfect
group of geometric points. Applying a linear functional on the first
factor recovers a ground-field representative of every pulled-back
coordinate. The double tensor is allowed to be nonreduced.
-/

noncomputable section
namespace PhaseTwo.CoverField
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open _root_.PhaseTwo.DerivedCover Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {H : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom H} {ρ : Z.Hom H}

theorem lift_transfer {R : Type} [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R]
    {f : (Y.extendField L).Hom (Z.extendField L)}
    (hρ : CentralIsogeny ρ) (hf : (ρ.scalarExtension L).comp f = π.scalarExtension L)
    (hp : _root_.commutator ((Y.extendField L).Point L) = ⊤)
    (k : L →ₐ[K] R) (x : (Y.extendField L).Point L) :
    f.point (transfer Y k x) = transfer Z k (f.point x) := by
  let u := (f.point (R := R)).comp (transfer (L := L) Y k)
  let v := (transfer (L := L) Z k).comp (f.point (R := L))
  suffices u = v from DFunLike.congr_fun this x
  apply CoverCommutator.unique (Clauses.centralIsogeny_scalarExtension L hρ) hp
  intro t
  have over {S : Type} [CommRing S] [Algebra L S] (s : (Y.extendField L).Point S) :
      (ρ.scalarExtension L).point (f.point s) = (π.scalarExtension L).point s :=
    congrArg (fun e => e.point s) hf
  change (ρ.scalarExtension L).point (f.point (transfer Y k t)) =
    (ρ.scalarExtension L).point (transfer Z k (f.point t))
  rw [over]
  apply Point.ext
  apply Scalar.ext L
  intro a
  rw [Hom.point_eval,Hom.scalarExtension_pull,transfer_eval,Hom.point_eval,
    Hom.scalarExtension_pull,transfer_eval]
  exact congrArg k (congrArg (fun b => b.eval (1 ⊗ₜ[K] a)) (over t).symm)

theorem transfer_slice (u : L →ₗ[K] K) (x : (Y.extendField L).Point L) (w : L ⊗[K] B) :
    slice u ((transfer Y (includeRight : L →ₐ[K] L ⊗[K] L) x).eval w) =
      (Y.restrictPoint L L x).eval (slice u w) := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul c b =>
    conv_lhs => rw [← Scalar.smul_one,map_smul,transfer_eval]
    change slice u (c • ((1 : L) ⊗ₜ[K] x.eval (1 ⊗ₜ[K] b))) =
      (Y.restrictPoint L L x).eval (slice u (c ⊗ₜ[K] b))
    rw [Scalar.smul_one,slice_tmul,slice_tmul,map_smul,
      restrictPoint_eval]

theorem lift_coordinate {f : (Y.extendField L).Hom (Z.extendField L)}
    (hρ : CentralIsogeny ρ) (hf : (ρ.scalarExtension L).comp f = π.scalarExtension L)
    (hp : _root_.commutator ((Y.extendField L).Point L) = ⊤)
    (hs : (Y.extendField L).separating) (z : C) :
    ∃ b : B, 1 ⊗ₜ[K] b = f.pull (1 ⊗ₜ[K] z) := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  let k : L →ₐ[K] L ⊗[K] L := includeRight
  let w := f.pull (1 ⊗ₜ[K] z)
  refine ⟨slice u w,hs fun x => ?_⟩
  rw [← restrictPoint_eval,← transfer_slice]
  have h := congrArg (fun y => y.eval (1 ⊗ₜ[K] z)) (lift_transfer hρ hf hp k x)
  change (transfer Y k x).eval w = (transfer Z k (f.point x)).eval (1 ⊗ₜ[K] z) at h
  rw [transfer_eval] at h
  change slice u ((transfer Y k x).eval w) = x.eval w
  rw [h]
  change slice u ((1 : L) ⊗ₜ[K] x.eval w) = x.eval w
  rw [slice_tmul,hu,one_smul]

end PhaseTwo.CoverField
