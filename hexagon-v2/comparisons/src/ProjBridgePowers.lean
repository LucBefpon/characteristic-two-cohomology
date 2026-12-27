import ProjBridgeCoordinates
import ProjBridgeTensor
import Char2AtlasSheafEquiv

/-! Powers are locally free rank one on the given structure sheaf.
Multiplication gives the tensor product in the category of sheaves. -/
noncomputable section
namespace ProjBridge.Power
open TopologicalSpace Char2Atlas ModSheaf
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E Y ι κ : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : κ → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T) (D : LineBundleCover P.stalks ι) (n m : ℕ)

def basis (i : ι) : Power D n (D.U i) :=
  ⟨fun j => (restrict (le_inf inf_le_right inf_le_left) (D.g j i)) ^ n, by
    intro j k y hi hj hk
    change (D.g j i).val ⟨y,hj,hi⟩ ^ n = _ * (D.g k i).val ⟨y,hk,hi⟩ ^ n
    rw [← mul_pow, D.cocycle j k i y hj hk hi]⟩

theorem basis_self (i : ι) (x : Y) (h : x ∈ D.U i) :
    ((basis D n i).val i).val ⟨x,h,h⟩ = 1 := by
  change (D.g i i).val ⟨x,h,h⟩ ^ n = 1
  rw [D.one i x h, one_pow]

include a in
theorem frame (i : ι) : Frame (L := powerSheaf D n) (basis D n i) := by
  intro V h
  change Function.Bijective (fun f : P.obj V => f • res h (basis D n i))
  constructor
  · intro f g e
    apply a.injective
    apply sec_ext
    intro x
    have eq := congrArg (fun z : Power D n V => (z.val i).val ⟨x.val,x.property,h x.property⟩) e
    change (P.toSec V f).val x * ((basis D n i).val i).val ⟨x.val,h x.property,h x.property⟩ =
      (P.toSec V g).val x * ((basis D n i).val i).val ⟨x.val,h x.property,h x.property⟩ at eq
    rwa [basis_self D n i x.val (h x.property), mul_one, mul_one] at eq
  · intro s
    let u := restrict (le_inf le_rfl h) (s.val i)
    obtain ⟨f, hf⟩ := (a.equiv V).surjective u
    change P.toSec V f = u at hf
    refine ⟨f, ext fun j x => ?_⟩
    change (P.toSec V f).val ⟨x.val,x.property.1⟩ *
      (D.g j i).val ⟨x.val,x.property.2,h x.property.1⟩ ^ n = (s.val j).val x
    rw [hf, mul_comm]
    exact (s.property j i x.val x.property.1 x.property.2 (h x.property.1)).symm

include a in
theorem invertible : Invertible (powerSheaf D n) := by
  intro y
  obtain ⟨i,hi⟩ := D.cover y
  exact ⟨D.U i,hi,basis D n i,frame a D n i⟩

def pairing : Pairing (powerSheaf D n) (powerSheaf D m) (powerSheaf D (n+m)) where
  app _ := {
    toFun := fun s => {
      toFun := mul s
      map_add' := fun _ _ => ext fun _ _ => mul_add _ _ _
      map_smul' := fun _ _ => ext fun _ _ => mul_left_comm _ _ _ }
    map_add' := fun _ _ => LinearMap.ext fun _ => ext fun _ _ => add_mul _ _ _
    map_smul' := fun _ _ => LinearMap.ext fun _ => ext fun _ _ => mul_assoc _ _ _ }
  natural _ _ _ := rfl

theorem mul_basis (i : ι) :
    mul (basis D n i) (basis D m i) = basis D (n+m) i :=
  ext fun _ _ => (pow_add _ n m).symm

include a in
theorem tensor : IsTensor (pairing D n m) := by
  apply Pairing.tensor_of_frames D.cover (frame a D n) (frame a D m)
  intro i
  change Frame (L := powerSheaf D (n+m)) (mul (basis D n i) (basis D m i))
  rw [mul_basis]
  exact frame a D _ i

def scalars (U : Opens Y) : P.obj U →ₗ[P.obj U] Power D 0 U :=
  LinearMap.id.smulRight (unit D U)

theorem scalars_val (U : Opens Y) (f : P.obj U) (i : ι) (x : ↥(U ⊓ D.U i)) :
    ((scalars D U f).val i).val x = (P.toSec U f).val ⟨x.val,x.property.1⟩ := mul_one _

include a in
theorem scalars_bijective (U : Opens Y) : Function.Bijective (scalars D U) := by
  constructor
  · intro f g e
    apply a.injective
    apply sec_ext
    intro x
    obtain ⟨i,hi⟩ := D.cover x.val
    exact (scalars_val D U f i ⟨_,x.property,hi⟩).symm.trans
      ((congrArg (fun s : Power D 0 U => (s.val i).val ⟨_,x.property,hi⟩) e).trans
        (scalars_val D U g i _))
  · intro s
    have hc : ∀ x : U, ∃ i, x.val ∈ (U ⊓ D.U i : Opens Y) := by
      intro x
      obtain ⟨i,hi⟩ := D.cover x.val
      exact ⟨i,x.property,hi⟩
    obtain ⟨u, hu, _⟩ := Char2Atlas.sheaf (fun i => U ⊓ D.U i) (fun _ => inf_le_left)
      hc s.val (by
        intro i j
        apply sec_ext
        intro x
        have he := s.property i j x.val x.property.1.1 x.property.1.2 x.property.2.2
        rw [pow_zero, one_mul] at he
        exact he)
    obtain ⟨f, hf⟩ := (a.equiv U).surjective u
    change P.toSec U f = u at hf
    refine ⟨f, ext fun i x => ?_⟩
    rw [scalars_val, hf]
    exact congrArg (fun z : Sec P.stalks (U ⊓ D.U i) => z.val x) (hu i)

def zeroIso : Iso (regular P) (powerSheaf D 0) where
  app U := LinearEquiv.ofBijective (scalars D U) (scalars_bijective a D U)
  natural {U _} h f := (scale_res h f (unit D U)).symm

end ProjBridge.Power
end
