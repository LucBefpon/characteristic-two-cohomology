import CharTwo.LocalSplitting
import CharTwo.Nullcone

/-!
# The restricted centralizer and its quotient

For x of restricted square zero, the kernel of ad x is a restricted
subalgebra, and its image is a Lie ideal in the kernel. Assuming
closure of the image under restricted square, the induced operation
on the quotient is computed on any representative.
-/

namespace CharTwo.Restricted
noncomputable section
open Local
variable {K W V ι : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    (P : Restricted K W V ι)

def commutator (x : W) : V →ₗ[K] V :=
  LinearMap.mulLeft K (P.incl x) + LinearMap.mulRight K (P.incl x)

def ad (x : W) : W →ₗ[K] W :=
  P.proj.comp ((P.commutator x).comp P.incl)

theorem incl_ad (x y : W) :
    P.incl (P.ad x y) = P.incl x * P.incl y + P.incl y * P.incl x := by
  change P.incl (P.proj (P.incl x * P.incl y + P.incl y * P.incl x)) = _
  obtain ⟨a,ha⟩ := P.bracket x y
  rw [← ha, proj_incl]

theorem commutator_incl (x y : W) : P.commutator x (P.incl y) = P.incl (P.ad x y) :=
  (P.incl_ad x y).symm

theorem ad_symm (x y : W) : P.ad x y = P.ad y x := by
  apply P.inj
  rw [incl_ad, incl_ad, add_comm]

theorem squareMap_add (x y : W) :
    P.squareMap (x+y) = P.squareMap x + P.squareMap y + P.ad x y := by
  apply P.inj
  rw [map_add, map_add, incl_ad, incl_squareMap, incl_squareMap, incl_squareMap, map_add,
    add_mul, mul_add, mul_add, add_comm (P.incl y * P.incl x), add_add_add_comm]

variable [CharP K 2]

theorem commutator_mul (x : W) (a b : V) :
    P.commutator x (a*b) = P.commutator x a * b + a * P.commutator x b := by
  change P.incl x * (a*b) + a*b * P.incl x =
    (P.incl x * a + a * P.incl x) * b + a * (P.incl x * b + b * P.incl x)
  rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc, ← add_assoc (a * _),
    twice K, zero_add]

theorem ad_square (x y : W) : P.ad x (P.squareMap y) = P.ad y (P.ad x y) := by
  apply P.inj
  rw [← commutator_incl, incl_squareMap, commutator_mul, commutator_incl, P.incl_ad y, add_comm]

theorem ad_ad (x y z : W) :
    P.ad x (P.ad y z) = P.ad (P.ad x y) z + P.ad y (P.ad x z) := by
  apply P.inj
  rw [← commutator_incl, incl_ad, map_add, commutator_mul, commutator_mul,
    commutator_incl, commutator_incl, map_add, P.incl_ad (P.ad x y) z, P.incl_ad y (P.ad x z),
    add_comm (P.incl (P.ad x z) * P.incl y), add_add_add_comm]

theorem ad_sq (x : W) (hx : P.squareMap x = 0) (y : W) : P.ad x (P.ad x y) = 0 := by
  rw [ad_symm P x y, ← ad_square, hx, map_zero]

/-- The differential defining the centralizer quotient. -/
def central (x : W) (hx : P.squareMap x = 0) : Operator K W :=
  ⟨P.ad x, P.ad_sq x hx⟩

theorem kernel_square (x y : W) (hy : y ∈ LinearMap.ker (P.ad x)) :
    P.squareMap y ∈ LinearMap.ker (P.ad x) := by
  rw [LinearMap.mem_ker, ad_square, LinearMap.mem_ker.mp hy, map_zero]

theorem kernel_ad (x y z : W) (hy : y ∈ LinearMap.ker (P.ad x))
    (hz : z ∈ LinearMap.ker (P.ad x)) : P.ad y z ∈ LinearMap.ker (P.ad x) := by
  rw [LinearMap.mem_ker, ad_ad, LinearMap.mem_ker.mp hy, LinearMap.mem_ker.mp hz,
    ad_symm P 0 z, map_zero, map_zero, zero_add]

theorem image_ad (x y z : W) (hy : y ∈ LinearMap.ker (P.ad x))
    (hz : z ∈ LinearMap.range (P.ad x)) : P.ad y z ∈ LinearMap.range (P.ad x) := by
  obtain ⟨w, rfl⟩ := hz
  exact ⟨P.ad y w, by rw [ad_ad, LinearMap.mem_ker.mp hy, ad_symm P 0 w, map_zero, zero_add]⟩

omit [CharP K 2] in
/-- Closure under the restricted square, separately from Lie-ideal closure. -/
def Stable (x : W) : Prop :=
  ∀ y, P.squareMap (P.ad x y) ∈ LinearMap.range (P.ad x)

variable (x : W) (hx : P.squareMap x = 0)
local notation "T" => P.central x hx

def kernelSq (y : (T).kernel) : (T).kernel := ⟨P.squareMap y.val, P.kernel_square x _ y.property⟩

/-- The representative formula is independent of the section when
the image is restricted. -/
def residueSq (c : (T).Residue) : (T).Residue :=
  (T).inside.mkQ (P.kernelSq x hx ((T).lift c))

theorem kernelSq_congr (hs : P.Stable x) (y z : (T).kernel)
    (he : (T).inside.mkQ y = (T).inside.mkQ z) :
    (T).inside.mkQ (P.kernelSq x hx y) = (T).inside.mkQ (P.kernelSq x hx z) := by
  have hm : y.val - z.val ∈ LinearMap.range (P.ad x) :=
    ((T).mk_zero (y-z)).mp (by rw [map_sub, he, sub_self])
  have hsq : P.squareMap (y.val-z.val) ∈ LinearMap.range (P.ad x) := by
    obtain ⟨a,ha⟩ := hm
    rw [← ha]
    exact hs a
  rw [← sub_eq_zero, ← map_sub, (T).mk_zero]
  change P.squareMap y.val - P.squareMap z.val ∈ LinearMap.range (P.ad x)
  have h := P.squareMap_add z.val (y.val-z.val)
  rw [add_sub_cancel] at h
  rw [h, add_assoc, add_sub_cancel_left]
  exact Submodule.add_mem _ hsq (P.image_ad x z.val _ z.property hm)

theorem residueSq_mk (hs : P.Stable x) (y : (T).kernel) :
    P.residueSq x hx ((T).inside.mkQ y) = (T).inside.mkQ (P.kernelSq x hx y) :=
  P.kernelSq_congr x hx hs _ y ((T).mk_lift _)

end
end CharTwo.Restricted
