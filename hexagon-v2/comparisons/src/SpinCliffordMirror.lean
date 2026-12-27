import SpinCliffordGroup
import SpinIdentityComponent
import PhaseTwo.ManuscriptLateSOPath

/-!
# Quadratic symmetries and the component of a product of two

The connecting domain is the coordinate ring of the open set where the
quadratic form is a unit. This also works across the odd radical.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

theorem B_comm (x y : Space n alt R) : B x y = B y x := SO.polar_symm _ _
theorem B_add (x y z : Space n alt R) : B (x+y) z = B x z + B y z := SO.polar_add _ _ _
theorem B_smul (c : R) (x y : Space n alt R) : B (c • x) y = c * B x y := SO.polar_smul _ _ _

theorem B_map (x y : Space n alt R) (u : R →+* S) :
    u (B x y) = B (u ∘ x) (u ∘ y) := by simp [B,SO.polar_eq]

theorem q_add [CharP R 2] (x y : Space n alt R) : form (x+y) = form x + form y + B x y :=
  SO.form_add x y

theorem B_self [CharP R 2] (x : Space n alt R) : B x x = 0 := by
  have h := q_add x x
  rw [twice R,twice R,zero_add] at h
  rw [← h]
  simp [form,SO.quad]

def mirrorLin (x : Space n alt R) (a : R) : Space n alt R →ₗ[R] Space n alt R where
  toFun v := v + (a * B v x) • x
  map_add' v w := by rw [B_add,mul_add,add_smul,add_add_add_comm]
  map_smul' c v := by rw [B_smul,mul_left_comm,mul_smul,smul_add,RingHom.id_apply]

def mirror (x : Space n alt R) (a : R) := LinearMap.toMatrix' (mirrorLin x a)

theorem move (x v : Space n alt R) (a : R) :
    (mirror x a).mulVec v = v + (a * B v x) • x := by
  rw [mirror,LinearMap.toMatrix'_mulVec]
  rfl

theorem mirror_map (x : Space n alt R) (a : R) (u : R →+* S) :
    (mirror x a).map u = mirror (u ∘ x) (u a) := by
  ext i j
  let v : Space n alt R := Pi.single j 1
  have he : u ∘ v = (Pi.single j 1 : Space n alt S) := by
    ext k
    by_cases e : k = j <;> simp [v,e]
  have hm := congrArg (fun w => u (w i)) (move x v a)
  change u ((mirror x a).mulVec (Pi.single j 1) i) = _ at hm
  rw [Matrix.mulVec_single_one] at hm
  have hk := congrFun (move (u ∘ x) (Pi.single j 1) (u a)) i
  rw [Matrix.mulVec_single_one] at hk
  rw [Matrix.map_apply,show mirror x a i j = (mirror x a).col j i from rfl,hm]
  change _ = (mirror _ _).col j i
  rw [hk,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    map_add,map_mul,map_mul,B_map,he,← he]
  rfl

variable [CharP R 2]

theorem mirror_orthogonal (x : Space n alt R) {a : R} (ha : a * form x = 1) :
    SO.Orthogonal (mirror x a) := by
  apply (equations_of_preserves _).orthogonal
  constructor
  · intro i t
    have h := move x (Z R n t) a
    rw [B_Z,mul_zero,zero_smul,add_zero] at h
    unfold Z at h
    rw [Matrix.mulVec_single_one] at h
    exact (congrFun h i).trans (by simp [Pi.single_apply,Matrix.one_apply])
  intro v
  have e : (a * B v x)^2 * form x = a * B v x * B v x := by
    calc
      _ = a * B v x * B v x * (a * form x) := by ring
      _ = _ := by rw [ha,mul_one]
  rw [move,q_add,SO.form_smul,B_comm v (_ • x),B_smul,B_comm x v,e,add_assoc,twice R,add_zero]

theorem mirror_square (x : Space n alt R) (a : R) : mirror x a * mirror x a = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec,move,move,B_add,B_smul,B_self,mul_zero,add_zero,add_assoc,
    twice R,add_zero,Matrix.one_mulVec]

theorem mirror_realizes (x : Space n alt R) (hx : form x = 1) : Realizes (phi x) (mirror x 1) := by
  have hs : rev (phi x) * phi x = 1 := by rw [rev_phi,phi_square,hx,one_smul]
  refine ⟨hs,by rw [rev_phi] at hs ⊢; exact hs,?_⟩
  intro v
  have hb := polar_relation (phi (R := R)) (fun z : Space n alt R => phi_square z) v x
  rw [move,one_mul,map_add,map_smul,add_mul,smul_mul_assoc,phi_square,hx,one_smul,← hb,
    ← add_assoc,twice R,zero_add]

variable {K : Type} [Field K] [CharP K 2]
open CharTwo.ExtensionA204.IntegrationDischarge PhaseTwo.Chart

theorem special_one : SO.Special (1 : End n alt K) := by
  have h := (component_iff (1 : (ambient K n alt).Point K)).mp (Subgroup.one_mem _)
  rwa [map_one] at h

theorem special_mul {g k : End n alt K} (hg : SO.Special g) (hk : SO.Special k) :
    SO.Special (g*k) := by
  obtain ⟨x,rfl⟩ := (field_range g).mpr hg
  obtain ⟨y,rfl⟩ := (field_range k).mpr hk
  exact (field_range _).mp ⟨x*y,map_mul _ _ _⟩

theorem two_mirrors {x y : Space n alt K} (hx : form x = 1) (hy : form y = 1) :
    SO.Special (mirror x 1 * mirror y 1) := by
  let D := MvPolynomial (Index n alt) K
  let m : Space n alt D := MvPolynomial.X
  let q := form m
  let T := Localization.Away q
  let u := loc K q
  have ev (z : Space n alt K) : MvPolynomial.aeval z q = form z := by
    rw [show q = form m from rfl,← AlgHom.coe_toRingHom,SO.form_map]
    simp [m]
  have hq : q ≠ 0 := by
    intro e
    have h := (ev y).trans hy
    rw [e,map_zero] at h
    exact zero_ne_one h
  let := IsLocalization.Away.isDomain T hq
  let := charP_of_injective_algebraMap (algebraMap K T).injective 2
  let v : Space n alt T := u ∘ m
  let w : Space n alt T := algebraMap K T ∘ y
  obtain ⟨a,ha⟩ : ∃ a : T, a * form v = 1 := by
    have he : form v = u q := (SO.form_map m u.toRingHom).symm
    rw [he]
    exact (isUnit_iff_exists_inv'.mp (loc_unit K q))
  have hw : form w = 1 := (SO.form_map y (algebraMap K T)).symm.trans (by rw [hy,map_one])
  let U := mirror v a * mirror w 1
  have hu : SO.Orthogonal U :=
    Isom.product (mirror_orthogonal v ha) (mirror_orthogonal w (by rw [hw,one_mul]))
  have ht (z : Space n alt K) (hz : form z = 1) :
      ∃ c : T →ₐ[K] K, U.map c = mirror z 1 * mirror y 1 := by
    have hh : IsUnit (MvPolynomial.aeval z q) := by rw [ev,hz]; exact isUnit_one
    let c := awayLiftAlgHom (MvPolynomial.aeval z) hh
    have he : c.toRingHom ∘ v = z := by
      funext i
      exact (DFunLike.congr_fun (loc_eval hh) _).trans (MvPolynomial.aeval_X z i)
    have hf : c.toRingHom ∘ w = y := funext fun i => c.commutes (y i)
    have hk : c.toRingHom a = 1 := by
      have h := congrArg c.toRingHom ha
      rw [map_mul,map_one,SO.form_map,show (fun i => c.toRingHom (v i)) = z from he,hz,mul_one] at h
      exact h
    refine ⟨c,?_⟩
    change (mirror v a * mirror w 1).map c.toRingHom = _
    rw [Matrix.map_mul,mirror_map,mirror_map,he,hf,hk,map_one]
  obtain ⟨cx,hcx⟩ := ht x hx
  obtain ⟨cy,hcy⟩ := ht y hy
  exact SO.connected ((mirror_realizes x hx).mul (mirror_realizes y hy)).orthogonal U hu
    cx cy hcx (hcy.trans (mirror_square y 1))

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
