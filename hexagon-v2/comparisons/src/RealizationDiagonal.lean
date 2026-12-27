import RealizationOperators
import RealizationAdjointExp

/-! # Weight spaces, diagonal operators and the torus on the finite model -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {L M : Type} [Field L] [AddCommGroup M] [Module L M] (S : Operators d L M)
  {a b : F.P} {X Y : Module.End L M}

theorem eq_of_pure (h : ∀ c x, PureWeight S.D c x → X x = Y x) : X = Y := by
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  exact S.generate _ (fun c x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h c x hx)))

theorem pure_smul {x : M} (hx : PureWeight S.D a x) (c : L) :
    PureWeight S.D a (c • x) := by
  intro f
  rw [map_smul,hx f,smul_comm]

theorem pure_add {x z : M} (hx : PureWeight S.D a x) (hz : PureWeight S.D a z) :
    PureWeight S.D a (x+z) := by
  intro f
  rw [map_add,hx f,hz f,smul_add]

def Dlin : (F.P → L) →ₗ[L] Module.End L M where
  toFun := S.D
  map_add' f g := S.eq_of_pure fun c x hx => by
    rw [hx,LinearMap.add_apply,hx,hx,Pi.add_apply,add_smul]
  map_smul' t f := S.eq_of_pure fun c x hx => by
    rw [hx,LinearMap.smul_apply,hx,Pi.smul_apply,smul_assoc];rfl

def H (y : F.Y) : Module.End L M := S.D (fun c => (Lattice.pair c y : L))

theorem H_apply (y : F.Y) {x : M} (hx : PureWeight S.D a x) :
    S.H y x = (Lattice.pair a y : L) • x := hx _

def diagT (t : TorusPoints L F.rank) : Module.End L M := S.D (fun a => (character a t : L))

theorem diagT_apply (t : TorusPoints L F.rank) {x : M} (hx : PureWeight S.D a x) :
    S.diagT t x = (character a t : L) • x := hx _

theorem diagT_one : S.diagT 1 = 1 := by
  apply S.eq_of_pure
  intro c x hx
  rw [S.diagT_apply 1 hx,character_one,Units.val_one,one_smul,one_apply_eq_self]

theorem diagT_mul (t u : TorusPoints L F.rank) : S.diagT (t*u) = S.diagT t * S.diagT u := by
  apply S.eq_of_pure
  intro c x hx
  rw [S.diagT_apply _ hx,character_mul,Units.val_mul,mul_apply_eq_comp,S.diagT_apply _ hx,
    map_smul,S.diagT_apply _ hx,smul_smul,mul_comm]

def torus : TorusPoints L F.rank →* (Module.End L M)ˣ where
  toFun t := ⟨S.diagT t,S.diagT t⁻¹,
    by rw [← S.diagT_mul,mul_inv_cancel,S.diagT_one],
    by rw [← S.diagT_mul,inv_mul_cancel,S.diagT_one]⟩
  map_one' := Units.ext S.diagT_one
  map_mul' t u := Units.ext (S.diagT_mul t u)

theorem torus_apply (t : TorusPoints L F.rank) {x : M} (hx : PureWeight S.D a x) :
    (S.torus t).val x = (character a t : L) • x := hx _

def Shift (a : F.P) (X : Module.End L M) : Prop :=
  ∀ b x, PureWeight S.D b x → PureWeight S.D (b+a) (X x)

variable {S}

theorem Shift.bracket (hx : S.Shift a X) (hy : S.Shift b Y) : S.Shift (a+b) (br X Y) := by
  intro c x hc
  have h₁ := hx _ _ (hy _ _ hc)
  have h₂ := hy _ _ (hx _ _ hc)
  rw [add_assoc,add_comm b a] at h₁
  rw [add_assoc] at h₂
  intro f
  rw [br_apply,map_sub,h₁,h₂,smul_sub]

theorem Shift.toral (hx : S.Shift a X) (y : F.Y) :
    br (S.H y) X = (Lattice.pair a y : L) • X := by
  apply S.eq_of_pure
  intro c x hc
  rw [br_apply,S.H_apply y (hx _ _ hc),S.H_apply y hc,map_smul,add_pair,Int.cast_add,
    add_smul,add_sub_cancel_left,LinearMap.smul_apply]

theorem Shift.character (hx : S.Shift a X) (t : TorusPoints L F.rank) :
    conj (S.torus t) X = (Lattice.character a t : L) • X := by
  apply S.eq_of_pure
  intro c x hc
  rw [conj_apply,← map_inv,mul_apply_eq_comp,mul_apply_eq_comp,S.torus_apply _ hc,map_smul,
    map_smul,S.torus_apply _ (hx _ _ hc),character_add,Units.val_mul,smul_smul,
    ← mul_assoc,← Units.val_mul,← character_mul,inv_mul_cancel,character_one,Units.val_one,one_mul,
    LinearMap.smul_apply]

variable (S)
theorem rise_shift (i : Node d) : S.Shift i.val (S.rise i) := S.higher i

theorem fall_shift (i : Node d) : S.Shift (-i.val) (S.fall i) := by
  intro a x hx
  rw [← sub_eq_add_neg]
  exact S.lower i _ _ hx

theorem cross_self (i : Node d) : br (S.rise i) (S.fall i) = S.H (d.coroot i.val) := by
  rw [S.cross,ite_eq_left rfl];rfl

#print axioms Shift.toral
#print axioms Shift.character
end PhaseTwo.Manuscript.Forms.Construction.Operators
