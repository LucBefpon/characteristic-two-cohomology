import PhaseTwo.ResidualCocharDual

/-!
# Fixed and inverted cocharacters

Dualizing the two quotient maps realizes their integral cocharacter
lattices as the full saturated eigensublattices.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

theorem Anti.dual_range (h : Anti F w n hs) (hw : Function.Involutive w) :
    LinearMap.range (torusDual π) = antiFixed (dualW (F := F) w) := by
  ext x
  rw [dual_image hs,mem_antiFixed,dualW_apply]
  constructor
  · intro hz
    apply dual_ext
    intro a
    have he := hz (w a + a) ((h.kernel _).mpr (by rw [map_add,hw a,add_comm]))
    rw [add_pair] at he
    rw [dual_pair,LinearEquiv.coe_coe,Torus.reverse_pair]
    omega
  intro hx a ha
  have he := congrArg (Lattice.pair a) hx
  rw [dual_pair,LinearEquiv.coe_coe,(h.kernel _).mp ha,Torus.reverse_pair] at he
  omega

theorem Plus.dual_range (p : Plus F w n hρ) :
    LinearMap.range (torusDual ρ) = fixedLattice (dualW (F := F) w) := by
  ext x
  rw [dual_image hρ,mem_fixedLattice,dualW_apply]
  constructor
  · intro hz
    apply dual_ext
    intro a
    rw [dual_pair,LinearEquiv.coe_coe,← sub_eq_zero,← sub_pair]
    exact hz _ ((p.kernel _).mpr (by rw [map_sub,p.involutive,neg_sub]))
  intro hx a ha
  have he := congrArg (Lattice.pair a) hx
  rw [dual_pair,LinearEquiv.coe_coe,(p.kernel _).mp ha,neg_pair] at he
  omega

def Anti.dualEquiv (h : Anti F w n hs) (hw : Function.Involutive w) :
    CharTwo.Lattice s ≃ₗ[ℤ] antiFixed (dualW (F := F) w) :=
  (LinearEquiv.ofInjective (torusDual π) (dual_injective hs)).trans
    (LinearEquiv.ofEq _ _ (h.dual_range hw))

theorem Anti.dualEquiv_apply (h : Anti F w n hs) (hw : Function.Involutive w)
    (x : CharTwo.Lattice s) : (h.dualEquiv hw x).val = dualMap π x := rfl

theorem Anti.dual_rank (h : Anti F w n hs) (hw : Function.Involutive w) :
    r_w (dualW (F := F) w) = s :=
  (h.dualEquiv hw).finrank_eq.symm.trans ((finrank_pi ℤ).trans (Fintype.card_fin s))

def Plus.dualEquiv (p : Plus F w n hρ) :
    CharTwo.Lattice r ≃ₗ[ℤ] fixedLattice (dualW (F := F) w) :=
  (LinearEquiv.ofInjective (torusDual ρ) (dual_injective hρ)).trans
    (LinearEquiv.ofEq _ _ p.dual_range)

theorem Plus.dualEquiv_apply (p : Plus F w n hρ) (x : CharTwo.Lattice r) :
    (p.dualEquiv x).val = dualMap ρ x := rfl

theorem Anti.dual_neg (h : Anti F w n hs) (hw : Function.Involutive w)
    (x : CharTwo.Lattice s) : dualMap w.toLinearMap (dualMap π x) = -dualMap π x :=
  (mem_antiFixed _ _).mp (h.dualEquiv hw x).property

theorem Plus.dual_fixed (p : Plus F w n hρ) (x : CharTwo.Lattice r) :
    dualMap w.toLinearMap (dualMap ρ x) = dualMap ρ x :=
  (mem_fixedLattice _ _).mp (p.dualEquiv x).property

end
end PhaseTwo.Residual

