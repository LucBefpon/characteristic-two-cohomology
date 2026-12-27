import PhaseTwo.ResidualCocharPair

/-!
# Product coordinates of the full torus on every test algebra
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

variable {m t : ℕ} {R U : Type} [CommRing R] [CommRing U]
    {hs : Function.Surjective π} {hρ : Function.Surjective ρ}
namespace CocharacterForm

variable (c : CocharacterForm F w π ρ)

def B : CharTwo.Lattice (s-a_w w) →ₗ[ℤ] F.Y :=
  (torusDual π).comp (blockTwo c.split)

def I : CharTwo.Lattice (a_w w) →ₗ[ℤ] F.Y :=
  (torusDual π).comp (blockOne c.split)

def splitUnits (R : Type) [CommRing R] :
    (Fin s → Rˣ) ≃* (Fin (a_w w) → Rˣ) × (Fin (s-a_w w) → Rˣ) :=
  pairUnits c.split R

def combined : (CharTwo.Lattice r × CharTwo.Lattice s) ≃ₗ[ℤ] F.Y :=
  ((LinearEquiv.refl ℤ _).prodCongr c.split).trans c.equiv

def equivUnits (R : Type) [CommRing R] :
    ((Fin r → Rˣ) × (Fin (a_w w) → Rˣ) × (Fin (s-a_w w) → Rˣ)) ≃* (Fin F.rank → Rˣ) :=
  ((MulEquiv.refl _).prodCongr (c.splitUnits R).symm).trans (pairUnits c.combined.symm R).symm

theorem combined_apply (x : CharTwo.Lattice r) (y : CharTwo.Lattice s) :
    c.combined (x,y) = torusDual ρ x + c.A (c.split y).1 + c.B (c.split y).2 :=
  c.equiv_apply x _ _

theorem combined_first : blockOne c.combined.symm = torusDual ρ := by
  apply LinearMap.ext
  intro x
  change c.combined (x,0) = _
  rw [combined_apply,map_zero]
  simp

theorem combined_second :
    (blockTwo c.combined.symm).comp (blockOne c.split) = c.A ∧
      (blockTwo c.combined.symm).comp (blockTwo c.split) = c.B := by
  constructor
  · apply LinearMap.ext
    intro a
    change c.combined (0,c.split.symm (a,0)) = _
    rw [combined_apply,c.split.apply_symm_apply]
    simp
  apply LinearMap.ext
  intro b
  change c.combined (0,c.split.symm (0,b)) = _
  rw [combined_apply,c.split.apply_symm_apply]
  simp

theorem equivUnits_apply (x : Fin r → Rˣ) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    c.equivUnits R (x,a,b) = pushUnits R (torusDual ρ) x * pushUnits R c.A a * pushUnits R c.B b := by
  change (pairUnits c.combined.symm R).symm (x,(pairUnits c.split R).symm (a,b)) = _
  rw [pairUnits_symm,pairUnits_symm,c.combined_first,map_mul,← pushUnits_comp,← pushUnits_comp,
    c.combined_second.1,c.combined_second.2,mul_assoc]

theorem splitUnits_apply (z : Fin s → Rˣ) :
    c.splitUnits R z =
      (pushUnits R (selectOne c.split) z,pushUnits R (selectTwo c.split) z) := rfl

theorem splitUnits_symm (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    (c.splitUnits R).symm (a,b) =
      pushUnits R (blockOne c.split) a * pushUnits R (blockTwo c.split) b := rfl

theorem splitUnits_natural (p : R →+* U) (z : Fin s → Rˣ) :
    ((fun i => Units.map p.toMonoidHom ((c.splitUnits R z).1 i)),
      fun i => Units.map p.toMonoidHom ((c.splitUnits R z).2 i)) =
    c.splitUnits U (fun i => Units.map p.toMonoidHom (z i)) := pairUnits_natural _ _ _

theorem splitUnits_symm_natural (p : R →+* U)
    (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    (fun i => Units.map p.toMonoidHom ((c.splitUnits R).symm (a,b) i)) =
    (c.splitUnits U).symm (fun i => Units.map p.toMonoidHom (a i),
      fun i => Units.map p.toMonoidHom (b i)) := pairUnits_symm_natural _ _ _ _

theorem equivUnits_natural (p : R →+* U) (x : Fin r → Rˣ)
    (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    (fun i => Units.map p.toMonoidHom (c.equivUnits R (x,a,b) i)) =
    c.equivUnits U (fun i => Units.map p.toMonoidHom (x i),
      fun i => Units.map p.toMonoidHom (a i),fun i => Units.map p.toMonoidHom (b i)) := by
  rw [equivUnits_apply,equivUnits_apply]
  funext j
  simp only [Pi.mul_apply,map_mul]
  rw [← congrFun (pushUnits_natural _ _ x) j,← congrFun (pushUnits_natural _ _ a) j,
    ← congrFun (pushUnits_natural _ _ b) j]

theorem equivUnits_symm_natural (p : R →+* U) (y : Fin F.rank → Rˣ) :
    let z := (c.equivUnits R).symm y
    ((fun i => Units.map p.toMonoidHom (z.1 i)),
      (fun i => Units.map p.toMonoidHom (z.2.1 i)),(fun i => Units.map p.toMonoidHom (z.2.2 i))) =
    (c.equivUnits U).symm (fun i => Units.map p.toMonoidHom (y i)) := by
  intro z
  apply (c.equivUnits U).injective
  rw [MulEquiv.apply_symm_apply,← equivUnits_natural]
  change (fun i => Units.map p.toMonoidHom (c.equivUnits R z i)) = _
  rw [show c.equivUnits R z = y from MulEquiv.apply_symm_apply _ _]

end CocharacterForm

end
end PhaseTwo.Residual

