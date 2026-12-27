import PhaseTwo.ResidualCocharUnits

/-!
# Two blocks of cocharacter coordinates on tests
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

variable (e : CharTwo.Lattice s ≃ₗ[ℤ] CharTwo.Lattice m × CharTwo.Lattice t)

def blockOne : CharTwo.Lattice m →ₗ[ℤ] CharTwo.Lattice s :=
  e.symm.toLinearMap.comp (LinearMap.inl ℤ _ _)

def blockTwo : CharTwo.Lattice t →ₗ[ℤ] CharTwo.Lattice s :=
  e.symm.toLinearMap.comp (LinearMap.inr ℤ _ _)

def selectOne : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice m :=
  (LinearMap.fst ℤ _ _).comp e.toLinearMap

def selectTwo : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice t :=
  (LinearMap.snd ℤ _ _).comp e.toLinearMap

theorem blocks_sum : (blockOne e).comp (selectOne e) + (blockTwo e).comp (selectTwo e) =
    LinearMap.id := by
  apply LinearMap.ext
  intro x
  change e.symm ((e x).1,0) + e.symm (0,(e x).2) = x
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add,Prod.mk.eta,e.symm_apply_apply]

theorem select_blocks :
    (selectOne e).comp (blockOne e) = LinearMap.id ∧
    (selectOne e).comp (blockTwo e) = 0 ∧
    (selectTwo e).comp (blockOne e) = 0 ∧
    (selectTwo e).comp (blockTwo e) = LinearMap.id := by
  refine ⟨LinearMap.ext (fun x => ?_),LinearMap.ext (fun x => ?_),
    LinearMap.ext (fun x => ?_),LinearMap.ext (fun x => ?_)⟩
  · exact congrArg Prod.fst (e.apply_symm_apply (x,0))
  · exact congrArg Prod.fst (e.apply_symm_apply (0,x))
  · exact congrArg Prod.snd (e.apply_symm_apply (x,0))
  exact congrArg Prod.snd (e.apply_symm_apply (0,x))

def pairUnits (R : Type) [CommRing R] :
    (Fin s → Rˣ) ≃* (Fin m → Rˣ) × (Fin t → Rˣ) where
  toFun x := (pushUnits R (selectOne e) x,pushUnits R (selectTwo e) x)
  invFun y := pushUnits R (blockOne e) y.1 * pushUnits R (blockTwo e) y.2
  map_mul' x y := Prod.ext (map_mul _ x y) (map_mul _ x y)
  left_inv x := by
    change pushUnits R (blockOne e) (pushUnits R (selectOne e) x) *
      pushUnits R (blockTwo e) (pushUnits R (selectTwo e) x) = x
    rw [← pushUnits_comp,← pushUnits_comp,← pushUnits_add,blocks_sum,pushUnits_id]
  right_inv := by
    rintro ⟨x,y⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := select_blocks e
    refine Prod.ext ?_ ?_
    · change pushUnits R (selectOne e) (pushUnits R (blockOne e) x * pushUnits R (blockTwo e) y) = x
      rw [map_mul,← pushUnits_comp,← pushUnits_comp,h₁,h₂,pushUnits_zero,pushUnits_id,mul_one]
    change pushUnits R (selectTwo e) (pushUnits R (blockOne e) x * pushUnits R (blockTwo e) y) = y
    rw [map_mul,← pushUnits_comp,← pushUnits_comp,h₃,h₄,pushUnits_zero,pushUnits_id,one_mul]

theorem pairUnits_apply (x : Fin s → Rˣ) : pairUnits e R x =
    (pushUnits R (selectOne e) x,pushUnits R (selectTwo e) x) := rfl

theorem pairUnits_symm (x : Fin m → Rˣ) (y : Fin t → Rˣ) :
    (pairUnits e R).symm (x,y) =
      pushUnits R (blockOne e) x * pushUnits R (blockTwo e) y := rfl

theorem pairUnits_natural (p : R →+* U) (x : Fin s → Rˣ) :
    ((fun i => Units.map p.toMonoidHom ((pairUnits e R x).1 i)),
      (fun i => Units.map p.toMonoidHom ((pairUnits e R x).2 i))) =
    pairUnits e U (fun i => Units.map p.toMonoidHom (x i)) :=
  Prod.ext (pushUnits_natural _ _ _) (pushUnits_natural _ _ _)

theorem pairUnits_symm_natural (p : R →+* U) (x : Fin m → Rˣ) (y : Fin t → Rˣ) :
    (fun i => Units.map p.toMonoidHom ((pairUnits e R).symm (x,y) i)) =
    (pairUnits e U).symm (fun i => Units.map p.toMonoidHom (x i),
      fun i => Units.map p.toMonoidHom (y i)) := by
  apply (pairUnits e U).injective
  rw [← pairUnits_natural,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

end
end PhaseTwo.Residual

