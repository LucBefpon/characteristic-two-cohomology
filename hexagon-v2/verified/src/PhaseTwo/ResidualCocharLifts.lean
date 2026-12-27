import PhaseTwo.ResidualCocharIndex

/-!
# Lifts and the fixed part of their doubles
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

variable {m t : ℕ} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

theorem lattice_lift (f : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice r)
    (g : CharTwo.Lattice m →ₗ[ℤ] CharTwo.Lattice r) (hg : ∀ x, g x ∈ f.range) :
    ∃ u : CharTwo.Lattice m →ₗ[ℤ] CharTwo.Lattice s, ∀ x, f (u x) = g x := by
  obtain ⟨u,hu⟩ := Module.projective_lifting_property f.rangeRestrict
    (g.codRestrict f.range hg) f.surjective_rangeRestrict
  exact ⟨u,fun x => congrArg Subtype.val (LinearMap.congr_fun hu x)⟩

theorem Plus.lift_double (p : Plus F w n hρ)
    (u : CharTwo.Lattice m →ₗ[ℤ] F.Y) :
    ∃ z : CharTwo.Lattice m →ₗ[ℤ] CharTwo.Lattice r, ∀ a,
      dualMap ρ (z a) = u a + dualMap w.toLinearMap (u a) := by
  let v := torusDual w.toLinearMap
  refine lattice_lift (torusDual ρ) (u+v.comp u) ?_
  intro a
  rw [p.dual_range,mem_fixedLattice]
  change dualW (F := F) w (u a + dualW (F := F) w (u a)) = u a + dualW (F := F) w (u a)
  rw [map_add,dualW_involutive p.involutive (u a),add_comm]

theorem Plus.lifts (p : Plus F w n hρ)
    (e : CharTwo.Lattice s ≃ₗ[ℤ] CharTwo.Lattice m × CharTwo.Lattice t)
    (he : ∀ x : CharTwo.Lattice s, (∃ y : F.Y, y - dualMap w.toLinearMap y = dualMap π x) ↔
      ∃ b, (e x).2 = b+b) :
    ∃ (u : CharTwo.Lattice m →ₗ[ℤ] F.Y) (z : CharTwo.Lattice m →ₗ[ℤ] CharTwo.Lattice r),
      (∀ a, u a - dualMap w.toLinearMap (u a) = dualMap π (e.symm (a,0))) ∧
      ∀ a, u a + u a = dualMap ρ (z a) + dualMap π (e.symm (a,0)) := by
  let f := (LinearMap.id : F.Y →ₗ[ℤ] F.Y) - torusDual w.toLinearMap
  let c := e.symm.toLinearMap.comp (LinearMap.inl ℤ (CharTwo.Lattice m) (CharTwo.Lattice t))
  have h (x) : (torusDual π).comp c x ∈ f.range := by
    change dualMap π (e.symm (x,0)) ∈ f.range
    exact (he _).mpr ⟨0,by rw [e.apply_symm_apply,add_zero]⟩
  obtain ⟨u,hu⟩ := lattice_lift f ((torusDual π).comp c) h
  have hu' (a) : u a - dualMap w.toLinearMap (u a) = dualMap π (e.symm (a,0)) := hu a
  obtain ⟨z,hz⟩ := p.lift_double u
  refine ⟨u,z,hu',fun a => ?_⟩
  rw [hz,← hu']
  abel

end
end PhaseTwo.Residual

