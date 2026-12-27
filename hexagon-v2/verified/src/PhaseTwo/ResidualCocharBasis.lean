import PhaseTwo.ResidualCocharLifts

/-!
# An integral basis upstairs

The difference of a linear combination of the proposed basis has
coordinates (a,2b) in the inverted lattice. These coordinates detect
the last two summands, and the kernel is the full fixed lattice.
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
    {e : CharTwo.Lattice s ≃ₗ[ℤ] CharTwo.Lattice m × CharTwo.Lattice t}
    {u : CharTwo.Lattice m →ₗ[ℤ] F.Y}

def assemble (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (ρ : F.P →ₗ[ℤ] CharTwo.Lattice r)
    (e : CharTwo.Lattice s ≃ₗ[ℤ] CharTwo.Lattice m × CharTwo.Lattice t)
    (u : CharTwo.Lattice m →ₗ[ℤ] F.Y) :
    (CharTwo.Lattice r × CharTwo.Lattice m × CharTwo.Lattice t) →ₗ[ℤ] F.Y :=
  (torusDual ρ).coprod (u.coprod ((torusDual π).comp
    (e.symm.toLinearMap.comp (LinearMap.inr ℤ (CharTwo.Lattice m) (CharTwo.Lattice t)))))

theorem assemble_apply (x : CharTwo.Lattice r) (a : CharTwo.Lattice m) (b : CharTwo.Lattice t) :
    assemble π ρ e u (x,a,b) = dualMap ρ x + u a + dualMap π (e.symm (0,b)) :=
  (add_assoc _ _ _).symm

theorem difference_assemble (h : Anti F w n hs) (p : Plus F w n hρ)
    (hu : ∀ a, u a - dualMap w.toLinearMap (u a) = dualMap π (e.symm (a,0)))
    (x : CharTwo.Lattice r) (a : CharTwo.Lattice m) (b : CharTwo.Lattice t) :
    assemble π ρ e u (x,a,b) - dualW (F := F) w (assemble π ρ e u (x,a,b)) =
      dualMap π (e.symm (a,b+b)) := by
  rw [assemble_apply,map_add,map_add,dualW_apply,dualW_apply,dualW_apply,
    p.dual_fixed,h.dual_neg p.involutive]
  have he : dualMap π (e.symm (a,b+b)) = dualMap π (e.symm (a,0)) +
      (dualMap π (e.symm (0,b)) + dualMap π (e.symm (0,b))) := by
    let l := (torusDual π).comp e.symm.toLinearMap
    change l (a,b+b) = l (a,0) + (l (0,b) + l (0,b))
    rw [← map_add,← map_add]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
  rw [he,← hu]
  abel

theorem assemble_injective (h : Anti F w n hs) (p : Plus F w n hρ)
    (hu : ∀ a, u a - dualMap w.toLinearMap (u a) = dualMap π (e.symm (a,0))) :
    Function.Injective (assemble π ρ e u) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,a,b⟩ hz
  have he := difference_assemble h p hu x a b
  rw [hz,map_zero,sub_zero] at he
  have hk : e.symm (a,b+b) = 0 := dual_injective hs (he.symm.trans (map_zero _).symm)
  have hq : (a,b+b) = (0,0) := e.symm.injective (hk.trans (map_zero _).symm)
  have ha : a = 0 := congrArg Prod.fst hq
  have hb : b = 0 := by
    have hh : b+b = 0 := congrArg Prod.snd hq
    exact (smul_eq_zero.mp ((two_smul ℤ b).trans hh)).resolve_left (by decide)
  subst a
  subst b
  rw [assemble_apply,map_zero,add_zero,show (0,0) = (0 : CharTwo.Lattice m × CharTwo.Lattice t)
    from rfl,map_zero,← torusDual_apply π,map_zero,add_zero] at hz
  have hx : x = 0 := dual_injective hρ (hz.trans (map_zero _).symm)
  subst x
  rfl

theorem assemble_surjective (h : Anti F w n hs) (p : Plus F w n hρ)
    (hu : ∀ a, u a - dualMap w.toLinearMap (u a) = dualMap π (e.symm (a,0)))
    (he : ∀ x : CharTwo.Lattice s, (∃ y : F.Y, y - dualMap w.toLinearMap y = dualMap π x) ↔
      ∃ b, (e x).2 = b+b) :
    Function.Surjective (assemble π ρ e u) := by
  intro y
  let v := dualW (F := F) w
  have hy : y - v y ∈ (torusDual π).range := by
    rw [h.dual_range p.involutive]
    exact sub_apply_mem_antiFixed v (dualW_involutive p.involutive) y
  obtain ⟨z,hz⟩ := hy
  obtain ⟨b,hb⟩ := (he z).mp ⟨y,hz.symm⟩
  let a := (e z).1
  have hz' : e.symm (a,b+b) = z := by rw [← hb]; exact e.symm_apply_apply z
  let q := assemble π ρ e u (0,a,b)
  have hq : q - v q = y - v y := (difference_assemble h p hu 0 a b).trans
    (by rw [hz']; exact hz)
  have hx : y - q ∈ (torusDual ρ).range := by
    rw [p.dual_range,mem_fixedLattice,map_sub]
    change v y - v q = y - q
    calc
      _ = (q - v q) - (y - v y) + (y - q) := by abel
      _ = y - q := by rw [hq,sub_self,zero_add]
  obtain ⟨x,hx'⟩ := hx
  refine ⟨(x,a,b),?_⟩
  change torusDual ρ x + (u a + dualMap π (e.symm (0,b))) = y
  have heq : q = u a + dualMap π (e.symm (0,b)) := by
    unfold q
    rw [assemble_apply,← torusDual_apply ρ,map_zero,zero_add]
  rw [← heq,hx',sub_add_cancel]

theorem Plus.cocharacters (h : Anti F w n hs) (p : Plus F w n hρ) :
    Nonempty (CocharacterForm F w π ρ) := by
  obtain ⟨e,he⟩ := h.coordinates p.involutive
  obtain ⟨u,z,hu,hz⟩ := p.lifts e he
  let l := LinearEquiv.ofBijective (assemble π ρ e u)
    ⟨assemble_injective h p hu,assemble_surjective h p hu he⟩
  exact ⟨⟨e,u,z,hu,hz,l,assemble_apply⟩⟩

end
end PhaseTwo.Residual

