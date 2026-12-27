import PhaseTwo.ManuscriptLateDerivedRoots

/-! # Corollary 12.5, Cartan rows of the commutator subgroup -/
namespace PhaseTwo.ManuscriptLate.Classical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Residual PhaseTwo.Rep
open CharTwo.Vertex CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {L : AffineGroup K B} {ι : L.Hom G}
    {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {r : ℕ} {T : L.Torus r} {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
    [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem character_on_center (red : G.Reductive) {a : F.P} (ha : a ∈ d.roots)
    {z : TorusPoints K F.rank} (hz : F.T.τ z ∈ Subgroup.center (G.Point K)) :
    character a z = 1 := by
  obtain ⟨_,v,_,hv,hw⟩ := (d.positive a).mp ha
  have h : localAd (F.T.τ z) v = v := by
    apply Subtype.ext
    apply Dual.ext
    intro u
    rw [localAd,Hom.tangent_apply]
    apply congrArg v.val.lin
    apply G.separating_of_smooth red.smooth
    intro g
    rw [localAd_pull,← Subgroup.mem_center_iff.mp hz g,mul_inv_cancel_right]
  apply Units.ext
  exact smul_left_injective K hv ((hw z).symm.trans (h.trans (one_smul _ _).symm))

variable {u : F.P →ₗ[ℤ] J.P}

theorem Placement.coroot (p : Placement d ι J.T u) (red : G.Reductive)
    {a : F.P} (ha : a ∈ d.roots) (hb : u a ∈ e.roots) :
    d.coroot a = dualMap u (e.coroot (u a)) := by
  obtain ⟨hm,x,hx⟩ := e.reflection _ hb
  apply (d.reflection _ ha).unique
  refine ⟨by rw [dual_pair,hm],ι.point x,?_⟩
  intro t
  obtain ⟨q,z,he,hz⟩ := p.product red t
  have hc : character a t = character (u a) q := by
    rw [he,character_mul,character_pull,character_on_center red ha hz,mul_one]
  have hconj : (ι.point x)⁻¹ * F.T.τ (pullPoints K u q) * ι.point x =
      F.T.τ (pullPoints K u q * (cocharacter (dualMap u (e.coroot (u a)))
        (character a t))⁻¹) := by
    rw [← p.placed q,← map_inv,← map_mul,← map_mul,hx,p.placed _,
      map_mul (pullPoints K u),map_inv (pullPoints K u),pull_cochar,hc]
  rw [he,map_mul F.T.τ,← mul_assoc,mul_assoc _ (F.T.τ z),
    ← Subgroup.mem_center_iff.mp hz (ι.point x),← mul_assoc,hconj,← map_mul F.T.τ]
  apply congrArg F.T.τ
  rw [mul_right_comm,← he]

variable [Algebra.FiniteType K B]

theorem derived_type (red : G.Reductive) (redL : L.Reductive)
    (h : ι.ClosedImmersion) (hi : (ι.point (R := K)).range = _root_.commutator (G.Point K))
    (hd : TypeAC d) : TypeACOnly L := by
  obtain ⟨_,_,_,p⟩ := placement red d h hi
  obtain ⟨J,e,u,q,hr⟩ := p.chamber red redL
  apply (DRefine.type_only redL e).mpr
  apply transport (root_structure K G red F d).1.support (root_structure K L redL J e).1.support
    u hr (q.injective red) (q.reflects_sum red) _ hd
  intro a b hb
  have hbr : u b ∈ e.roots := hr ▸ Finset.mem_image_of_mem u hb
  rw [q.coroot red hb hbr,dual_pair]

end
end PhaseTwo.ManuscriptLate.Classical
