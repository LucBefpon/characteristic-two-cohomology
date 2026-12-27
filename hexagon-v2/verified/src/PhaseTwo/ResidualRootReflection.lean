import PhaseTwo.ResidualRootChamber

/-!
# Coroots and Weyl reflections of the fixed subgroup

A reflecting element in the residual subgroup acts trivially on
the inverted torus. Factoring the ambient torus therefore realizes
the dual images of the residual coroots as ambient coroots.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] 
    [CommRing A] [Algebra K A] 
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B} {ι : M.Hom G}
    {hs : Function.Surjective π} {D : M.Flag} {dM : D.Data}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}

variable [IsAlgClosed K]

theorem FixedBase.coroot (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    {a : F.P} (ha : a ∈ d.roots) (hw : w a = a) :
    d.coroot a = dualMap u (dM.coroot (u a)) := by
  have hb : u a ∈ dM.roots := (b.positive _).mpr ⟨a,ha,hw,rfl⟩
  obtain ⟨hm,x,hx⟩ := dM.reflection _ hb
  apply (d.reflection _ ha).unique
  refine ⟨by rw [dual_pair,hm],ι.point x,?_⟩
  intro t
  obtain ⟨q,z,he⟩ := p.product h (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
  have ht : t = pullPoints K u q * pullPoints K π z := by
    apply F.T.injective
    rw [map_mul,he,subtorus_at,subtorus_at]
  have hs' : π a = 0 := (h.kernel _).mpr hw
  have hc : character a t = character (u a) q := by
    rw [ht,character_mul,character_pull,character_pull,hs',character_zero,mul_one]
  have hcomm := swap (subtorus F.T hs) (((e.image _).mp ⟨x,rfl⟩).1)
    (show (subtorus F.T hs).τ z ∈ (subtorus F.T hs).τ.range from ⟨z,rfl⟩)
  have hconj : (ι.point x)⁻¹ * (subtorus F.T hu).τ q * ι.point x =
      F.T.τ (pullPoints K u q * (cocharacter (dualMap u (dM.coroot (u a)))
        (character a t))⁻¹) := by
    rw [subtorus_at,← b.placement q,← map_inv,← map_mul,← map_mul,hx,b.placement _,
      map_mul (pullPoints K u),map_inv (pullPoints K u),pull_cochar,hc]
  rw [he,← mul_assoc,mul_assoc _ ((subtorus F.T hs).τ z),hcomm,← mul_assoc,hconj,subtorus_at,
    ← map_mul F.T.τ]
  apply congrArg F.T.τ
  rw [mul_right_comm,← ht]

theorem FixedBase.pair (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    {a : F.P} (ha : a ∈ d.roots) (hw : w a = a) (x : F.P) :
    Lattice.pair x (d.coroot a) = Lattice.pair (u x) (dM.coroot (u a)) := by
  rw [b.coroot h p e ha hw,dual_pair]

theorem FixedBase.reflection (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    {a : F.P} (ha : a ∈ d.roots) (hw : w a = a) (x : F.P) :
    u (d.rootReflection a x) = dM.rootReflection (u a) (u x) := by
  rw [d.reflection_apply,dM.reflection_apply,b.pair h p e ha hw,map_sub,map_smul]

end
end PhaseTwo.Residual

