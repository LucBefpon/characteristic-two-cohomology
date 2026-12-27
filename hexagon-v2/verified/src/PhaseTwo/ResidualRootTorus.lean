import PhaseTwo.ResidualRootEmbedding

/-!
# The maximal torus of the residual fixed group
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B} {ι : M.Hom G}
    {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

def Placed (F : G.Flag) (ρ : F.P →ₗ[ℤ] CharTwo.Lattice r)
    (ι : M.Hom G) (T : M.Torus r) : Prop :=
  ∀ t, ι.point (T.τ t) = F.T.τ (pullPoints K ρ t)

variable {T : M.Torus r}

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem Placed.range (hc : ι.ClosedImmersion) (ht : Placed F ρ ι T)
    (hρ : Function.Surjective ρ) {x : M.Point K} :
    ι.point x ∈ (subtorus F.T hρ).τ.range ↔ x ∈ T.τ.range := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,hc.injective ((ht t).trans ((subtorus_at F.T hρ t).symm.trans h))⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,(subtorus_at F.T hρ t).trans (ht t).symm⟩

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem FixedEmbedding.torus (e : FixedEmbedding F n hs ι) (p : Plus F w n hρ) :
    ∃ T : M.Torus r, Placed F ρ ι T := by
  have hm : (subtorus F.T hρ).τ.range ≤ ι.point.range := by
    rw [p.fixed]
    intro x hx
    exact (e.image x).mpr ⟨torus_subcentral F.T hs hx.1,fixed_iff.mp hx.2⟩
  obtain ⟨T,ht⟩ := lift_torus e.closed hm
  exact ⟨T,fun t => (ht t).trans (subtorus_at F.T hρ t)⟩

theorem FixedEmbedding.maximal (red : G.Reductive) (d : F.Data)
    (e : FixedEmbedding F n hs ι) (p : Plus F w n hρ) (h : Anti F w n hs)
    (ht : Placed F ρ ι T) : T.Maximal := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  intro k W hw
  apply le_antisymm _ hw
  rintro _ ⟨u,rfl⟩
  obtain ⟨hx,hx'⟩ := (e.image _).mp ⟨W.τ u,rfl⟩
  apply (ht.range e.closed hρ).mp
  rw [p.fixed]
  refine ⟨fixed_regular red F.T rank.central (regular_line rank.support) ?_,fixed_iff.mpr hx'⟩
  intro t
  obtain ⟨a,b,he⟩ := p.product h (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
  have ha : (subtorus F.T hρ).τ a = ι.point (T.τ a) :=
    (subtorus_at F.T hρ a).trans (ht a).symm
  have hcomm : ι.point (W.τ u) * ι.point (T.τ a) = ι.point (T.τ a) * ι.point (W.τ u) := by
    obtain ⟨v,hv⟩ := hw (show T.τ a ∈ T.τ.range from ⟨a,rfl⟩)
    rw [← hv,← map_mul,← map_mul,← map_mul,← map_mul,mul_comm u v]
  rw [he,ha,← mul_assoc,hcomm,mul_assoc,mul_assoc,swap _ hx (show (subtorus F.T hs).τ b ∈
    (subtorus F.T hs).τ.range from ⟨b,rfl⟩)]

end
end PhaseTwo.Residual

