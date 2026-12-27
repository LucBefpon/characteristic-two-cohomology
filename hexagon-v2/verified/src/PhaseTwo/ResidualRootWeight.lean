import PhaseTwo.ResidualRootTorus

/-!
# Lifting residual weights through the fixed subgroup

Projection to a nonzero component for the ambient torus identifies a
unique extending character trivial on the inverted torus. The original
vector has this weight, since the two tori generate on points.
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

variable {T : M.Torus r} {a : F.P} {b : CharTwo.Lattice r} {v : M.lie}

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem Placed.weight (ht : Placed F ρ ι T) (hc : ι.ClosedImmersion)
    (ha : F.T.Weight a (ι.tangent v)) : T.Weight (ρ a) v := by
  intro t
  apply ι.inj_tangent hc
  rw [Hom.adjoint_map,ht t,ha,character_pull,map_smul]

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem Placed.weight_at (ht : Placed F ρ ι T) (hv : T.Weight b v)
    (hρ : Function.Surjective ρ) : (subtorus F.T hρ).Weight b (ι.tangent v) := by
  intro t
  rw [subtorus_at,← ht t,← Hom.adjoint_map,hv,map_smul]

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem restrict_weight (hρ : Function.Surjective ρ) {x : G.lie}
    (hx : F.T.Weight a x) : (subtorus F.T hρ).Weight (ρ a) x := by
  intro t
  rw [subtorus_at,hx,character_pull]

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem FixedEmbedding.central_weight (e : FixedEmbedding F n hs ι)
    (sep : M.separating) (v : M.lie) :
    (subtorus F.T hs).Weight 0 (ι.tangent v) := by
  have h : ι.tangent v ∈ subgroupLie (ι.point (R := K)).range := by
    intro a ha
    have he : ι.pull a = 0 := sep fun x => (ha _ ⟨x,rfl⟩).trans (map_zero _).symm
    rw [Hom.tangent_apply,he,map_zero]
  have h' : (ι.point (R := K)).range ≤ transverse (subtorus F.T hs) :=
    fun x hx => ((e.image x).mp hx).1
  intro t
  rw [character_zero,Units.val_one,one_smul]
  exact centralizer_ad (Hull.lie_le ((h'.trans ((subtorus F.T hs).central_commutes _))) h)
    (show (subtorus F.T hs).τ t ∈ (subtorus F.T hs).τ.range from ⟨t,rfl⟩)

theorem proj_restrict (d : F.Data) {x : G.lie} (hρ : Function.Surjective ρ)
    (h : (subtorus F.T hρ).Weight b x) (hn : d.weightProj a x ≠ 0) : ρ a = b := by
  apply (restrict_weight hρ (d.weightProj_weight a x)).unique _ hn
  intro t
  rw [subtorus_at,← d.weightProj_torus,← subtorus_at _ hρ,h t,map_smul]

theorem FixedEmbedding.full_weight (d : F.Data) (p : Plus F w n hρ) (h : Anti F w n hs)
    (e : FixedEmbedding F n hs ι) (ht : Placed F ρ ι T) (sep : M.separating)
    (hv : T.Weight b v) (hne : v ≠ 0) :
    ∃! a : F.P, ρ a = b ∧ π a = 0 ∧ F.T.Weight a (ι.tangent v) := by
  have hne' : ι.tangent v ≠ 0 :=
    fun hz => hne (ι.inj_tangent e.closed (hz.trans (map_zero _).symm))
  obtain ⟨a,ha⟩ : ∃ a, d.weightProj a (ι.tangent v) ≠ 0 := by
    by_contra! he
    exact hne' (d.weightProj_induction ⊥ (fun i => he i))
  have h₁ := ht.weight_at hv hρ
  have h₂ := e.central_weight sep v
  have ha₁ := proj_restrict d hρ h₁ ha
  have ha₂ := proj_restrict d hs h₂ ha
  refine ⟨a,⟨ha₁,ha₂,?_⟩,?_⟩
  · intro t
    obtain ⟨u,z,he⟩ := p.product h (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
    have ht' : t = pullPoints K ρ u * pullPoints K π z := by
      apply F.T.injective
      rw [map_mul,he,subtorus_at,subtorus_at]
    rw [he,localAd_mul,h₂ z,character_zero,Units.val_one,one_smul,h₁ u,ht',character_mul,character_pull,character_pull,ha₁,ha₂,
      character_zero,mul_one]
  · rintro c ⟨hc,hc',_⟩
    apply p.injective h
    exact Prod.ext (hc.trans ha₁.symm) (hc'.trans ha₂.symm)

end
end PhaseTwo.Residual

