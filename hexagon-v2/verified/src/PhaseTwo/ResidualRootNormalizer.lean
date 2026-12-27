import PhaseTwo.ResidualRootProjection
import CharTwo.SymbolTorusNormalizer

/-!
# Lifting Weyl elements of the residual fixed group

Conjugation preserves the fixed torus, and the image of the fixed
group centralizes the inverted torus. On characters these determine
the ambient Weyl action uniquely.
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

variable {x : M.Point K} {v : D.P ≃ₗ[ℤ] D.P} {g : F.P ≃ₗ[ℤ] F.P}

variable [IsAlgClosed K]

theorem FixedBase.normalizes (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    (hx : D.Implements x v.toLinearMap) {y : G.Point K} (hy : y ∈ F.T.τ.range) :
    (ι.point x)⁻¹ * y * ι.point x ∈ F.T.τ.range := by
  obtain ⟨a,c,he⟩ := p.product h hy
  obtain ⟨a',ha',_⟩ := hx a
  have hcomm := swap (subtorus F.T hs) (((e.image _).mp ⟨x,rfl⟩).1)
    (show (subtorus F.T hs).τ c ∈ (subtorus F.T hs).τ.range from ⟨c,rfl⟩)
  have hconj : (ι.point x)⁻¹ * (subtorus F.T hu).τ a * ι.point x =
      F.T.τ (pullPoints K u a') := by
    rw [subtorus_at,← b.placement a,← map_inv,← map_mul,← map_mul,ha',b.placement _]
  rw [he,← mul_assoc,mul_assoc _ ((subtorus F.T hs).τ c),hcomm,← mul_assoc,hconj,
    subtorus_at,← map_mul F.T.τ]
  exact ⟨_,rfl⟩

theorem FixedBase.action (b : FixedBase d w ι dM u)
    (hx : D.Implements x v.toLinearMap) (hg : F.Implements (ι.point x) g.toLinearMap)
    (a : F.P) : u (g a) = v (u a) := by
  by_contra hne
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  obtain ⟨q,hq,hq'⟩ := hx t
  obtain ⟨z,hz,hz'⟩ := hg (pullPoints K u t)
  have he : pullPoints K u q = z := by
    apply F.T.injective
    rw [← hz,← b.placement t,← map_inv,← map_mul,← map_mul,hq,b.placement _]
  apply ht
  rw [← character_pull]
  exact (hz' a).trans ((by rw [← he,character_pull] : character a z = character (u a) q).trans
    (hq' (u a)).symm)

theorem FixedEmbedding.anti_action (e : FixedEmbedding F n hs ι)
    (hg : F.Implements (ι.point x) g.toLinearMap) (a : F.P) : π (g a) = π a := by
  by_contra hne
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  obtain ⟨z,hz,hz'⟩ := hg (pullPoints K π t)
  have hcomm := swap (subtorus F.T hs) (((e.image _).mp ⟨x,rfl⟩).1)
    (show (subtorus F.T hs).τ t ∈ (subtorus F.T hs).τ.range from ⟨t,rfl⟩)
  have he : pullPoints K π t = z := by
    apply F.T.injective
    rw [← hz,← subtorus_at F.T hs t,mul_assoc,hcomm,inv_mul_cancel_left]
  apply ht
  rw [← character_pull]
  exact (hz' a).trans (by rw [← he,character_pull])

theorem FixedBase.normalizer (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    (hx : D.Implements x v.toLinearMap) :
    ∃ g : F.P ≃ₗ[ℤ] F.P, F.Implements (ι.point x) g.toLinearMap ∧
      (∀ a, u (g a) = v (u a)) ∧ ∀ a, π (g a) = π a := by
  have hm (y) : y ∈ F.T.τ.range ↔ (ι.point x)⁻¹ * y * ι.point x ∈ F.T.τ.range := by
    refine ⟨b.normalizes h p e hx,fun hy => ?_⟩
    have hc := b.normalizes h p e hx.inv_equiv hy
    rwa [map_inv,inv_inv,mul_assoc _ y,mul_inv_cancel_left,mul_inv_cancel_right] at hc
  obtain ⟨g,hg,_⟩ := F.normalizer_action hm
  exact ⟨g,hg,b.action hx hg,e.anti_action hg⟩

end
end PhaseTwo.Residual

