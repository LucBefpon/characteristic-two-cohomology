import PhaseTwo.ResidualRootCentralizer
import PhaseTwo.RepNormalizer

/-!
# Restricting a relative Weyl element to the fixed group

Any normalizer acting trivially on the inverted torus has a
representative in M, unique up to the residual torus. In particular
this holds for the relative element of two nested involutions.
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

variable {x : M.Point K} {g : F.P ≃ₗ[ℤ] F.P}

theorem FixedBase.torus_iff (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u) :
    ι.point x ∈ F.T.τ.range ↔ x ∈ D.T.τ.range := by
  rw [← b.placement.range e.closed hu,p.fixed]
  exact ⟨fun hx => ⟨hx,fixed_iff.mpr ((e.image _).mp ⟨x,rfl⟩).2⟩,fun hx => hx.1⟩

theorem normalize_torus (hx : F.Implements n g.toLinearMap) (t : G.Point K) :
    t ∈ F.T.τ.range ↔ n⁻¹*t*n ∈ F.T.τ.range := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,hz,_⟩ := hx y
    exact ⟨z,hz.symm⟩
  rintro ⟨y,hy⟩
  obtain ⟨z,hz,_⟩ := hx.inv_equiv y
  rw [inv_inv,hy,mul_assoc _ t,mul_inv_cancel_left,mul_inv_cancel_right] at hz
  exact ⟨z,hz.symm⟩

variable [IsAlgClosed K]

theorem FixedBase.restrict (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    (hg : F.Implements (ι.point x) g.toLinearMap) :
    ∃ v : D.P ≃ₗ[ℤ] D.P, D.Implements x v.toLinearMap ∧
      ∀ a, u (g a) = v (u a) := by
  have ht (t) : t ∈ D.T.τ.range ↔ x⁻¹*t*x ∈ D.T.τ.range := by
    rw [← b.torus_iff p e,← b.torus_iff p e,map_mul,map_mul,map_inv]
    exact normalize_torus hg _
  obtain ⟨v,hv,_⟩ := D.normalizer_action ht
  exact ⟨v,hv,b.action hv hg⟩

variable [CharP K 2] [Algebra.FiniteType K A]

theorem FixedEmbedding.product (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (h : Anti F w n hs) (e : FixedEmbedding F n hs ι)
    {y : G.Point K} (hy : y ∈ transverse (subtorus F.T hs)) :
    ∃ (m : M.Point K) (t : G.Point K), t ∈ (subtorus F.T hs).τ.range ∧
      y = ι.point m * t := by
  let S := subtorus F.T hs
  let φ := conjugate n
  obtain ⟨t,ht,he⟩ := S.pow_surjective (M := 2) (by decide) ((h.commutator red d hn hi hy).2)
  have hyt : φ.point y * t^2 = y := by rw [he]; exact mul_inv_cancel_left _ _
  have hfix : n⁻¹*(y*t⁻¹)*n = y*t⁻¹ := by
    rw [← conjugate_at]
    change φ.point (y*t⁻¹) = y*t⁻¹
    have hi' : φ.point t = t⁻¹ := (conjugate_at n t).trans (h.inverse t ht)
    rw [map_mul,map_inv,hi',inv_inv]
    conv_rhs => rw [← hyt,sq]
    group
  have hmem : y*t⁻¹ ∈ S.central ⊤ := Subgroup.mul_mem _ hy
    (Subgroup.inv_mem _ (S.le_central le_top ht))
  obtain ⟨m,hm⟩ := (e.image _).mpr ⟨hmem,hfix⟩
  exact ⟨m,t,ht,by rw [hm,inv_mul_cancel_right]⟩

theorem FixedBase.representative (red : G.Reductive)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    {y : G.Point K} (hy : F.Implements y g.toLinearMap) (hg : ∀ a, π (g a) = π a) :
    ∃ (m : M.Point K) (t : G.Point K) (v : D.P ≃ₗ[ℤ] D.P),
      t ∈ (subtorus F.T hs).τ.range ∧ y = ι.point m * t ∧
      F.Implements (ι.point m) g.toLinearMap ∧ D.Implements m v.toLinearMap ∧
      ∀ a, u (g a) = v (u a) := by
  obtain ⟨m,t,ht,he⟩ := e.product red d hn hi h (normalizer_mem red d hs hy hg)
  have ht' : t ∈ F.T.τ.range := by
    obtain ⟨z,rfl⟩ := ht
    exact ⟨_,(subtorus_at F.T hs z).symm⟩
  have hm := implements_mul_torus hy (F.T.τ.range.inv_mem ht')
  rw [he,mul_inv_cancel_right] at hm
  obtain ⟨v,hv,hv'⟩ := b.restrict p e hm
  exact ⟨m,t,v,ht,he,hm,hv,hv'⟩

variable {w' : F.P ≃ₗ[ℤ] F.P} {n' : G.Point K} {s' : ℕ}
    {π' : F.P →ₗ[ℤ] CharTwo.Lattice s'} {hs' : Function.Surjective π'}

theorem FixedBase.nested (red : G.Reductive)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    (hn' : F.Implements n' w'.toLinearMap) (h' : Anti F w' n' hs')
    (hle : (subtorus F.T hs).τ.range ≤ (subtorus F.T hs').τ.range) :
    ∃ (m : M.Point K) (t : G.Point K) (v : D.P ≃ₗ[ℤ] D.P),
      t ∈ (subtorus F.T hs).τ.range ∧ n⁻¹*n' = ι.point m * t ∧
      F.Implements (ι.point m) (w'.trans w.symm).toLinearMap ∧
      D.Implements m v.toLinearMap ∧ ∀ a, u (w.symm (w' a)) = v (u a) := by
  have hy : F.Implements (n⁻¹*n') (w'.trans w.symm).toLinearMap := hn.inv_equiv.mul hn'
  refine b.representative red hn hi h p e hy (fixed_restriction hs hy ?_)
  intro t ht
  have hg : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have h₁ := h.inverse t ht
  rw [hg] at h₁
  rw [hg,mul_inv_rev,hg]
  calc
    _ = n'⁻¹*(n*t*n)*n' := by group
    _ = t := by rw [h₁,h'.inverse _ (Subgroup.inv_mem _ (hle ht)),inv_inv]

end
end PhaseTwo.Residual

