import PhaseTwo.ResidualRootNested

/-!
# Nested representatives by involutions

The torus translation in the representative may be removed by
conjugation inside the inverted torus, using surjectivity of squaring
on geometric points. The remaining image is a commuting product.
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

variable [IsAlgClosed K] {n' : G.Point K}

omit [IsAlgClosed K] in
theorem FixedEmbedding.commutes (e : FixedEmbedding F n hs ι) (m : M.Point K) :
    ι.point m * n = n * ι.point m := by
  have h := ((e.image _).mp ⟨m,rfl⟩).2
  simpa only [mul_assoc,mul_inv_cancel_left] using congrArg (n * ·) h

theorem FixedEmbedding.conjugate (h : Anti F w n hs) (e : FixedEmbedding F n hs ι)
    {m : M.Point K} {t : G.Point K} (ht : t ∈ (subtorus F.T hs).τ.range)
    (he : n⁻¹*n' = ι.point m * t) :
    ∃ a ∈ (subtorus F.T hs).τ.range, a*n'*a⁻¹ = n * ι.point m := by
  let S := subtorus F.T hs
  obtain ⟨a,ha,hz⟩ := S.pow_surjective (M := 2) (by decide) ht
  have h₁ : a*n = n*a⁻¹ := by
    simpa only [mul_assoc,mul_inv_cancel_left] using congrArg (n * ·) (h.inverse a ha)
  have h₂ := swap S (((e.image _).mp ⟨m,rfl⟩).1) (S.τ.range.inv_mem ha)
  have h₃ : n' = n * (ι.point m * t) := by rw [← he,mul_inv_cancel_left]
  refine ⟨a,ha,?_⟩
  rw [h₃,← mul_assoc,h₁,mul_assoc n,← mul_assoc a⁻¹,h₂,← hz,sq]
  group

omit [IsAlgClosed K] in
theorem FixedEmbedding.involution (e : FixedEmbedding F n hs ι)
    (hi : n^2 = 1) {m : M.Point K} (he : (n * ι.point m)^2 = 1) : m^2 = 1 := by
  have hc : Commute n (ι.point m) := (e.commutes m).symm
  rw [hc.mul_pow,hi,one_mul] at he
  exact e.closed.injective (by rw [map_pow,map_one,he] : ι.point (m^2) = ι.point 1)

variable [CharP K 2] [Algebra.FiniteType K A]
    {w' : F.P ≃ₗ[ℤ] F.P} {s' : ℕ}
    {π' : F.P →ₗ[ℤ] CharTwo.Lattice s'} {hs' : Function.Surjective π'}

theorem FixedBase.nested_involution (red : G.Reductive)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    (hn' : F.Implements n' w'.toLinearMap) (hi' : n'^2 = 1) (h' : Anti F w' n' hs')
    (hle : (subtorus F.T hs).τ.range ≤ (subtorus F.T hs').τ.range) :
    ∃ (m : M.Point K) (a : G.Point K) (v : D.P ≃ₗ[ℤ] D.P),
      a ∈ (subtorus F.T hs).τ.range ∧ a*n'*a⁻¹ = n * ι.point m ∧ m^2 = 1 ∧
      F.Implements (ι.point m) (w'.trans w.symm).toLinearMap ∧
      D.Implements m v.toLinearMap ∧ ∀ c, u (w.symm (w' c)) = v (u c) := by
  obtain ⟨m,t,v,ht,he,hm,hv,hv'⟩ := b.nested red hn hi h p e hn' h' hle
  obtain ⟨a,ha,ha'⟩ := e.conjugate h ht he
  refine ⟨m,a,v,ha,ha',e.involution hi ?_,hm,hv,hv'⟩
  rw [← ha',conj_pow,hi',mul_one,mul_inv_cancel]

end
end PhaseTwo.Residual

