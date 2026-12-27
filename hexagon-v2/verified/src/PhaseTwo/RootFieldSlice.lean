import PhaseTwo.RootFieldWeight

/-! # The first coefficient outside the ground field gives a tangent vector -/
namespace PhaseTwo.RootField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
variable {n : ℕ}

theorem coeff_mul_slice {p q : L[X]} (hn : 0 < n)
    (hp : ∀ i < n, p.coeff i ∈ (algebraMap K L).range)
    (hq : ∀ i < n, q.coeff i ∈ (algebraMap K L).range)
    {u : L →ₗ[K] K} (hu : ∀ t, u (algebraMap K L t) = 0) :
    u ((p*q).coeff n) = u (p.coeff n * q.coeff 0) + u (p.coeff 0 * q.coeff n) := by
  have hd : (n,0) ∈ Finset.antidiagonal n := by simp
  rw [coeff_mul,map_sum,← Finset.add_sum_erase _ _ hd,Finset.sum_eq_single (0,n)]
  · rintro ⟨i,j⟩ hij he
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hij
    simp only [Finset.mem_antidiagonal] at hs
    simp only [ne_eq,Prod.mk.injEq] at hne he
    obtain ⟨x,hx⟩ := hp i (by omega)
    obtain ⟨y,hy⟩ := hq j (by omega)
    change u (p.coeff i * q.coeff j) = 0
    rw [← hx,← hy,← map_mul,hu]
  · exact fun h => (h (by simp [hn.ne,hn.ne'])).elim

def slice {P : G.Point L[X]} (h : ∀ x, (P.eval x).coeff 0 = algebraMap K L (G.ε x))
    (hn : 0 < n) (hi : ∀ i < n, ∀ x, (P.eval x).coeff i ∈ (algebraMap K L).range)
    {u : L →ₗ[K] K} (hu : ∀ t, u (algebraMap K L t) = 0) : G.lie :=
  ⟨Dual.ofLin G (u.comp (((lcoeff L n).restrictScalars K).comp P.eval.toLinearMap)),by
    intro x y
    change u ((P.eval (x*y)).coeff n) =
      G.ε x * u ((P.eval y).coeff n) + G.ε y * u ((P.eval x).coeff n)
    rw [map_mul,coeff_mul_slice hn (fun i h => hi i h x) (fun i h => hi i h y) hu,h,h,
      mul_comm _ (algebraMap K L (G.ε y)),← Algebra.smul_def,← Algebra.smul_def,
      map_smul,map_smul,smul_eq_mul,smul_eq_mul,add_comm]⟩

theorem slice_eval {P : G.Point L[X]} (h : ∀ x, (P.eval x).coeff 0 = algebraMap K L (G.ε x))
    (hn : 0 < n) (hi : ∀ i < n, ∀ x, (P.eval x).coeff i ∈ (algebraMap K L).range)
    {u : L →ₗ[K] K} (hu : ∀ t, u (algebraMap K L t) = 0) (x : A) :
    (slice h hn hi hu).val.lin x = u ((P.eval x).coeff n) := rfl

theorem rational_of_slice {P : G.Point L[X]}
    (h : ∀ x, (P.eval x).coeff 0 = algebraMap K L (G.ε x))
    (hn : 0 < n) (hi : ∀ i < n, ∀ x, (P.eval x).coeff i ∈ (algebraMap K L).range)
    (hz : ∀ (u : L →ₗ[K] K) (hu : ∀ t, u (algebraMap K L t) = 0), slice h hn hi hu = 0)
    (x : A) : (P.eval x).coeff n ∈ (algebraMap K L).range := by
  change (P.eval x).coeff n ∈ LinearMap.range (Algebra.linearMap K L)
  by_contra hx
  obtain ⟨u,hu,hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hk (t : K) : u (algebraMap K L t) = 0 := by
    apply (Submodule.mem_bot K).mp
    rw [← hv]
    exact ⟨_,LinearMap.mem_range_self (Algebra.linearMap K L) t,rfl⟩
  apply hu
  rw [← slice_eval h hn hi hk,hz u hk]
  rfl

end
end PhaseTwo.RootField

