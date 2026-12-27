import PhaseTwo.SpanFourth

/-! # A fourth root of the principal-minor kernel along the orbit -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {red : G.Reductive} (P : Packet red d x) {f : A} {n : G.Point K}

omit [IsAlgClosed K] [Algebra.FiniteType K A] [CharP K 2] in
theorem expansion4 (n : G.Point K) (f : A) :
    ∃ (S : Finset (A × A)) (u v : A × A → A), ∀ y z,
      kernel4 f (point n y) (point n z) = ∑ i ∈ S, ρ n (u i) y * ρ n (v i) z := by
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (G.Δ f)
  refine ⟨S,fun i => i.1*f^3,fun i => i.2*f^3,fun y z => ?_⟩
  rw [kernel4,Point.mul_eval,hS,map_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  dsimp only
  rw [Algebra.TensorProduct.productMap_apply_tmul,ρ_apply,ρ_apply,map_mul,map_mul,map_pow,map_pow]
  ring

include P in
theorem Packet.kernel4_expansion (he : Fourth d (orbitSpan x.val) lam) (hd : d.Dominant lam)
    (hf : F.Minor lam f) :
    let n := (expPoint red x).val
    ∃ (S : Finset (A × A)) (u v : A × A → A), ∀ y z,
      kernel4 f (point n y) (point n z) =
        (∑ i ∈ S, ρ n (u i) y * ρ n (v i) z)^4 := by
  intro n
  obtain ⟨S,u,v,h⟩ := expansion4 n f
  obtain ⟨q,hq⟩ := fourth_projection n
  have h₁ (y z : Tests G) :
      kernel4 f (point n y) (point n z) = ∑ i ∈ S, (ρ n (q (u i)) y)^4 * ρ n (v i) z := by
    obtain ⟨r,hr⟩ := P.fourth_right_value he hd hf z
    rw [h]
    exact hq S u (fun i => ρ n (v i) z) r (fun y => (hr y).trans (h y z)) y
  refine ⟨S,q ∘ u,q ∘ v,fun y z => ?_⟩
  obtain ⟨r,hr⟩ := P.fourth_left_value he hd hf y
  have h₂ := hq S v (fun i => (ρ n (q (u i)) y)^4) r (fun z => by
    refine (hr z).trans ((h₁ y z).trans ?_)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _) z
  rw [h₁,fourth_sum]
  simp only [Function.comp_apply,mul_pow]
  simpa only [mul_comm] using h₂

omit [IsAlgClosed K] in
theorem fourth_inj {u v : K} (h : u^4 = v^4) : u = v := by
  rw [show 4 = (2 : ℕ)*2 from rfl,pow_mul,pow_mul] at h
  exact frobenius_inj K 2 (frobenius_inj K 2 h)

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem axes4 {S : Finset (A × A)} {u v : A × A → A} (hf : G.ε f = 1)
    (h : ∀ y z, kernel4 f (point n y) (point n z) =
      (∑ i ∈ S, ρ n (u i) y * ρ n (v i) z)^4) :
    ρ n f = ρ n (∑ i ∈ S, G.ε (u i) • v i) ∧
      ρ n f = ρ n (∑ i ∈ S, G.ε (v i) • u i) := by
  constructor
  · funext y
    apply fourth_inj
    have he := h none y
    rw [kernel4,point,one_mul,Point.one_eval,Algebra.algebraMap_self_apply,hf,one_pow,mul_one,
      mul_comm,← pow_succ] at he
    simpa only [ρ_none,ρ_apply,point,Point.one_eval,Algebra.algebraMap_self_apply,map_sum,
      map_smul,smul_eq_mul] using he
  funext y
  apply fourth_inj
  have he := h y none
  rw [kernel4,point,mul_one,Point.one_eval,Algebra.algebraMap_self_apply,hf,one_pow,mul_one,
    mul_comm,← pow_succ] at he
  simpa only [ρ_none,ρ_apply,point,Point.one_eval,Algebra.algebraMap_self_apply,map_sum,
    map_smul,smul_eq_mul,mul_comm] using he

end
end PhaseTwo.Span
