import PhaseTwo.ManuscriptPicardSectionSupport

/-! # Transporting the support of a covector through a reflection factor -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

def stage (D : System d) (z : Fin F.rank → K) (f : G.lie →ₗ[K] K)
    (u : List (Fin F.rank)) : G.lie →ₗ[K] K :=
  f.comp (localAd (D.word u z))

theorem start (D : System d) (z : Fin F.rank → K) (f : G.lie →ₗ[K] K) :
    stage D z f [] = f := by
  ext v
  rw [stage,LinearMap.comp_apply,System.word_nil,localAd_one]

theorem next (D : System d) (z : Fin F.rank → K) (f : G.lie →ₗ[K] K)
    (u : List (Fin F.rank)) (i : Fin F.rank) (v : G.lie) :
    stage D z f (u ++ [i]) v =
      stage D z f u (localAd ((D.pin i).plus.u (z i)) (localAd (D.pin i).n v)) := by
  simp only [stage,LinearMap.comp_apply,System.word,List.map_append,List.map_cons,List.map_nil,
    List.prod_append,List.prod_cons,List.prod_nil,mul_one,System.factor,localAd_mul]

theorem increasing (h : u ++ i :: l = order F.rank) (D : System d) (a : F.P) (m : ℕ) :
    gauge D u a ≤ gauge D u (a + (m:ℤ) • D.α i) := by
  rw [map_add,map_smul,gauge_simple h,zsmul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by exact_mod_cast (D.regular i).le))

variable [Infinite K]

theorem Seen.positive (g : Geometry d) (h : Seen F f a) (ha : 0 < d.height a) :
    a ∈ d.roots := by
  rcases h.signed g (by rintro rfl;simp [height,Lattice.pair] at ha) with he|he
  · exact he
  have hn := g.support.positive _ he
  have he' : d.height (-a) = -d.height a := by rw [height,neg_pair];rfl
  rw [he'] at hn
  omega

variable [Algebra.FiniteType K A]

theorem step_forward (g : Geometry d) (h : u ++ i :: l = order F.rank)
    (ha : a ∈ d.roots) (hs : Seen F (stage D z f u) a)
    (hi : ¬ Seen F (stage D z f u) (D.α i)) :
    ∃ b ∈ d.roots, Seen F (stage D z f (u ++ [i])) b ∧
      gauge D u a ≤ gauge D (u ++ [i]) b := by
  have hn : D.α i ≠ a := fun he => hi (he.symm ▸ hs)
  obtain ⟨v,hv,hne⟩ := hs
  let q := D.pin i
  let φ := (stage D z f (u ++ [i])).comp (localAd q.n⁻¹)
  have hφ : φ (localAd (q.plus.u (-(z i))) v) ≠ 0 := by
    unfold φ q
    rw [LinearMap.comp_apply,next,←localAd_mul _ (D.pin i).n⁻¹,mul_inv_cancel,localAd_one,
      ←localAd_mul,←Flag.Parameter.add,add_neg_cancel,Flag.Parameter.zero,localAd_one]
    exact hne
  obtain ⟨m,hm⟩ := shifted_seen q.plus hv hφ
  let c := a + (m:ℤ) • D.α i
  have he : d.height c = d.height a + (m:ℤ) * d.height (D.α i) := by
    simp only [c,height,add_pair,smul_pair]
  have hc : c ∈ d.roots := by
    apply hm.positive g
    exact he.symm ▸ add_pos_of_pos_of_nonneg (g.support.positive _ ha)
      (mul_nonneg (by exact_mod_cast Nat.zero_le m) (D.positive i).le)
  have hne' : D.α i ≠ c := by
    by_cases h0 : m = 0
    · simpa [c,h0] using hn
    have hv : d.height (D.α i) ≤ (m:ℤ) * d.height (D.α i) :=
      le_mul_of_one_le_left (D.positive i).le (by omega)
    intro he'
    have h' := g.support.positive _ ha
    rw [←he'] at he
    omega
  refine ⟨d.rootReflection (D.α i) c,g.support.simple_reflects g.reduced (D.simple i) hc hne',?_,?_⟩
  · obtain ⟨w,hw,hφw⟩ := hm
    exact ⟨localAd q.n⁻¹ w,
      (q.implements.inv_of_involution (reflection_twice (D.simple i))).adjoint hw,hφw⟩
  rw [gauge_next h,reflection_twice (D.simple i) c]
  exact increasing h D a m

theorem step_backward (h : u ++ i :: l = order F.rank)
    (hs : Seen F (stage D z f (u ++ [i])) a) :
    ∃ b, Seen F (stage D z f u) b ∧ gauge D (u ++ [i]) a ≤ gauge D u b := by
  obtain ⟨v,hv,hn⟩ := hs
  rw [next] at hn
  obtain ⟨m,hm⟩ := shifted_seen _ ((D.pin i).implements.adjoint hv) hn
  refine ⟨_,hm,?_⟩
  rw [gauge_next h]
  exact increasing h D _ m

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
