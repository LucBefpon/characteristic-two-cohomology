import SpinNatural
import CharTwo.CentralFlags
import PhaseTwo.CoverCommutatorBase

/-!
# The idempotent component of a reduced finite-type group is its neutral subgroup
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

abbrev identityPart (G : AffineGroup K A) := neutral (⊤ : Subgroup (G.Point K))

theorem whole_closed (G : AffineGroup K A) :
    G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
  fun x h => (h (Subgroup.mem_top x)).elim

variable [Algebra.FiniteType K A]

theorem complement_closed (G : AffineGroup K A) :
    G.Closed ((identityPart G : Set (G.Point K))ᶜ) := by
  classical
  have hN := neutral_closed (whole_closed G)
  obtain ⟨m,g,_,hc⟩ := closed_finite_cosets (whole_closed G)
  let N := identityPart G
  apply closed_of_test
  intro x hx
  change x ∉ N
  intro hn
  have h (i : Fin m) : ∃ b : A, x.eval b ≠ 0 ∧
      ∀ y ∈ N, g i ∉ N → (g i*y).eval b = 0 := by
    by_cases hg : g i ∈ N
    · exact ⟨1,by rw [map_one]; exact one_ne_zero,fun _ _ he => (he hg).elim⟩
    have he : x ∉ (fun z => (g i)⁻¹*z) ⁻¹' (N : Set (G.Point K)) := by
      intro hh
      have hk : (g i)⁻¹ * x ∈ N := hh
      exact hg (by simpa using N.mul_mem hn (N.inv_mem hk))
    obtain ⟨f,hf,hx',hz⟩ := hN.translate_pull (g i) x he
    obtain ⟨b,hb⟩ := hf.represent
    exact ⟨b,by rwa [← hb],fun y hy _ => by
      rw [← hb]
      apply hz
      change (g i)⁻¹ * (g i*y) ∈ N
      rwa [inv_mul_cancel_left]⟩
  choose b hb hzero using h
  have hu : x.eval (∏ i, b i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)
  apply hu
  apply hx
  intro y hy
  obtain ⟨i,z,hz,rfl⟩ := hc y (Subgroup.mem_top _)
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i z hz
    (fun hi => hy (N.mul_mem hi hz)))

variable [IsAlgClosed K]

theorem neutral_cut (sep : G.separating) : ∃ e, Cut (identityPart G) e := by
  let N := identityPart G
  let V := (N : Set (G.Point K))ᶜ
  let I := Hull.ideal N
  let J := vanishIdeal V
  have hN := neutral_closed (whole_closed G)
  have ht : I ⊔ J = ⊤ := by
    by_contra hn
    obtain ⟨M,_,hm⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨p,hp⟩ := Vertex.maximal_character K M
    let x : G.Point K := ⟨p⟩
    have h : I ⊔ J ≤ RingHom.ker p := by rw [hp]; exact hm
    have hu : x ∈ N := hN.test (fun b hb => h (Submodule.mem_sup_left (show b ∈ I from hb)))
    have hv : x ∈ V := (complement_closed G).test
      (fun b hb => h (Submodule.mem_sup_right (show b ∈ J from hb)))
    exact hv hu
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp (show (1:A) ∈ I ⊔ J by rw [ht]; exact trivial)
  have hm (a : A) (ha : a ∈ I) : b*a = a := by
    apply sep
    intro x
    by_cases hx : x ∈ N
    · rw [map_mul,ha x hx,mul_zero]
    have hx' := congrArg x.eval he
    rw [map_add,hc x hx,add_zero,map_one] at hx'
    rw [map_mul,hx',one_mul]
  exact ⟨b,hb,(sq _).trans (hm _ hb),hm⟩

theorem neutral_component (sep : G.separating) : identityPart G = component G := by
  apply le_antisymm
  · let N := identityPart G
    let := Hull.domain N (neutral_connected _)
    intro x hx
    have h := component_hit (Hull.incl N) (Hull.member N hx)
    rwa [Hull.incl_member] at h
  obtain ⟨_,h⟩ := neutral_cut sep
  exact fun _ hx => (neutral_closed (whole_closed G)).test (fun b hb => h.in_closure hx b hb)

theorem component_domain (sep : G.separating) : IsDomain (Hull.Coord (component G)) := by
  rw [← neutral_component sep]
  exact Hull.domain _ (neutral_connected _)

theorem component_full (sep : G.separating) :
    Function.Surjective (Hull.incl (component G)).tangent := by
  rw [← neutral_component sep]
  obtain ⟨e,he⟩ := neutral_cut sep
  intro x
  let z := Chart.step x
  have hm : z.eval e = 0 := by
    have h : Chart.res K (z.eval e) = 0 :=
      (congrArg (fun y : G.Point K => y.eval e) (Chart.step_res x)).trans he.counit
    have hu := CharTwo.AffineGroup.DualTest.slope_mul (K := K) (z.eval e) (z.eval e)
    change Chart.vel K _ = Chart.res K _ * Chart.vel K _ + Chart.res K _ * Chart.vel K _ at hu
    have hid : z.eval e * z.eval e = z.eval e := by rw [← sq,← map_pow,he.idem]
    rw [hid,h,zero_mul,add_zero] at hu
    exact Chart.first_ext (h.trans (map_zero _).symm) (hu.trans (map_zero _).symm)
  obtain ⟨w,hw⟩ := (Hull.points _ _).mpr ((he.test z).mpr hm)
  have ht : Point.extend (Chart.res K) w = 1 := by
    apply Hull.point_inj _
    rw [CoverCommutator.extend_point,hw,map_one]
    exact Chart.step_res x
  obtain ⟨v,hv⟩ := Chart.step_surjective w ht
  refine ⟨v,Chart.step_injective ?_⟩
  rw [Chart.step,← Residual.dual_map]
  exact (congrArg (Hull.incl _).point hv).trans hw

#print axioms neutral_component
#print axioms component_full

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
