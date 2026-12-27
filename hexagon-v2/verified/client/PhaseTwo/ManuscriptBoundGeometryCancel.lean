import PhaseTwo.ManuscriptBoundGeometryDirections

/-! # Corollary 10.3, cancellation before excluding double roots -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

namespace BeforeReduction

open Point Polynomial Path Path.Scaled CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
open scoped Pointwise

variable [IsAlgClosed K] {V : Type} [AddCommGroup V] [Module K V]
  {π : Action K (G.Point K) V} {a i j : F.P} {x y : V} {v w : G.lie}
  {P Q : G.Point K[X]} (E : d.ExtremeOrbit π i x) (sm : G.Smooth) (sep : G.separating) (hc : F.T.SelfCentralizing)
variable [Algebra.FiniteType K A] [IsDomain A]
include E sm sep hc

/- The argument of ManuscriptBoundRootCancel needs only the density
of the triangular family. Here that density was obtained directly
from the formal paths, independently of reducedness. -/
theorem annihilates (e : V →ₗ[K] K) (he : e x = 0) (g : G.Point K) :
    e (E.split.proj i (π g x)) = 0 := by
  obtain ⟨b,hb⟩ := E.regular (e.comp (E.split.proj i)) x
  have h₀ : b = 0 := by
    apply dense (directions E sm sep hc)
    intro u hu
    obtain ⟨c,hh⟩ := E.triangular_projection hu
    rw [hb,LinearMap.comp_apply,hh,map_smul,he,smul_zero]
  exact (hb g).symm.trans (by rw [h₀,map_zero])

theorem initial_detect (e : V →ₗ[K] K) (he : e x = 1) (hy : y ∈ d.weights.eig π i)
    (hl : InOrbit π x y) (hz : e y = 0) : y = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  let u := f - f x • e
  have hu : u x = 0 := by
    rw [show u = _ from rfl,LinearMap.sub_apply,LinearMap.smul_apply,he,smul_eq_mul,mul_one,sub_self]
  have hv : u y = 0 := by
    rw [← E.split.proj_same hy]
    obtain ⟨g,c,rfl⟩ := hl
    rw [map_smul,map_smul,annihilates E sm sep hc u hu,smul_zero]
  simpa only [u,LinearMap.sub_apply,LinearMap.smul_apply,hz,smul_zero,sub_zero] using hv

theorem detector (hy : y ∈ d.weights.eig π j) (hn : y ≠ 0) (hl : OrbitLimit π x y) :
    ∃ e : V →ₗ[K] K, ∀ z ∈ d.weights.eig π j, z ≠ 0 → OrbitLimit π x z → e z ≠ 0 := by
  obtain ⟨g,w,c,hg,hg',he⟩ := E.fixed _ _ hy hn hl
  have hw : j = w i := by
    by_contra hh
    apply hn
    have hu : y ∈ d.weights.eig π (w i) := he.symm ▸ (d.weights.eig π _).smul_mem c (hg.eigen E.weight)
    rw [← E.split.proj_same hy,E.split.proj_other hh hu]
  obtain ⟨e,h₁⟩ := Module.Projective.exists_dual_eq_one K E.nonzero
  refine ⟨e.comp (π g⁻¹),fun z hz hz' h₂ he' => ?_⟩
  have hu := hg'.eigen hz
  change π g⁻¹ z ∈ d.weights.eig π (w.symm j) at hu
  rw [hw,LinearEquiv.symm_apply_apply] at hu
  have hm : InOrbit π x (π g⁻¹ z) := by
    obtain ⟨n,_,c,_,_,rfl⟩ := E.fixed _ _ hz hz' h₂
    exact ⟨g⁻¹*n,c,by rw [map_smul,map_mul,mul_apply_eq_comp]⟩
  have hh := initial_detect E sm sep hc e h₁ hu hm he'
  apply hz'
  have heq := congrArg (π g) hh
  rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,map_zero] at heq

theorem cancel (ha : a ≠ 0) (h : Scaled F a P) (k : Scaled F a Q)
    (hp : ¬ ∀ t, specializeAt t P ∈ F.plus) (hq : ¬ ∀ t, specializeAt t Q ∈ F.plus) :
    ∃ c : K, c ≠ 0 ∧ ∀ t, specializeAt t (Path.scale P c * Q) ∈ F.plus := by
  obtain ⟨m,hm,ht⟩ := E.moves ha h hp
  have he {R : G.Point K[X]} (u : Scaled F a R) (hu : ¬ ∀ t, specializeAt t R ∈ F.plus) :
      Top E.split i a R x m := by
    obtain ⟨n,hn,hv⟩ := E.moves ha u hu
    rwa [F.ray_unique ha hn hm (E.top_norm u ha hv) (E.top_norm h ha ht)] at hv
  obtain ⟨e,hd⟩ := detector E sm sep hc (E.split.weight_proj _ _) ht.nonzero
    (ht.limit _ E.regular h ha E.weight)
  have hd' {R : G.Point K[X]} (u : Scaled F a R) (hu : ¬ ∀ t, specializeAt t R ∈ F.plus) :
      e (Path.Scaled.component E.split i a R x m) ≠ 0 :=
    hd _ (E.split.weight_proj _ _) (he u hu).nonzero
      ((he u hu).limit _ E.regular u ha E.weight)
  obtain ⟨c,hc',hz⟩ := cancel_component E.split E.regular h k ha E.weight hm e (hd' h hp) (hd' k hq)
  exact ⟨c,hc',by_contra fun hh => hd' ((h.scale _).mul k) hh hz⟩

end BeforeReduction

end
end PhaseTwo.ManuscriptBound
