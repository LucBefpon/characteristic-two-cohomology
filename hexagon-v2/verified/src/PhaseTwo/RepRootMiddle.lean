import PhaseTwo.RepOpenLabel
import PhaseTwo.RepRootStrings

/-!
# A larger open label fixes or negates each middle root
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.Local
variable {a b : F.P} (g : d.DominantRoot a) {v : F.P ≃ₗ[ℤ] F.P}
    (hv : WeylInvolution d v) (ha : v a = -a)

omit [CharP K 2] [Algebra.FiniteType K A] in
include g hv ha in
theorem middle_pair (h : d.StringCenter a b) (h₁ : v b ≠ b) (h₂ : v b ≠ -b) :
    Lattice.pair (v b) (d.coroot a) = 0 ∧ Lattice.pair (v b) (d.coroot (a+b)) = 0 := by
  have h₀ := d.metric_pair g.root b
  rw [h.perp,zero_mul] at h₀
  have hx := hv.metric_eq b a
  rw [ha,metric_neg_right] at hx
  have hx' : d.metric (v b) a = 0 := by omega
  have hp := d.metric_pair g.root (v b)
  rw [hx',mul_zero] at hp
  have hp' := (mul_eq_zero.mp hp).resolve_right (d.metric_pos ((d.positive _).mp g.root).1).ne'
  refine ⟨hp',?_⟩
  have hb := d.metric_pair h.top (v b)
  rw [h.norm_top g,metric_add_right,hx',zero_add] at hb
  have hd := h.small g (hv.signed_mem (h.signed g)) hp'
  have hu := d.metric_pos (sub_ne_zero.mpr h₁)
  rw [d.metric_sub,metric_sub_right,metric_sub_right,hv.metric_eq,d.metric_symm b (v b),h.norm g] at hu
  have hu' := d.metric_pos (show v b + b ≠ 0 from fun he => h₂ (eq_neg_of_add_eq_zero_left he))
  rw [d.index_metric_add,metric_add_right,metric_add_right,hv.metric_eq,
    d.metric_symm b (v b),h.norm g] at hu'
  rcases (show Lattice.pair (v b) (d.coroot (a+b)) = -1 ∨
    Lattice.pair (v b) (d.coroot (a+b)) = 0 ∨
    Lattice.pair (v b) (d.coroot (a+b)) = 1 from by omega) with hp|hp|hp
  · rw [hp,neg_one_mul] at hb
    omega
  · exact hp
  rw [hp,one_mul] at hb
  omega

omit [CharP K 2] [Algebra.FiniteType K A] in
include g hv ha in
theorem middle_dichotomy (ho : Omega d v = ∅) (h : d.StringCenter a b) :
    v b = b ∨ v b = -b := by
  by_contra! hc
  obtain ⟨h₀,h₁⟩ := middle_pair g hv ha h hc.1 hc.2
  have ht := (d.mem_signedRoots _).mpr (Or.inl h.top)
  have hm : Lattice.pair (v (a+b)) (d.coroot (a+b)) = -1 := by
    rw [map_add,ha,add_pair,neg_pair,h.pair_left g,h₁,add_zero]
  have hs := g.support.signed.reflect h.top (hv.signed_mem ht)
  rw [reflection_apply,hm,neg_one_smul,sub_neg_eq_add,add_comm] at hs
  have hh : a+b+v (a+b) ∈ Omega d v := by
    apply (mem_Omega d).mpr
    refine ⟨Finset.mem_filter.mpr ⟨hs,?_⟩,_,ht,rfl,?_,?_⟩
    · rw [map_add,hv.involutive,add_comm]
    · have hf := d.metric_pair h.top (v (a+b))
      rw [hm,neg_one_mul] at hf
      rw [d.index_metric_add (a+b) (v (a+b)),metric_add_right d _ (a+b) (v (a+b)),
        metric_add_right d _ (a+b) (v (a+b)),hv.metric_eq,d.metric_symm (a+b) (v (a+b))]
      omega
    intro hd
    have hh := (g.signed_bounds hd).2
    rw [sub_pair,h.degree g.root,map_add,ha,add_pair,neg_pair,g.two,h₀] at hh
    omega
  rw [ho] at hh
  exact Finset.notMem_empty _ hh


end PhaseTwo.Rep
