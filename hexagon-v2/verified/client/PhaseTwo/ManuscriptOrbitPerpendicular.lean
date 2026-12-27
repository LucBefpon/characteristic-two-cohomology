import PhaseTwo.ManuscriptOrbitBorel
import PhaseTwo.ManuscriptOrbitMatch
import CharTwo.SymbolRankOneSeparate

/-!
# Fixed positive parameters act trivially on the moving root vectors

For a moving root b, the point corresponding to its reflection lift has
a nonzero component of weight −b. Every perpendicular root parameter
centralizes the lift. The subspace fixed by the parameter is torus stable,
so it contains this whole weight line. This argument avoids any choice
of constants in a Chevalley commutator formula.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {v : G.lie} {a b : F.P}

theorem fixes_psi (red : G.Reductive) (hi : n^2 = 1) (g : G.Point K) :
    localAd g (psiPoint red ⟨n,hi⟩).val = (psiPoint red ⟨n,hi⟩).val ↔ g ∈ central n := by
  rw [← stabilizer_expPoint_eq red,expPoint_psiPoint,central,Subgroup.mem_centralizer_singleton_iff,
    mul_inv_eq_iff_eq_mul]
  rfl

theorem psi_support (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ha : d.weightProj a (psiPoint red ⟨n,hi⟩).val ≠ 0) : w a = -a := by
  let x := psiPoint red ⟨n,hi⟩
  by_contra h
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) (show a + w a ≠ 0 from
    fun he => h (eq_neg_of_add_eq_zero_right he))
  obtain ⟨u,hu,hc⟩ := hn t
  have hm : F.T.τ (t*u) ∈ fixed_torus F n := by
    rw [map_mul,← hu,← SetLike.mem_coe,← norm_points hn hi]
    exact ⟨t,rfl⟩
  have hf := (fixes_psi red hi _).mpr hm.2
  have he := d.weightProj_torus a x.val (t*u)
  rw [hf,d.weightProj_weight] at he
  have he' : character a (t*u) = 1 := Units.ext
    (smul_left_injective K ha (he.symm.trans (one_smul K _).symm))
  rw [character_mul,← hc a,LinearEquiv.coe_coe,← character_add] at he'
  exact ht (he'.trans (character_zero t).symm)

theorem reflection_support (red : G.Reductive) (hb : b ∈ d.roots) (r : d.Root b)
    (hi : r.n^2 = 1) :
    d.weightProj (-b) (psiPoint red ⟨r.n,hi⟩).val ≠ 0 := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let x := psiPoint red ⟨r.n,hi⟩
  let s := reflEquiv d b hb
  have hn : F.Implements r.n s.toLinearMap := r.implements
  have hs : s b = -b := d.reflection_neg b hb
  have hf : localAd r.n x.val = x.val :=
    (fixes_psi red hi _).mpr (Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _))
  intro hneg
  have hpos : d.weightProj b x.val = 0 := by
    have h := normalizer_projection hn d b x.val
    rw [hf,hs,hneg] at h
    exact (localAdEquiv r.n).map_eq_zero_iff.mp h.symm
  have hsingle (a : F.P) (ha : a ∈ d.roots) (he : s a = -a) : a = b := by
    change d.rootReflection b a = -a at he
    rw [d.reflection_apply] at he
    apply rank.support.positive.same_line hd hb ha (k := Lattice.pair a (d.coroot b))
    rw [show (2:ℤ) = 1+1 from rfl,add_smul,one_smul]
    exact (congrArg (a + ·) (sub_eq_iff_eq_add.mp he)).trans (by rw [← add_assoc,add_neg_cancel,zero_add])
  have hall (a : F.P) (ha : a ∈ d.signedRoots) : d.weightProj a x.val = 0 := by
    by_contra h
    have he := psi_support red d hn hi h
    rcases (d.mem_signedRoots _).mp ha with hp | hm
    · exact h (by rw [hsingle a hp he,hpos])
    have he' := hsingle (-a) hm (by rw [map_neg,he])
    exact h (by rw [neg_eq_iff_eq_neg.mp he']; exact hneg)
  have he := weight_sum rank x.val
  rw [Finset.sum_eq_zero hall,add_zero] at he
  have ht : F.Implements r.n (LinearMap.id : Module.End ℤ F.P) := by
    intro t
    refine ⟨t,fixed_iff.mp ((fixes_psi red hi _).mp ?_),fun _ => rfl⟩
    have ht := d.weightProj_weight 0 x.val t
    rwa [he,character_zero,Units.val_one,one_smul] at ht
  have h₁ : s b = b := DFunLike.congr_fun (hn.unique ht) b
  have h₂ := rank.support.signed.asymmetric hb
  exact h₂ (by rwa [← hs,h₁])

theorem fixed_projection (d : F.Data) (q : F.Parameter a)
    (hv : ∀ t, localAd (q.u t) v = v) (b : F.P) (t : K) :
    localAd (q.u t) (d.weightProj b v) = d.weightProj b v := by
  let W := ⨅ x : K, (localAd (q.u x) - LinearMap.id).ker
  have hmem (y : G.lie) : y ∈ W ↔ ∀ x, localAd (q.u x) y = y := by
    simp only [W,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
      LinearMap.id_apply,sub_eq_zero]
  have h : d.weightProj b v ∈ W := by
    apply d.adSplit.proj_mem (S := W) _ ((hmem _).mpr hv)
    rintro _ ⟨u,rfl⟩ y hy
    apply (hmem _).mpr
    intro x
    have he := q.scales u⁻¹ x
    rw [map_inv,inv_inv] at he
    rw [mul_assoc] at he
    have he' := (eq_inv_mul_iff_mul_eq.mp he.symm).symm
    change localAd (q.u x) (localAd (F.T.τ u) y) = localAd (F.T.τ u) y
    rw [← localAd_mul,he',localAd_mul,(hmem _).mp hy]
  exact (hmem _).mp h t

theorem perpendicular (red : G.Reductive) (ha : a ∈ d.roots) (hb : b ∈ d.roots)
    (hp : Lattice.pair a (d.coroot b) = 0) (q : F.Parameter a) (t : K)
    (hv : F.T.Weight (-b) v) : localAd (q.u t) v = v := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  let r := p.root b hb
  have hi : r.n^2 = 1 := by rw [sq]; exact inv_eq_iff_mul_eq_one.mp r.inv
  let x := psiPoint red ⟨r.n,hi⟩
  have hf (u : K) : localAd (q.u u) x.val = x.val := by
    apply (fixes_psi red hi _).mpr
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Eq.symm
    apply mul_inv_eq_iff_eq_mul.mp
    apply fixed_parameter_commutes (w := reflEquiv d b hb) (rank.spaces hd) hd r.implements hi
    exact Finset.mem_filter.mpr ⟨(d.mem_signedRoots _).mpr (Or.inl ha),
      by rw [refl_apply,hp,zero_smul,sub_zero]⟩
  obtain ⟨c,rfl⟩ := rank.spans (neg_ne_zero.mpr ((d.positive _).mp hb).1)
    (d.weightProj_weight (-b) x.val) (reflection_support red hb r hi) hv
  rw [map_smul,fixed_projection d q hf]

end PhaseTwo.ManuscriptOrbit
