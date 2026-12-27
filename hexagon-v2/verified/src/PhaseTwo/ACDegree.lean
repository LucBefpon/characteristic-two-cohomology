import PhaseTwo.ACPowerPath
import AstraSprint.TheoremD

/-!
# The cascade degree on induced modules

Under independence the cascade cocharacter is dominant. Contraction in nonnegative
degrees and the longest Weyl element bound all weights of an induced module between
the degree of the highest weight and its negative.
-/

namespace CharTwo.PhaseTwo.AC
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

open CharTwo.AstraSprint.TheoremD

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem incident_cascade (hs : d.RootSupport) (he : d.Expansion) (ha : a ∈ d.roots) :
    ∃ b ∈ d.cascade, 0 < Lattice.pair a (d.coroot b) := by
  by_contra! h
  have hp := hs.positive _ ha
  have hn := hs.positive _ (hs.signed.opposes he a ha)
  have hh := congrArg (fun x => Lattice.pair x d.twiceRho) (he a)
  rw [sub_pair,sum_pair] at hh
  have hz : ∑ b ∈ d.cascade, Lattice.pair (Lattice.pair a (d.coroot b) • b) d.twiceRho ≤ 0 := by
    apply Finset.sum_nonpos
    intro b hb
    rw [smul_pair]
    exact mul_nonpos_of_nonpos_of_nonneg (h b hb) (hs.positive _ (d.recursion.subset hb)).le
  rw [height,neg_pair] at hn
  rw [height] at hp
  omega

theorem degree_positive_root (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (ha : a ∈ d.roots) : 0 ≤ d.degree a := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hs := rank.spaces hd
  have he := hs.lattice rank.central
  have hw := (hs.longestRepresentative rank.central).involutive
  obtain ⟨b,hb,hpos⟩ := incident_cascade hs.support he ha
  have hr : d.rootReflection b a ∈ d.signedRoots :=
    (d.mem_signedRoots _).mpr (hs.support.signed b (d.recursion.subset hb) a ha)
  have h := (eta_root_bound red hs.support.signed hd he hw (hi F d) hr).1
  have hh := he.degree_root hw b hb
  rw [reflection_apply,Data.degree,sub_pair,smul_pair] at h
  rw [Data.degree] at hh ⊢
  rw [hh] at h
  omega

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem positive_orbit (p : d.RootGroups) (h : ∀ b ∈ d.roots, 0 ≤ d.degree b)
    {u : G.Point K} (hu : u ∈ F.U) :
    ∃ v : G.Point K[X], ∀ z : Kˣ, Point.specializeAt (z : K) v =
      F.T.τ (cocharacter d.η z) * u * (F.T.τ (cocharacter d.η z))⁻¹ := by
  have hm := p.upper hu
  clear hu
  induction hm using Submonoid.closure_induction with
  | one => exact ⟨1,fun z => by rw [map_one,mul_one,mul_inv_cancel]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨v*w,fun z => by rw [map_mul,hv,hw]; simp only [mul_assoc,inv_mul_cancel_left]⟩
  | mem x hx =>
    obtain ⟨b,hb,c,rfl⟩ := hx
    let P := (p.root b hb).plus
    let q := X^(d.degree b).toNat * C c
    refine ⟨Point.extend (aeval q) P.path,fun z => ?_⟩
    apply Point.ext
    apply AlgHom.ext
    intro g
    rw [Point.specializeAt_eval,Point.extend_eval]
    change eval _ (aeval q (P.path.eval g)) = _
    rw [← comp_eq_aeval,eval_comp, ← Point.specializeAt_eval,P.path_at,P.scales,
      character_pair,show Lattice.pair b d.η = d.degree b from rfl]
    unfold q
    rw [eval_mul,eval_pow,eval_X,eval_C,← Units.val_pow_eq_pow_val,← zpow_natCast,
      Int.toNat_of_nonneg (h _ hb)]

def EtaWeight (d : F.Data) (j : ℤ) (f : A) : Prop :=
  ∀ z : Kˣ, G.regularL (F.T.τ (cocharacter d.η z)) f = (↑(z^j) : K) • f

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem EtaWeight.inv {j : ℤ} {f : A} (he : EtaWeight d j f) (z : Kˣ) :
    G.regularL (F.T.τ (cocharacter d.η z))⁻¹ f = (↑(z^(-j)) : K) • f := by
  have h := he z⁻¹
  have hi : cocharacter d.η z⁻¹ = (cocharacter d.η z)⁻¹ := funext fun _ => inv_zpow _ _
  rwa [hi,map_inv,inv_zpow,← zpow_neg] at h

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem EtaWeight.reverse {j : ℤ} {f : A} (he : EtaWeight d j f) (hw : d.Representative)
    (hex : d.Expansion) : EtaWeight d (-j) (G.regularL hw.n f) := by
  intro z
  rw [← mul_apply_eq_comp,← map_mul,hw.reverse_eta hex,map_mul,mul_apply_eq_comp,
    he.inv,map_smul]

theorem eta_upper_bound (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    {j : ℤ} {f : A} (hf : f ∈ d.inducedSpace lam) (hn : f ≠ 0) (he : EtaWeight d j f) :
    j ≤ d.degree lam := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hs := rank.spaces hd
  obtain ⟨ht,hl⟩ := (induced_iff (G.separating_of_smooth red.smooth)).mp hf
  have hne : ∃ u ∈ F.U, u.eval f ≠ 0 := by
    by_contra! hu
    apply hn
    apply hs.dense_product rank.central
    rintro u hU _ ⟨t,rfl⟩ v hv
    rw [← G.regular_apply,← G.regular_right,hl v hv,← G.regular_right,ht t,map_smul,
      Pi.smul_apply,G.regular_apply,hu u hU,smul_zero]
  obtain ⟨u,hu,huf⟩ := hne
  obtain ⟨v,hv⟩ := positive_orbit (rank.rootGroups hd) (fun _ => degree_positive_root red hi) hu
  have hh : ∀ z : Kˣ, (v.eval f).eval (z : K) =
      (↑(z ^ (d.degree lam - j)) : K) * u.eval f := by
    intro z
    let t := cocharacter d.η z
    rw [← Point.specializeAt_eval,hv,← G.regular_apply,d.inducedSpace_torus hf]
    have hh : G.regular f (F.T.τ t * u) = (↑(z^(-j)) : K) * u.eval f := by
      rw [← inv_inv (F.T.τ t), ← G.regular_left, he.inv, map_smul,Pi.smul_apply,smul_eq_mul]
      rfl
    rw [hh,character_pair,zpow_sub,zpow_neg,Units.val_mul,mul_assoc]
    rfl
  have h := poly_order_le (n := 0) huf (by simp) hh
  omega

theorem eta_bounds (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    {j : ℤ} {f : A} (hf : f ∈ d.inducedSpace lam) (hn : f ≠ 0) (he : EtaWeight d j f) :
    -d.degree lam ≤ j ∧ j ≤ d.degree lam := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hs := rank.spaces hd
  let hw := hs.longestRepresentative rank.central
  have hn' : G.regularL hw.n f ≠ 0 := by
    intro h
    have h' := congrArg (G.regularL hw.n⁻¹) h
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at h'
    exact hn h'
  have h := eta_upper_bound red hi (d.inducedSpace_stable lam hw.n f hf) hn'
    (he.reverse hw (hs.lattice rank.central))
  exact ⟨by omega,eta_upper_bound red hi hf hn he⟩

end
end CharTwo.PhaseTwo.AC
