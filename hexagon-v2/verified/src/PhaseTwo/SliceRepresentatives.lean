import PhaseTwo.SliceProjection

/-!
# Paired points for one reflection step

Adjustment by one torus element matches all nonzero coefficients on
the residual cascade. In particular quotienting does not require a
choice of a separable inverse to the central isogeny.
-/
namespace PhaseTwo.Slice
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {a b c : F.P} {n y : G.Point K}
open CharTwo.Extension.OrbitGeometry
variable {L : AffineGroup K B} {D : L.Flag} {dL : D.Data}
    {ι : L.Hom G} {e : D.P ≃ₗ[ℤ] F.P}

variable {E : Type} [CommRing E] [Algebra K E] {Q : AffineGroup K C}
    {R : AffineGroup K E} {V : Q.Flag} {W : R.Flag} {dQ : V.Data} {dR : W.Data}
    {j : V.P →ₗ[ℤ] F.P} {ιR : R.Hom Q} {ε : W.P ≃ₗ[ℤ] V.P} {u : V.P ≃ₗ[ℤ] V.P}

variable [CharP K 2] {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {P : LieProjection (subtorus F.T hs) Q}

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C] [Algebra.FiniteType K E] {p : d.RootGroups}

theorem compare_weights (red : G.Reductive) (redL : L.Reductive)
    (hι : ι.ClosedImmersion) (b : RootPosition d ι dL e w) (r : dL.CascadeParameters)
    (f : D.P → G.lie)
    (hf : ∀ i ∈ dL.cascade, f i ≠ 0 ∧ F.T.Weight (-e i) (f i)) :
    ∃ t : TorusPoints K F.rank, ι.tangent r.X = localAd (F.T.τ t) (∑ i ∈ dL.cascade, f i) := by
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let := red.domain
  have hr := rank.spaces hd
  have hv := r.negative redL
  have he (i : dL.cascade) : ∃ c : Kˣ, (c : K) • f i.val = ι.tangent (r.E i) := by
    have hi := ((b.positive _).mp (dL.recursion.subset i.property)).1
    have hw := embedded_weight b.matches (hv i).2
    rw [map_neg] at hw
    obtain ⟨hn,ht⟩ := hf i.val i.property
    obtain ⟨k,hk⟩ := hr.multiple (neg_ne_zero.mpr ((d.positive _).mp hi).1) ht hn hw
    have hn' : k ≠ 0 := fun hz => (hv i).1 (ι.inj_tangent hι (by rw [hk,hz,zero_smul,map_zero]))
    exact ⟨Units.mk0 k hn',hk.symm⟩
  choose c hc using he
  let k (a : D.P) := if ha : a ∈ dL.cascade then c ⟨a,ha⟩ else 1
  obtain ⟨s,ht⟩ := dL.recursion.torus_onto (fun i hi => (dL.reflection i hi).1)
    (fun i => (k i)⁻¹)
  let t := pullPoints K e.symm.toLinearMap s
  refine ⟨t,?_⟩
  rw [CascadeParameters.X,map_sum,← Finset.sum_attach dL.cascade f,Finset.attach_eq_univ,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : character (-(e i.val)) t = c i := by
    rw [character_neg,character_pull,LinearEquiv.coe_coe,e.symm_apply_apply,ht i.val i.property,
      inv_inv]
    simp only [k,dite_eq_left i.property]
  rw [(hf _ i.property).2,hu,hc]

variable {x : Null G} {z : Null Q}

theorem split_pair (red : G.Reductive) (redL : L.Reductive)
    (redQ : Q.Reductive) (redR : R.Reductive)
    (l : First d w a) (g : d.DominantRoot a) (hp : p.RootSpaces)
    (h : Anti F (reflEquiv d a g.root) n hs) (H : Aligned F hs V j P)
    (pr : Projected d (reflEquiv d a g.root) dQ j) (hu : ∀ t, j (u t) = w (j t))
    (hι : ι.ClosedImmersion) (hR : ιR.ClosedImmersion)
    (b : RootPosition d ι dL e w) (r : dL.CascadeParameters)
    (bR : RootPosition dQ ιR dR ε u) (r' : dR.CascadeParameters)
    (hx : ∃ t, x.val = localAd t (ι.tangent r.X))
    (hz : ∃ t, z.val = localAd t (ιR.tangent r'.X)) :
    ∃ t : G.lie, t ∈ singlePart d a ∧ G.rsq t = 0 ∧
      (∃ k, x.val = localAd k (p.vectors a + t)) ∧
      (∃ k, z.val = localAd k (P.map t)) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨k',hk'⟩ := hz
  obtain ⟨rank,_⟩ := root_structure K R redR W dR
  let t := ∑ c ∈ dR.cascade, p.vectors (j (ε c))
  have ht := tail_single l g pr hu bR p
  obtain ⟨s,hs'⟩ := embedded_cascade redL hι b hp r
  rw [tail_sum l g b redL pr hu bR rank.support p] at hs'
  rw [hs',← localAd_mul] at hk
  have h₀ : G.rsq (p.vectors a + t) = 0 := by
    have hm := x.property
    rw [hk,localAd_sq] at hm
    have hh := congrArg (localAd (k*F.T.τ s)⁻¹) hm
    rwa [← localAd_mul,inv_mul_cancel,localAd_one,map_zero] at hh
  refine ⟨t,ht,tail_null g hp ht h₀,⟨_,hk⟩,?_⟩
  have hv (i : W.P) (hi : i ∈ dR.cascade) :
      P.map (p.vectors (j (ε i))) ≠ 0 ∧ V.T.Weight (-(ε i)) (P.map (p.vectors (j (ε i)))) :=
    H.vector red g pr h p ((bR.positive i).mp (dR.recursion.subset hi)).1
  obtain ⟨s',hs''⟩ := compare_weights redQ redR hR bR r' _ hv
  exact ⟨k' * V.T.τ s',by rw [hk',hs'',localAd_mul];unfold t;rw [map_sum P.map]⟩

end
end PhaseTwo.Slice
