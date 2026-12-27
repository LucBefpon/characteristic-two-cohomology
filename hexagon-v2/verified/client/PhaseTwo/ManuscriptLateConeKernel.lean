import PhaseTwo.ManuscriptOrbitCentralTorus
import PhaseTwo.SpanTorus
import CharTwo.VertexOrbitRankRows
import CharTwo.CentralRoots

/-! # Corollary on translations, the central Lie kernel at the dense orbit

We use the dual form of the binary lattice argument. A weight pairing
evenly with the cascade coroots becomes longest-element fixed on
subtracting a sum of cascade roots. On the simply connected lattice
such fixed weights are sums of a weight and its longest translate.
This puts every central tangent in the image of the orbit differential.
-/
namespace PhaseTwo.ManuscriptLate.ConeDescent
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.DerivedCover PhaseTwo.ManuscriptOrbit
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}
  {F : L.Flag} {d : F.Data} [CharP K 2]

theorem cascade_coordinates (e : d.Expansion) (hw : d.InvolutiveLongest)
    (χ : F.P →+ K) (hr : ∀ a ∈ d.cascade, χ a = 0)
    (hf : ∀ a, d.w₀ a = a → ∃ b : F.P, a = b + d.w₀ b) :
    ∃ c : d.cascade → K, ∀ a, χ a = ∑ i, c i * (Lattice.pair a (d.coroot i.val) : K) := by
  let u : F.P →+ (d.cascade → ZMod 2) :=
    { toFun := fun a i => (Lattice.pair a (d.coroot i.val) : ZMod 2)
      map_zero' := by ext; simp [zero_pair]
      map_add' := by intros; ext; simp [add_pair] }
  have hk (a : F.P) (ha : u a = 0) : χ a = 0 := by
    let n := fun b => Lattice.pair a (d.coroot b) / 2
    let x := ∑ b ∈ d.cascade, n b • b
    have hx : χ x = 0 := by
      unfold x
      rw [map_sum]
      exact Finset.sum_eq_zero fun b hb => by rw [map_zsmul,hr _ hb,smul_zero]
    have hwx : d.w₀ x = -x := by
      unfold x
      rw [map_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b hb => by
        have h : d.w₀ b = -b := (neg_eq_iff_eq_neg.mpr
          ((d.mem_Γ _).mp (e.root_gamma hw b hb))).symm
        rw [map_smul,h,smul_neg]
    have hx₂ : a - d.w₀ a = x + x := by
      rw [e a,show x = _ from rfl,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      have h : (Lattice.pair a (d.coroot b) : ZMod 2) = 0 := congrFun ha ⟨b,hb⟩
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] at h
      rw [← add_smul,show n b + n b = Lattice.pair a (d.coroot b) by unfold n; omega]
    have hax : d.w₀ (a-x) = a-x := by
      rw [map_sub,hwx,show d.w₀ a = a-(x+x) by rw [← hx₂]; abel]
      abel
    obtain ⟨b,hb⟩ := hf _ hax
    have hv : χ b = χ (d.w₀ b) := by
      rw [← sub_eq_zero,← map_sub,e b,map_sum]
      exact Finset.sum_eq_zero fun j hj => by rw [map_zsmul,hr _ hj,smul_zero]
    have hz := congrArg χ hb
    rwa [map_sub,hx,sub_zero,map_add,← hv,CharTwo.add_self_eq_zero] at hz
  obtain ⟨ℓ,hℓ⟩ := Span.binary_factor u χ hk
  let δ : d.cascade → d.cascade → ZMod 2 := fun i => Pi.single i 1
  refine ⟨fun i => ℓ (δ i),fun a => ?_⟩
  have he : u a = ∑ i, Lattice.pair a (d.coroot i.val) • δ i := by
    funext j
    simp [δ,u,Finset.sum_apply,Pi.single_apply,zsmul_eq_mul]
  rw [← hℓ,he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,zsmul_eq_mul,mul_comm]

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem tangent_at_cascade (hs : Semisimple L) (hc : SimplyConnected L)
    (hπ : CentralIsogeny π) {z : L.lie} (hz : π.tangent z = 0) (r : d.CascadeParameters) :
    ∃ v, L.model.ad r.X v = z := by
  let red := hs.reductive
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K L red F d
  obtain ⟨p,hp,hm⟩ := r.extend red
  obtain ⟨e,hw⟩ := d.orbit_expansion red
  have ht := hπ.tangent_ker_in_torus red F.T F.maximal hz
  let χ : F.P →+ K :=
    { toFun := fun a => F.T.dChar a z
      map_zero' := F.T.dChar_zero ht
      map_add' := F.T.dChar_add ht }
  have hr (a : F.P) (ha : a ∈ d.cascade) : χ a = 0 := by
    let i : d.cascade := ⟨a,ha⟩
    have hv := (p.member i).plus.vector_weight
    have hn : (p.member i).plus.vector ≠ 0 := hp.plus_nonzero (d.recursion.subset ha)
    have he : L.model.ad z (p.member i).plus.vector = 0 := by
      apply Subtype.ext
      rw [L.model_ad,hπ.tangent_ker_comm hz]
      apply Dual.ext
      exact fun _ => CharTwo.add_self_eq_zero _
    rw [F.T.tangent_ad ht hv,smul_eq_zero,or_iff_left hn] at he
    exact he
  obtain ⟨hn,_⟩ := r.manuscript red
  let w : d.Representative :=
    ⟨r.n,inv_eq_iff_mul_eq_one.mpr (by rw [← sq,hn]),
      (r.formulas red).opposite,(r.formulas red).representative⟩
  obtain ⟨c,hc'⟩ := cascade_coordinates e hw χ hr
    (fun _ hh => fixed_character_sum hs hc (hp.opposition rank.central) w hh)
  have he : z = ∑ i, c i • (p.member i).corootTangent := by
    apply sub_eq_zero.mp
    apply F.T.dChar_detect
    · exact Submodule.sub_mem _ ht (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (p.member i).coroot_mem)
    intro a
    rw [map_sub,map_sum,sub_eq_zero]
    exact (hc' a).trans (Finset.sum_congr rfl fun i _ => by
      rw [map_smul,smul_eq_mul,Root.coroot_pair])
  have hx : r.X = p.orbitSum := by
    rw [CascadeParameters.X,p.orbitSum_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hm]; rfl
  refine ⟨∑ i, c i • (p.member i).plus.vector,?_⟩
  rw [hx,map_sum,he]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,p.orbitSum_plus hp]

end
end PhaseTwo.ManuscriptLate.ConeDescent
