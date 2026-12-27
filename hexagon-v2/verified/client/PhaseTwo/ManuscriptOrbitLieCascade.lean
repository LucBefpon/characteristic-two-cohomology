import PhaseTwo.ManuscriptOrbitLieTorusTransfer
import CharTwo.CentralRoots

/-!
# Realizing the Lie translating directions by infinitesimal conjugation

We apply the binary coefficient argument of ManuscriptLateConeKernel
on the moving Levi. Here vanishing on the fixed lattice is supplied
by the condition defining Lie C₋, without simple connectedness.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

variable [CharP K 2]

omit [CharP K 2] in
theorem cascade_coefficients (e : d.Expansion) (hw : d.InvolutiveLongest)
    (χ : F.P →+ K) (hr : ∀ a ∈ d.cascade, χ a = 0)
    (hf : ∀ a, d.w₀ a = a → χ a = 0) :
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
    have h := hf _ hax
    rwa [map_sub,hx,sub_zero] at h
  obtain ⟨ℓ,hℓ⟩ := Span.binary_factor u χ hk
  let δ : d.cascade → d.cascade → ZMod 2 := fun i => Pi.single i 1
  refine ⟨fun i => ℓ (δ i),fun a => ?_⟩
  have he : u a = ∑ i, Lattice.pair a (d.coroot i.val) • δ i := by
    funext j
    simp [δ,u,Finset.sum_apply,Pi.single_apply,zsmul_eq_mul]
  rw [← hℓ,he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,zsmul_eq_mul,mul_comm]

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem cascade_image (redD : D.Reductive) {z : D.lie} (ht : z ∈ subgroupLie FD.T.τ.range)
    (hc : ∀ u, D.model.ad z u = 0) (hf : ∀ a, dD.w₀ a = a → FD.T.dChar a z = 0)
    (r : dD.CascadeParameters) : ∃ u, D.model.ad r.X u = z := by
  let := redD.domain
  obtain ⟨p,hp,hm⟩ := r.extend redD
  obtain ⟨ex,hw⟩ := dD.orbit_expansion redD
  let χ : FD.P →+ K :=
    { toFun := fun a => FD.T.dChar a z
      map_zero' := FD.T.dChar_zero ht
      map_add' := FD.T.dChar_add ht }
  have hr (a : FD.P) (ha : a ∈ dD.cascade) : χ a = 0 := by
    let i : dD.cascade := ⟨a,ha⟩
    have hv := (p.member i).plus.vector_weight
    have hn : (p.member i).plus.vector ≠ 0 := hp.plus_nonzero (dD.recursion.subset ha)
    have he := hc (p.member i).plus.vector
    rw [FD.T.tangent_ad ht hv,smul_eq_zero,or_iff_left hn] at he
    exact he
  obtain ⟨c,hc'⟩ := cascade_coefficients ex hw χ hr hf
  have he : z = ∑ i, c i • (p.member i).corootTangent := by
    apply sub_eq_zero.mp
    apply FD.T.dChar_detect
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

theorem minus_ad (redD : D.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dD e w) (hπ : CentralIsogeny π)
    (r : dD.CascadeParameters) :
    minus π F w ≤ (Y.model.ad (ι.tangent r.X)).range := by
  intro v hv
  obtain ⟨z,hz,hz'⟩ := lift_torus h.matches hv.2.1
  have hc (u : D.lie) : D.model.ad z u = 0 := by
    apply ι.inj_tangent hι.1
    rw [tangent_bracket,hz',map_zero]
    apply Subtype.ext
    rw [Y.model_ad,hπ.tangent_ker_comm hv.1]
    apply Dual.ext
    exact fun _ => CharTwo.add_self_eq_zero _
  have hf (a : FD.P) (ha : dD.w₀ a = a) : FD.T.dChar a z = 0 := by
    have he := hv.2.2 (e a) (by rw [← h.longest,ha])
    rwa [← hz',map_character h.matches hz,e.symm_apply_apply] at he
  obtain ⟨u,hu⟩ := cascade_image redD hz hc hf r
  exact ⟨ι.tangent u,by rw [← tangent_bracket,hu,hz']⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
