import PhaseTwo.RepRootChart
import CharTwo.PerpBound
import ExtensionA204.OrbitAndOrdinary

/-!
# The number of polynomial parameters in the single-root chart
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h

open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.OrbitAndOrdinary
local notation "wₐ" => reflEquiv d a g.root
local notation "Dₐ" => Finset.card (d.perp d.roots a)

omit [IsAlgClosed K] in
theorem root_codim (V : Submodule K G.lie) (l : G.lie →ₗ[K] K) {y : G.lie}
    (hy : y ∈ V) (h₁ : l y = 1) :
    finrank K (V ⊓ l.ker : Submodule K G.lie) + 1 = finrank K V := by
  let := G.finite_lie
  let t := l.domRestrict V
  have hk : t.ker.map V.subtype = V ⊓ l.ker := by
    rw [show t = _ from rfl,LinearMap.ker_domRestrict,Submodule.map_comap_subtype]
  have ho : t.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    refine ⟨⟨c • y,V.smul_mem c hy⟩,?_⟩
    change l (c • y) = c
    rw [map_smul,h₁,smul_eq_mul,mul_one]
  have he := t.finrank_range_add_finrank_ker
  rwa [ho,finrank_top,finrank_self,← V.finrank_map_subtype_eq t.ker,hk,add_comm] at he

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem reflection_counts (ha : a ∈ d.roots) (hs : d.Signed) :
    p_w d (reflEquiv d a ha) = d.N - Dₐ ∧ r_w (reflEquiv d a ha) = 1 := by
  have hC : InvolutionCascade d (reflEquiv d a ha) {a} := by
    refine ⟨Finset.singleton_subset_iff.mpr ha,?_,?_,?_⟩
    · simp
    · simp
    intro b
    rw [refl_apply,sub_sub_cancel,Finset.sum_singleton]
  refine ⟨?_,(cascade_card_eq_r_w hC).symm.trans (Finset.card_singleton _)⟩
  rw [p_w_eq_N_sub_fixed_pos hs]
  have he : d.roots.filter (fun b => reflEquiv d a ha b = b) = d.perp d.roots a := by
    ext b
    rw [Finset.mem_filter,perp,Finset.mem_filter,refl_apply,sub_eq_self,
      smul_eq_zero,or_iff_left ((d.positive _).mp ha).1]
  rw [he]

theorem primitive_dim {v : F.Y} (hv : Lattice.pair a v = 1) :
    finrank K (F.toralKernel a) + 1 = F.rank := by
  obtain ⟨x,hx⟩ := F.T.cocharacter_velocity v
  have he : F.T.dChar a x = 1 := by rw [hx.pairing,hv,Int.cast_one]
  exact (root_codim _ _ hx.toral he).trans F.T.lie_rank

include g h ht in
theorem counted_ends :
    ∃ e : RootEnds g h, finrank K (rootVariable (αr)) + 2 =
      F.rank + 2 * Dₐ + finrank K e.params := by
  have hv (he : Hₐ ≠ 0) :
      finrank K (rootVariable (αr)) + 1 = finrank K (F.toralKernel a) + 2 * Dₐ :=
    (root_codim _ _ (g.coroot_flat (αr)) (readCoroot_one (αr) he)).trans (h.flat_rank a)
  rcases g.dichotomy with ⟨b,hb⟩|⟨v,hv'⟩
  · refine ⟨ends_even g h ht hb,?_⟩
    have h₁ := hv (g.even_coroot p hb)
    rw [DominantRoot.even_dim hb] at h₁
    change _ = _ + finrank K (⊤ : Submodule K K)
    rw [finrank_top,finrank_self]
    omega
  have hm := primitive_dim hv'
  by_cases he : Hₐ = 0
  · refine ⟨ends_absent g h ht hv' he,?_⟩
    have h₁ : rootVariable (αr) = d.flatSpace a := by
      rw [rootVariable,readCoroot,dite_eq_left he,LinearMap.ker_zero,inf_top_eq]
    change _ = _ + finrank K (⊤ : Submodule K K)
    rw [finrank_top,finrank_self,h₁,h.flat_rank]
    omega
  refine ⟨ends_plain g h ht hv' he,?_⟩
  have h₁ := hv he
  change _ = _ + finrank K (⊥ : Submodule K K)
  rw [finrank_bot]
  omega

include g h ht red in
theorem root_basis :
    ∃ (e : RootEnds g h), Nonempty (Basis (Fin (p_w d wₐ + r_w wₐ)) K
      (e.params × orbitImage Fₐ)) := by
  let := G.finite_lie
  obtain ⟨e,he⟩ := counted_ends g h ht
  let s := rootSlice g h ht red e
  have hd := (LinearEquiv.ofBijective (lieLinear s) (lieLinear_bijective s)).finrank_eq
  change finrank K (orbitImage Fₐ × ((rootVariable (αr) × e.params) × orbitImage Fₐ)) = finrank K G.lie at hd
  rw [finrank_prod,finrank_prod,finrank_prod,(h.rank ht).dimension] at hd
  obtain ⟨hp,hr⟩ := reflection_counts g.root g.support.signed
  have he' : finrank K (e.params × orbitImage Fₐ) = p_w d wₐ + r_w wₐ := by
    rw [finrank_prod,hp,hr]
    change finrank K (orbitImage Fₐ) + (finrank K (rootVariable (αr)) + finrank K e.params +
      finrank K (orbitImage Fₐ)) = F.rank + 2 * d.N at hd
    have hle : Dₐ ≤ d.N := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  exact ⟨e,⟨(Module.finBasis K _).reindex (finCongr he')⟩⟩


end PhaseTwo.Rep
