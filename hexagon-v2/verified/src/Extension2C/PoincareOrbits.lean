import Extension2C.PoincareAlgebra
import CharTwo.VertexDualityInput
import CharTwo.CharacterSeries
import CharTwo.ConeGrading
import CharTwo.ExampleSL3
import CharTwo.ExampleG2SL4
import Extension.OrbitGeometry
import ExtensionA204.OrbitAndOrdinary

/-!
# Poincaré Series for Orbit Closures and the Full Restricted Nullcone (Section 11.1)

This module formalizes Section 11.1 ("Poincaré series", `inputs/cohomology.tex` L3174–3213,
together with `Even d.D` from L3170–3171) on top of the general commutative-algebraic
machinery in `Extension2C.PoincareAlgebra`:

1. **Unconditional Filtered-Deformation Canonical Shift (`prop:cartan` + `prop:restriction` transfer)**:
   - Rescales `cartanFace_degree_pairing` by `k = max 1 (D_J d J)` and transfers via
     `Transfer.Split.presentation` to ANY graded filtered deformation `(R, HR, L)` with
     `A : Transfer.Split K (faceDegreePart d J) HR` for ANY opposition-stable face `J ⊆ Δ`.
   - Proves unconditionally (discharging the `hbound` restriction on filtered deformations):
     local cohomology concentration at `D_J d J`, single canonical generator at shift `d(δ_J)`,
     and Castelnuovo–Mumford regularity `D_J d J - d(δ_J)`.
2. **Main Target 1 Theorem — Orbit-Closure Poincaré Series (`inputs/cohomology.tex` L3174–3196)**:
   - For any standard-graded orbit-closure coordinate ring `S = k[Z]` and graded orbit algebra
     `R = A_Z` with `S² ⊆ R ⊆ S` (`\eqref{eq:orbit}`) and associated graded
     `A : Transfer.Split K (faceDegreePart d J) (fun q (z : Untwist K R) => HR q (Untwist.val z))`
     on the Frobenius-untwisted ring `Untwist K R` (`A_Z^{(-1)}`, matching `prop:restriction`
     and `CharTwo.VertexCupPresentation`):
     - `hilbSeries A_Z = ∑_{λ ∈ face d J} dim ∇(λ) t^{d(λ)}`,
     - `(1 - t²)^m * hilbSeries A_Z = h_Z(t)` (`m = D_J d J`, `h_Z ∈ ℕ[X]`),
     - nonnegative coefficients `h_Z.coeff j = dim_K (A_Z / (ℓ₁²,…,ℓ_m²))_j`,
     - palindromicity `h_Z.reverse = h_Z`, exact degree `2m - d(δ_J)`, `h_Z(0) = h_Z(2m - d(δ_J)) = 1`,
     - Artinian Gorenstein quotient `PairingAt` + perfect multiplication pairing,
     - `h_Z(1) = [Frac A_Z : Frac k[Z]²] * deg Z` (and `= 2^{f_y} * deg Z` when bridged to
       a field-degree hypothesis `CharTwo.Degree.degree sqMap = 2^{f_y}`),
     - canonical module shift `-d(δ_J)` and Castelnuovo–Mumford regularity `m - d(δ_J)` on `A_Z^{(-1)}`.
3. **Special Case `Z = 𝒩` (`A_𝒩 = H_G`) — 100% Unconditional Category A (`L3170–3171, L3174–3201`)**:
   - Standard grading on `G.Cone`, unconditional `hilbSeries G.internalGrading = ∑_{λ ∈ Λ} dim ∇(λ) t^{d(λ)}`,
     `Even d.D`, exact socle degree `d.D`, palindromic degree-`d.D` numerator over `(1 - t²)^{d.D}`,
     perfect multiplication pairing, `h_𝒩(1) = 2^{d.f} * deg 𝒩`, Castelnuovo–Mumford regularity `= 0`,
     and `full_nullcone_orbit_split` verifying direct instantiability of `poincare_orbit_closure` on `Z = 𝒩`.
   - *(Note: the `T`-equivariant character-series reciprocity `P_G(t⁻¹) = t^D P_G(t)` in `ℤ[P](t)` at
     L3162–3169 is outside the formalized scope; scalar Hilbert-series palindromicity and `Even d.D` are proved.)*
4. **Concrete Examples (`L3202–3212`)**:
   - `SL₃` (100% unconditional Category A): `h_𝒩 = 1 + 4 X² + X⁴`, `h_𝒩(1) = 6`, `deg 𝒩_{SL₃} = 6`.
   - `SL₄` (Category A template + Category B explicit polynomial): unconditional `D = 8, f = 1`,
     even cohomology, Weyl-module sum decompositions for `dim H², dim H⁴`, palindromic degree-8
     template `h.coeff 2 = dim H² - 8`, `h.coeff 4 = dim H⁴ - 8 dim H² + 28`, `h(1) = 2 deg 𝒩_{SL₄}`;
     under the explicit Weyl dimensions `dim H² = 21, dim H⁴ = 168` (`poincare_SL4_explicit`, Category B):
     `h = 1 + 13 X² + 28 X⁴ + 13 X⁶ + X⁸`, `h(1) = 56`, `deg 𝒩_{SL₄} = 28`.
   - Concrete restricted Lie algebra `g₂` (`poincare_g2RLie_concrete`, Category A): unconditional
     degree-by-degree cohomology dimension equality with `SL₄` and `deg(sqMapG2) = 4` vs `2`.
   - Abstract reductive `G` of type `G₂` (`poincare_SL4_and_G2`, Category B, conditioned on `LieIsoPsl4 G`
     and `dim H² = 21, dim H⁴ = 168`): `hilbSeries G = hilbSeries SL₄`, `deg 𝒩_{SL₄} = 2 deg 𝒩_G`,
     and exact polynomial / `deg 𝒩_{G₂} = 14`.
-/

noncomputable section

namespace CharTwo.Extension2C.PoincareOrbits

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Transfer
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension2C.PoincareAlgebra
open MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## Section 1: Rescaled Splits, Filtered Canonical Shift, and Face Hilbert Series -/

section FilteredFaceTransfer

/-- Rescaling a `Transfer.Split` by `k > 0`. -/
def rescaleSplit {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    (A : Transfer.Split K HC HR) (k : ℕ) (_hk : 0 < k) :
    Transfer.Split K (rescalePart HC k) (rescalePart HR k) where
  lift := A.lift
  graded q x := by
    unfold rescalePart
    split_ifs
    · exact A.graded (q / (k : ℤ)) x
    · exact ⟨fun h => A.lift.injective (h.trans (map_zero A.lift).symm),
        fun h => by rw [h, map_zero]⟩
  proj := A.proj
  project {q x} hx i := by
    unfold rescalePart at hx ⊢
    by_cases hd : (k : ℤ) ∣ q
    · rw [ite_eq_left hd] at hx ⊢
      exact A.project hx i
    · rw [ite_eq_right hd] at hx ⊢
      rw [hx, map_zero]
  orthogonal := A.orthogonal
  decompose := A.decompose
  leading := A.leading

/-- A graded `Transfer.Split` preserves homogeneous piece dimensions and hence the Hilbert series. -/
theorem hilbSeries_eq_of_split {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    (G : Grading (algebraMap K C) HC) (L : Grading (algebraMap K R) HR)
    (A : Transfer.Split K HC HR) :
    hilbSeries L = hilbSeries G := by
  apply Formal.ext
  intro q
  rw [hilbSeries_coeff, hilbSeries_coeff]
  congr 1
  let e : G.part (q : ℤ) ≃ₗ[K] L.part (q : ℤ) :=
    { toFun := fun ⟨x, hx⟩ => ⟨A.lift x, (A.graded q x).mpr hx⟩
      invFun := fun ⟨y, hy⟩ => ⟨A.lift.symm y, (A.graded q (A.lift.symm y)).mp (by
        rwa [A.lift.apply_symm_apply])⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (A.lift.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (A.lift.apply_symm_apply y)
      map_add' := fun _ _ => Subtype.ext (map_add A.lift _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul A.lift _ _) }
  exact e.finrank_eq.symm

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)

/-- Natural-number degree map on the face monoid `face d J`. -/
def faceCharDegree (i : face d J) : ℕ := (d.degree i.val).toNat

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem faceCharDegree_eq (_red : G.Reductive) (i : face d J) :
    (faceCharDegree d J i : ℤ) = d.degree i.val :=
  Int.toNat_of_nonneg (d.degree_nonneg (faceToΛ d J i))

theorem faceCharDegree_finite (red : G.Reductive) :
    Formal.LocallyFinite (faceCharDegree d J) := by
  intro q
  have hfin := d.charDegree_finite red q
  refine Set.Finite.of_finite_image (f := faceToΛ d J) ?_ (faceToΛ_injective d J).injOn
  refine hfin.subset ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hi

/-- The formal series `∑_{λ ∈ face d J} (dim_K ∇(λ)) t^{d(λ)}`. -/
def faceSumSeries (red : G.Reductive) : Formal.Series ℤ :=
  Formal.sum (fun i : face d J => (Module.finrank K (d.nabla i.val) : ℤ))
    (faceCharDegree d J) (faceCharDegree_finite d J red)

theorem faceSumSeries_coeff (red : G.Reductive) (q : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () q) (faceSumSeries d J red) =
      ∑ i ∈ (faceCharDegree_finite d J red q).toFinset, (Module.finrank K (d.nabla i.val) : ℤ) :=
  Formal.coefficient _ _ _ q _ (fun _ => Set.Finite.mem_toFinset _)

/-- The Hilbert series of `cartanFace d J` in the degree grading equals
`∑_{λ ∈ face d J} (dim_K ∇(λ)) t^{d(λ)}`. -/
theorem hilbSeries_faceDegreeGrading (red : G.Reductive) :
    hilbSeries (faceDegreeGrading d J) = faceSumSeries d J red := by
  apply Formal.ext
  intro q
  rw [hilbSeries_coeff, faceSumSeries_coeff]
  let S : Finset (face d J) := (faceCharDegree_finite d J red q).toFinset
  have hS : ∀ i : face d J, i ∈ S ↔ d.degree i.val = (q : ℤ) := fun i => by
    rw [Set.Finite.mem_toFinset]
    change faceCharDegree d J i = q ↔ d.degree i.val = (q : ℤ)
    rw [← faceCharDegree_eq d J red i]
    exact (Nat.cast_inj (R := ℤ)).symm
  -- Direct sum equivalence `(faceDegreeGrading d J).part q ≃ₗ[K] Π i : S, d.nabla i.val`.
  let e : (faceDegreeGrading d J).part (q : ℤ) ≃ₗ[K] (∀ i : S, d.nabla i.val.val) :=
    { toFun := fun ⟨x, _⟩ i => ⟨x.val.coeff i.val, x.property i.val⟩
      invFun := fun f =>
        ⟨⟨∑ i : S, AddMonoidAlgebra.single i.val (f i).val, fun j => by
          rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          by_cases hj : j ∈ S
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
              exact (f ⟨j, hj⟩).property
            · intro i _ hij
              have hne : i.val ≠ j := fun h => hij (Subtype.ext h)
              simp [AddMonoidAlgebra.coeff_single, hne]
            · intro hn; exact (hn (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_zero]
            · exact Submodule.zero_mem _
            · intro i _
              have hne : i.val ≠ j := fun h => hj (h ▸ i.property)
              simp [AddMonoidAlgebra.coeff_single, hne]⟩,
        by
          intro j hj
          rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : i.val ≠ j := fun h => hj (h ▸ (hS i.val).mp i.property)
          simp [AddMonoidAlgebra.coeff_single, hne]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro j
        change (∑ i : S, AddMonoidAlgebra.single i.val (x.val.coeff i.val)).coeff j = x.val.coeff j
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        by_cases hj : j ∈ S
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp [AddMonoidAlgebra.coeff_single]
          · intro i _ hij
            have hne : i.val ≠ j := fun h => hij (Subtype.ext h)
            simp [AddMonoidAlgebra.coeff_single, hne]
          · intro hn; exact (hn (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_zero]
          · have hneq : d.degree j.val ≠ (q : ℤ) := fun h => hj ((hS j).mpr h)
            exact (hx j hneq).symm
          · intro i _
            have hne : i.val ≠ j := fun h => hj (h ▸ i.property)
            simp [AddMonoidAlgebra.coeff_single, hne]
      right_inv := fun f => by
        funext i
        apply Subtype.ext
        change (∑ j : S, AddMonoidAlgebra.single j.val (f j).val).coeff i.val = (f i).val
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
        · simp [AddMonoidAlgebra.coeff_single]
        · intro j _ hji
          have hne : j.val ≠ i.val := fun h => hji (Subtype.ext h)
          simp [AddMonoidAlgebra.coeff_single, hne]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }
  have hfin : ∀ i : S, Module.Finite K (d.nabla i.val.val) := fun i =>
    (d.ext_character red).finite_sections (faceToΛ d J i.val)
  rw [e.finrank_eq, Module.finrank_pi_fintype, ← Nat.cast_sum]
  congr 1
  exact Finset.sum_coe_sort S (fun i => Module.finrank K (d.nabla i.val))

/-- **Unconditional Rescaled Symmetric Presentation of `cartanFace d J`** for EVERY
opposition-stable face `J ⊆ Δ` (both `J = Δ` and proper `J ⊂ Δ`). -/
theorem faceCartan_rescaled_presentation (red : G.Reductive) (hJ : OppositionStable d J) :
    ∃ (k m N₀ : ℕ) (_ : 0 < k) (_ : 0 < m)
      (σ₀ B₀ : Type) (_ : Fintype σ₀) (_ : Fintype B₀)
      (w₀ : B₀ → ℕ) (r₀ : σ₀ → cartanFace d J) (g₀ : B₀ → cartanFace d J),
      Presentation K (rescalePart (faceDegreePart d J) k) (k * m) (fun b => k * w₀ b) r₀ g₀ ∧
      Fintype.card σ₀ = D_J d J ∧
      (∃ τ₀ : B₀ ≃ B₀, ∀ j, w₀ j + w₀ (τ₀ j) = N₀) ∧
      m * D_J d J = (d.degree (deltaFace d J)).toNat + N₀ := by
  let := red.domain
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  obtain ⟨rank, hr_nd⟩ := root_structure K G red F d
  let p := rank.ordinary red hr_nd
  have hsp : p.parameters.RootSpaces := rank.ordinary_spaces red hr_nd
  by_cases hfull : J = simpleRoots d.roots
  · subst hfull
    have hinv : d.InvolutiveLongest := (hsp.longestRepresentative rank.central).involutive
    have ⟨_, _, _, _, hD, hδ, hface⟩ := face_full hsp.support p.expansion hinv
    have hdeg0 : d.degree (deltaFace d (simpleRoots d.roots)) = 0 := by
      rw [hδ]; exact d.degree_zero
    have hconn : ∀ x : cartanFace d (simpleRoots d.roots),
        ∃ c : K, x = algebraMap K (cartanFace d (simpleRoots d.roots)) c := by
      intro x
      have hx0 : faceDegreePart d (simpleRoots d.roots) 0 x := by
        intro i hi
        have hi0 : i.val = 0 := AddSubmonoid.mem_bot.mp (hface ▸ i.property)
        exact absurd (by rw [hi0, d.degree_zero]) hi
      obtain ⟨c, hc⟩ := faceDegree_connected d (simpleRoots d.roots) red x hx0
      exact ⟨c, hc.symm⟩
    have hP1 : Presentation K (rescalePart (faceDegreePart d (simpleRoots d.roots)) 1)
        (1 * 1) (fun _ : Unit => 1 * 0) (Empty.elim : Empty → cartanFace d (simpleRoots d.roots))
        (fun _ : Unit => (1 : cartanFace d (simpleRoots d.roots))) := by
      refine ⟨by decide, by decide, fun i => i.elim, fun _ => ?_, ?_, ?_⟩
      · unfold rescalePart
        simp only [Nat.cast_one, mul_zero, Nat.cast_zero, ite_eq_left (dvd_zero _), Int.zero_ediv]
        simpa only [map_one] using (faceDegreeGrading d (simpleRoots d.roots)).scalar 1
      · rw [linearIndependent_iff']
        intro S c hc ⟨u, a⟩ hmem
        have ha0 : a = 0 := Subsingleton.elim a 0
        subst ha0
        have hcard : S = {((), 0)} := by
          ext ⟨u', a'⟩
          simp only [Finset.mem_singleton]
          refine ⟨fun _ => Prod.ext rfl (Subsingleton.elim a' 0), fun h => h ▸ hmem⟩
        rw [hcard, Finset.sum_singleton, word_zero] at hc
        have h1ne : (1 : cartanFace d (simpleRoots d.roots)) ≠ 0 := one_ne_zero
        exact (smul_eq_zero.mp hc).resolve_right h1ne
      · rw [eq_top_iff]
        intro x _
        obtain ⟨c, rfl⟩ := hconn x
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨((), 0), word_zero _ _ ()⟩)
    refine ⟨1, 1, 0, by decide, by decide, Empty, Unit, inferInstance, inferInstance,
      fun _ => 0, Empty.elim, fun _ => 1, hP1, ?_, ⟨Equiv.refl _, fun _ => rfl⟩, ?_⟩
    · simp [hD]
    · simp [hD, hdeg0]
  · -- Proper face `J ⊂ Δ`: `0 < d.degree (deltaFace d J)`.
    have hδ : deltaFace d J ∈ face d J := (deltaFace_mem_face hsp.support hr_nd p.opposes hJ).1
    have hdeg_nonneg : 0 ≤ d.degree (deltaFace d J) :=
      d.degree_nonneg (faceToΛ d J ⟨deltaFace d J, hδ⟩)
    have hne_zero : faceToΛ d J ⟨deltaFace d J, hδ⟩ ≠ 0 := by
      have hssub : J ⊂ simpleRoots d.roots := Finset.ssubset_iff_subset_ne.mpr ⟨hJ.1, hfull⟩
      obtain ⟨α, hα_sr, hα_notJ⟩ := Finset.exists_of_ssubset hssub
      have hα_out : α ∈ d.roots \ subsystem d J := by
        refine Finset.mem_sdiff.mpr ⟨(mem_simpleRoots.mp hα_sr).1, fun hsub => hα_notJ ?_⟩
        rw [← (subsystem_is_subsystem hsp.support hJ.1).2]
        exact mem_simpleRoots.mpr ⟨hsub, fun b hb c hc =>
          (mem_simpleRoots.mp hα_sr).2 b (subsystem_subset d J hb) c (subsystem_subset d J hc)⟩
      have hpos : 0 < Lattice.pair (deltaFace d J) (d.coroot α) :=
        deltaFace_pair_pos hsp.support hr_nd p.opposes hJ hα_out
      intro h0
      have hδ0 : deltaFace d J = 0 := congrArg Subtype.val h0
      rw [hδ0, zero_pair] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨_, _, hex, _, _⟩ := d.cartan_inputs red
    have hdeg_pos : 0 < d.degree (deltaFace d J) := by
      have hne0 : d.degree (deltaFace d J) ≠ 0 := fun h0 =>
        hne_zero (hex.degree_eq_zero.mp h0)
      omega
    have hdeg_nat_pos : 1 ≤ (d.degree (deltaFace d J)).toNat := by omega
    let k : ℕ := max 1 (D_J d J)
    have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (D_J d J))
    have hD_le_k : D_J d J ≤ k := le_max_right 1 (D_J d J)
    obtain ⟨m, σ, hσ, r, hr⟩ :=
      Free.system_exists (faceDegreeGrading d J) (faceDegree_connected d J red)
    obtain ⟨hchain, N, hpair, hdeg⟩ := cartanFace_degree_pairing d J red hJ hr
    have hcard : Fintype.card σ = D_J d J := by
      have h1 := hr.dimension
      rw [Nat.card_eq_fintype_card, cartanFace_dim d J red hJ] at h1
      exact_mod_cast h1.symm
    let Gk := rescaleGrading (faceDegreeGrading d J) k hk
    have hkm_pos : 0 < k * m := Nat.mul_pos hk hr.pos
    have hrk : ∀ i : σ, rescalePart (faceDegreePart d J) k ((k * m : ℕ) : ℤ) (r i) := by
      intro i
      unfold rescalePart
      have hk0 : (k : ℤ) ≠ 0 := by omega
      have hcast : ((k * m : ℕ) : ℤ) = (k : ℤ) * (m : ℤ) := by push_cast; rfl
      rw [hcast, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left (m : ℤ) hk0]
      exact hr.degree i
    have hpairk : Regular.PairingAt K r (rescalePart (faceDegreePart d J) k) (k * N) :=
      rescale_pairingAt hpair k hk
    have hN_le : k * N ≤ (k * m - 1) * Fintype.card σ := by
      rw [hcard, Nat.sub_mul, one_mul]
      have h1 : k * (m * D_J d J) = k * (d.degree (deltaFace d J)).toNat + k * N := by
        rw [hdeg, mul_add]
      have h2 : D_J d J ≤ k * (d.degree (deltaFace d J)).toNat :=
        le_trans hD_le_k (Nat.le_mul_of_pos_right k hdeg_nat_pos)
      have h3 : k * m * D_J d J = k * (m * D_J d J) := mul_assoc k m (D_J d J)
      omega
    let := hr.finite_residue
    obtain ⟨B, hB, w, g, P, b, τ, hwb, hsym⟩ :=
      Free.presentation_of_pairing_at Gk hkm_pos hrk hchain hpairk hN_le
    -- Every `g j ≠ 0` (by linear independence), hence `k ∣ w j` for every `j : B`.
    have hkdvd : ∀ j : B, k ∣ w j := by
      intro j
      have hgne : g j ≠ 0 := by
        have hli := P.independent.ne_zero (j, 0)
        rwa [word_zero] at hli
      have hgen := P.generator j
      unfold rescalePart at hgen
      by_contra hndvd
      have hndvdZ : ¬ (k : ℤ) ∣ (w j : ℤ) := fun h => hndvd (Int.ofNat_dvd.mp h)
      rw [ite_eq_right hndvdZ] at hgen
      exact hgne hgen
    let w₀ : B → ℕ := fun j => w j / k
    have hw_eq : (fun j : B => k * w₀ j) = w := funext fun j => Nat.mul_div_cancel' (hkdvd j)
    have hτ₀ : ∀ j : B, w₀ j + w₀ (τ j) = N := by
      intro j
      have h1 : k * (w₀ j + w₀ (τ j)) = k * N := by
        rw [mul_add, Nat.mul_div_cancel' (hkdvd j), Nat.mul_div_cancel' (hkdvd (τ j)), hsym j, hwb]
      exact Nat.eq_of_mul_eq_mul_left hk h1
    exact ⟨k, m, N, hk, hr.pos, σ, B, hσ, hB, w₀, r, g, hw_eq.symm ▸ P, hcard, ⟨τ, hτ₀⟩, hdeg⟩

/-- Transfer the rescaled symmetric presentation of `cartanFace d J` to any graded filtered
deformation `(R, HR, L)` equipped with `A : Transfer.Split K (faceDegreePart d J) HR`. -/
theorem filtered_face_rescaled_presentation (red : G.Reductive) (hJ : OppositionStable d J)
    {R : Type} [CommRing R] [Algebra K R] {HR : ℤ → R → Prop}
    (L : Grading (algebraMap K R) HR)
    (A : Transfer.Split K (faceDegreePart d J) HR) :
    ∃ (k m N₀ : ℕ) (_ : 0 < k) (_ : 0 < m)
      (σ₀ B₀ : Type) (_ : Fintype σ₀) (_ : Fintype B₀)
      (w₀ : B₀ → ℕ) (r₀ : σ₀ → R) (g₀ : B₀ → R),
      Presentation K (rescalePart HR k) (k * m) (fun b => k * w₀ b) r₀ g₀ ∧
      Fintype.card σ₀ = D_J d J ∧
      (∃ τ₀ : B₀ ≃ B₀, ∀ j, w₀ j + w₀ (τ₀ j) = N₀) ∧
      m * D_J d J = (d.degree (deltaFace d J)).toNat + N₀ := by
  obtain ⟨k, m, N₀, hk, hm, σ₀, B₀, hσ₀, hB₀, w₀, r₀, g₀, P₀, hcard, hτ₀, hdeg⟩ :=
    faceCartan_rescaled_presentation d J red hJ
  let Ak := rescaleSplit A k hk
  obtain ⟨a, b, PR⟩ := Ak.presentation (rescaleGrading (faceDegreeGrading d J) k hk)
    (rescaleGrading L k hk) P₀
  exact ⟨k, m, N₀, hk, hm, σ₀, B₀, hσ₀, hB₀, w₀, a, b, PR, hcard, hτ₀, hdeg⟩

/-- **UNCONDITIONAL Filtered-Deformation Canonical Module & Regularity (`prop:cartan` + `prop:restriction`)**:
For EVERY opposition-stable face `J ⊆ Δ` (NO `hbound` assumption!), ANY graded domain `(R, HR, L)`
with `A : Transfer.Split K (faceDegreePart d J) HR` has:
1. Local cohomology concentrated in cohomological degree `D_J d J`,
2. Canonical module generated by a single element of shift `d(δ_J)`,
3. Exact Castelnuovo–Mumford regularity `reg(R) = D_J d J - d(δ_J)`. -/
theorem filtered_face_degree_canonical_unconditional (red : G.Reductive)
    (hJ : OppositionStable d J)
    {R : Type} [CommRing R] [Algebra K R] [IsDomain R] {HR : ℤ → R → Prop}
    (L : Grading (algebraMap K R) HR)
    (A : Transfer.Split K (faceDegreePart d J) HR) :
    (∃ e : Canonical.Omega L.indexed (D_J d J) (d.degree (deltaFace d J)),
      Canonical.Generates e) ∧
    (∀ p : ℕ, p ≠ D_J d J → ∀ q : ℤ,
      Subsingleton (Canonical.LocalCohomology L.indexed p q)) ∧
    ((∀ (p : ℕ) (q : ℤ), Nontrivial (Canonical.LocalCohomology L.indexed p q) →
      p = D_J d J ∧ q ≤ -d.degree (deltaFace d J) ∧
      (p : ℤ) + q ≤ (D_J d J : ℤ) - d.degree (deltaFace d J)) ∧
      Nontrivial (Canonical.LocalCohomology L.indexed (D_J d J) (-d.degree (deltaFace d J)))) := by
  let := red.domain
  obtain ⟨rank, hr_nd⟩ := root_structure K G red F d
  let p_ord := rank.ordinary red hr_nd
  have hsp : p_ord.parameters.RootSpaces := rank.ordinary_spaces red hr_nd
  have hδ : deltaFace d J ∈ face d J := (deltaFace_mem_face hsp.support hr_nd p_ord.opposes hJ).1
  have hdeg_nonneg : 0 ≤ d.degree (deltaFace d J) :=
    d.degree_nonneg (faceToΛ d J ⟨deltaFace d J, hδ⟩)
  obtain ⟨k, m, N₀, hk, hm, σ₀, B₀, hσ₀, hB₀, w₀, r₀, g₀, PR, hcard, ⟨τ₀, hτ₀⟩, hdeg⟩ :=
    filtered_face_rescaled_presentation d J red hJ L A
  let Lk := rescaleGrading L k hk
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hFB₀ : FreeBasis K HR m w₀ r₀ g₀ := by
    refine ⟨hm, ?_, ?_, PR.independent, PR.spanning⟩
    · intro i
      have hp := PR.parameter i
      unfold rescalePart at hp
      rw [Nat.cast_mul, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hk0] at hp
      exact hp
    · intro b
      have hg := PR.generator b
      unfold rescalePart at hg
      rw [Nat.cast_mul, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hk0] at hg
      exact hg
  obtain ⟨b₀, hb₀⟩ := hFB₀.zero_shift L
  have hwb : k * w₀ (τ₀ b₀) = k * N₀ := by
    have h1 := hτ₀ b₀
    rw [hb₀, zero_add] at h1
    rw [h1]
  have hsym : ∀ j : B₀, k * w₀ j + k * w₀ (τ₀ j) = k * w₀ (τ₀ b₀) := fun j => by
    rw [← mul_add, hτ₀ j, hwb]
  have hp : ((k * w₀ (τ₀ b₀) : ℕ) : ℤ) + (k : ℤ) * d.degree (deltaFace d J) =
      ((k * m : ℕ) : ℤ) * Fintype.card σ₀ := by
    rw [hwb, hcard]
    have h1 : ((m * D_J d J : ℕ) : ℤ) = ((d.degree (deltaFace d J)).toNat + N₀ : ℕ) :=
      congrArg (Nat.cast : ℕ → ℤ) hdeg
    push_cast at h1 ⊢
    rw [Int.toNat_of_nonneg hdeg_nonneg] at h1
    nlinarith
  have hcan_k := Vertex.Duality.canonical (U := Lk.indexed) PR Lk hsym hp
  rw [hcard, rescaleGrading_indexed_eq] at hcan_k
  have hcan : ∃ e : Canonical.Omega L.indexed (D_J d J) (d.degree (deltaFace d J)),
      Canonical.Generates e := exists_canonical_of_rescaled L.indexed hk hcan_k
  have hconc : ∀ p : ℕ, p ≠ D_J d J → ∀ q : ℤ,
      Subsingleton (Canonical.LocalCohomology L.indexed p q) := by
    intro p hpne q
    have hpne' : p ≠ Fintype.card σ₀ := hcard.symm ▸ hpne
    have hsub_k : Subsingleton (Canonical.LocalCohomology Lk.indexed p ((k : ℤ) * q)) := by
      rcases lt_or_gt_of_ne hpne' with hlt | hgt
      · exact Vertex.Duality.vanish_below PR Lk hlt
      · exact Vertex.Duality.vanish_above PR Lk hgt
    rw [rescaleGrading_indexed_eq] at hsub_k
    exact (rescaleLocalCohomEquiv L.indexed hk p q).injective.subsingleton
  exact ⟨hcan, hconc, regularity_of_canonical L hconc hcan⟩

end FilteredFaceTransfer

/-- Helper: `Module.finrank K (Untwist.sub U) = Module.finrank K U` over algebraically closed char-2 `K`. -/
theorem finrank_untwist_sub {K B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing B] [Algebra K B] (U : Submodule K B) :
    Module.finrank K (Untwist.sub U) = Module.finrank K U := by
  have hK_surj : Function.Surjective (fun c : K => c ^ 2) := fun c =>
    IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  let frobK : K ≃+* K :=
    RingEquiv.ofBijective
      ({ toFun := fun c => c ^ 2
         map_one' := one_pow 2
         map_mul' := fun a b => mul_pow a b 2
         map_zero' := zero_pow (by decide)
         map_add' := fun a b => by
           rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, mul_comm b a, add_assoc,
             ← add_assoc (a * b), CharTwo.add_self_eq_zero, zero_add] } : K →+* K)
      ⟨fun a b h => by
        change a ^ 2 = b ^ 2 at h
        have h2 : (a + b) ^ 2 = 0 := by
          rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, mul_comm b a, add_assoc,
            ← add_assoc (a * b), CharTwo.add_self_eq_zero, zero_add, h, CharTwo.add_self_eq_zero]
        have h3 : a = -b := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero h2)
        rwa [CharTwo.neg_eq] at h3,
       hK_surj⟩
  let b := Module.Basis.ofVectorSpace K (Untwist.sub U)
  let v : Module.Basis.ofVectorSpaceIndex K (Untwist.sub U) → U :=
    fun i => ⟨Untwist.val (b i).val, (b i).property⟩
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro S c hc i hi
    have hsum : ∑ j ∈ S, frobK.symm (c j) • b j = 0 := by
      apply Subtype.ext
      apply (Untwist.of K B).symm.injective
      rw [ZeroMemClass.coe_zero, map_zero]
      have h0 : ∑ j ∈ S, c j • (v j).val = 0 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
          congrArg Subtype.val hc
      rw [← h0]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      change Untwist.val (∑ j ∈ S, frobK.symm (c j) • (b j).val) = _
      rw [show Untwist.val = (Untwist.of K B).symm from rfl, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change Untwist.val (frobK.symm (c j) • (b j).val) = _
      rw [Untwist.val_smul]
      have hsq : (frobK.symm (c j)) ^ 2 = c j := frobK.apply_symm_apply (c j)
      rw [hsq]
    have h0 := linearIndependent_iff'.mp b.linearIndependent S (fun j => frobK.symm (c j)) hsum i hi
    apply frobK.symm.injective
    rwa [map_zero]
  have hsp : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    let y' : Untwist.sub U := ⟨Untwist.of K B y, hy⟩
    have hlin := b.linearCombination_repr y'
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    have hy_eq : (⟨y, hy⟩ : U) = ∑ i ∈ (b.repr y').support, (b.repr y' i ^ 2) • v i := by
      apply Subtype.ext
      have hval : Untwist.val (∑ i ∈ (b.repr y').support, b.repr y' i • (b i).val) = y := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, y', Untwist.val_of] using
          congrArg (fun z : Untwist.sub U => Untwist.val z.val) hlin
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      change y = _
      conv_lhs => rw [← hval]
      change (Untwist.of K B).symm (∑ i ∈ (b.repr y').support, b.repr y' i • (b i).val) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change Untwist.val (b.repr y' i • (b i).val) = _
      rw [Untwist.val_smul]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₂ := Module.Basis.mk hli hsp.ge
  rw [Module.finrank, Module.finrank, ← b.mk_eq_rank'', ← b₂.mk_eq_rank'']

/-- Helper: Frobenius untwisting preserves the Hilbert series of any graded char-2 `K`-algebra
over algebraically closed `K`. -/
theorem hilbSeries_untwist {K R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing R] [Algebra K R] {HR : ℤ → R → Prop}
    (L : Grading (algebraMap K R) HR) :
    hilbSeries L.untwist = hilbSeries L := by
  apply Formal.ext
  intro q
  rw [hilbSeries_coeff, hilbSeries_coeff]
  have heq : L.untwist.part (q : ℤ) = Untwist.sub (L.part (q : ℤ)) := by
    ext x; rfl
  rw [heq, finrank_untwist_sub]

/-! ## Section 2: Main Target 1 Theorem — Orbit-Closure Poincaré Series (`L3174–3196`) -/

section OrbitClosurePoincare

variable {K A S R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing S] [Algebra K S] [IsDomain S] [Algebra.FiniteType K S]
  [CommRing R] [Algebra K R] [IsDomain R]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)

/-- Helper: `R` inherits `Connected K HR` from `cartanFace d J` via any `Transfer.Split`. -/
theorem connected_of_face_split (red : G.Reductive) {HR : ℤ → R → Prop}
    (L : Grading (algebraMap K R) HR)
    (A : Transfer.Split K (faceDegreePart d J) HR) : Connected K HR := by
  intro x hx
  have h0 : faceDegreePart d J 0 (A.lift.symm x) :=
    (A.graded 0 (A.lift.symm x)).mp (by rwa [A.lift.apply_symm_apply])
  obtain ⟨c, hc⟩ := faceDegree_connected d J red (A.lift.symm x) h0
  -- `L.part 0` is 1-dimensional (via `A.lift`), and `1 ∈ L.part 0`, `1 ≠ 0`, so every element is `K • 1`.
  have h1mem : HR 0 (1 : R) := by simpa only [map_one] using L.scalar 1
  have h1c : faceDegreePart d J 0 (A.lift.symm 1) :=
    (A.graded 0 (A.lift.symm 1)).mp (by rwa [A.lift.apply_symm_apply])
  obtain ⟨c₁, hc₁⟩ := faceDegree_connected d J red (A.lift.symm 1) h1c
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0'
    rw [h0', map_zero] at hc₁
    have : (0 : R) = 1 := by
      have := congrArg A.lift hc₁
      rwa [A.lift.apply_symm_apply, map_zero] at this
    exact one_ne_zero this.symm
  refine ⟨c * c₁⁻¹, ?_⟩
  apply A.lift.symm.injective
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← hc₁, ← hc,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
    mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one]

/-- **Main Target 1 Theorem — Orbit-Closure Poincaré Series (`inputs/cohomology.tex` L3174–3196)**:
Given an orbit closure `Z ⊆ 𝒩` with:
- opposition-stable face `J ⊆ Δ` and dimension `m = D_J d J`,
- standard-graded coordinate ring `(S, HS, GS)` (`k[Z]`),
- graded orbit algebra `(R, HR, L)` (`A_Z`) embedded in `S` (`ι : R ↪ S`) with `S² ⊆ ι(R)`
  (`\eqref{eq:orbit}`),
- associated graded `A : Transfer.Split K (faceDegreePart d J) (fun q (z : Untwist K R) => HR q (Untwist.val z))`
  on the Frobenius-untwisted ring `Untwist K R` (`A_Z^{(-1)}`, matching `prop:restriction` and
  `CharTwo.VertexCupPresentation`),

proves EVERY statement in `cohomology.tex` L3174–3196:
1. `hilbSeries L = ∑_{λ ∈ Λ_J} dim ∇(λ) t^{d(λ)}`,
2. Linear Noether normalization `ℓ : σ → S` (`|σ| = m`) and square parameters `x : σ → R`
   (`ι (x i) = (ℓ i)²`, `System K HR 2 x`),
3. `x` is a regular sequence (`Regular.Chain x ∅`), `d(δ_J) ≤ 2m`,
4. Artinian Gorenstein quotient `R ⧸ (x)` (`PairingAt K x HR (2m - d(δ_J))`) with perfect
   multiplication pairing in complementary degrees summing to `2m - d(δ_J)`,
5. `FreeBasis K HR 2 w x g` with `h_Z := numPoly w ∈ ℕ[X]` satisfying:
   - `(1 - t²)^m * hilbSeries L = ofPoly (numPolyZ w)`,
   - `h_Z.coeff j = dim_K (R ⧸ (x))_j` (nonnegative),
   - exact degree `2m - d(δ_J)`, `h_Z(0) = h_Z(2m - d(δ_J)) = 1`, palindromic `h_Z.reverse = h_Z`,
6. Cone degree `d_cone` (`HasConeDegree GS m d_cone`) and `h_Z(1) = [Frac R : Frac S²] * d_cone`,
7. Canonical module shift `-d(δ_J)`, local cohomology concentration at `m`, and
   Castelnuovo–Mumford regularity `m - d(δ_J)` on `L.untwist.indexed` (`A_Z^{(-1)}`). -/
theorem poincare_orbit_closure (red : G.Reductive) (hJ : OppositionStable d J)
    {HS : ℤ → S → Prop} {HR : ℤ → R → Prop}
    (GS : Grading (algebraMap K S) HS) (hStd : StandardGraded K GS)
    (L : Grading (algebraMap K R) HR)
    (ι : R →ₐ[K] S) (hι_inj : Function.Injective ι)
    (hι_graded : ∀ q x, HR q x ↔ HS q (ι x))
    (hsq_mem : ∀ s : S, ∃ a : R, ι a = s ^ 2)
    (A : Transfer.Split K (faceDegreePart d J)
      (fun q (z : Untwist K R) => HR q (Untwist.val z))) :
    let m := D_J d J
    let a := (d.degree (deltaFace d J)).toNat
    hilbSeries L = faceSumSeries d J red ∧
    (∃ (σ : Type) (_ : Fintype σ) (ℓ : σ → S) (x : σ → R),
      Fintype.card σ = m ∧
      Normalize.Normalized (GS.part 1) ℓ ∧
      (∀ i, ι (x i) = (ℓ i) ^ 2) ∧
      System K HR 2 x ∧
      Regular.Chain x ∅ ∧
      a ≤ 2 * m ∧
      PairingAt K x HR (2 * m - a) ∧
      (∃ φ : (R ⧸ generated x Finset.univ) →ₗ[K] K,
        (∀ (q : ℤ) (y : R ⧸ generated x Finset.univ),
          q ≠ ((2 * m - a : ℕ) : ℤ) → y ∈ FreeBasis.quotPart L x q → φ y = 0) ∧
        (∀ (q : ℕ) (y : R ⧸ generated x Finset.univ),
          y ∈ FreeBasis.quotPart L x q → y ≠ 0 →
          q ≤ 2 * m - a ∧ ∃ z ∈ FreeBasis.quotPart L x (2 * m - a - q : ℕ), φ (y * z) ≠ 0)) ∧
      ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R),
        FreeBasis K HR 2 w x g ∧
        (1 - seriesT ^ 2) ^ m * hilbSeries L = ofPoly (numPolyZ w) ∧
        (∀ j, (numPoly w).coeff j = Module.finrank K (FreeBasis.quotPart L x (j : ℤ))) ∧
        (numPoly w).natDegree = 2 * m - a ∧
        (numPoly w).coeff 0 = 1 ∧
        (numPoly w).coeff (2 * m - a) = 1 ∧
        (numPoly w).reverse = numPoly w ∧
        (∀ j ≤ 2 * m - a, (numPoly w).coeff (2 * m - a - j) = (numPoly w).coeff j) ∧
        (let : CharP S 2 := CharP.of_ringHom_of_ne_zero (algebraMap K S) 2 (by decide)
         let jSq : sqSubring S →+* R :=
           { toFun := fun y => (hsq_mem y.property.choose).choose
             map_one' := hι_inj (by
               rw [(hsq_mem _).choose_spec, (1 : sqSubring S).property.choose_spec, map_one]; rfl)
             map_mul' := fun y₁ y₂ => hι_inj (by
               rw [map_mul, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
                 (hsq_mem _).choose_spec, y₁.property.choose_spec, y₂.property.choose_spec,
                 (y₁ * y₂).property.choose_spec]; rfl)
             map_zero' := hι_inj (by
               rw [(hsq_mem _).choose_spec, (0 : sqSubring S).property.choose_spec, map_zero]; rfl)
             map_add' := fun y₁ y₂ => hι_inj (by
               rw [map_add, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
                 (hsq_mem _).choose_spec, y₁.property.choose_spec, y₂.property.choose_spec,
                 (y₁ + y₂).property.choose_spec]; rfl) }
         have hjSq_inj : Function.Injective jSq := fun y₁ y₂ h => Subtype.ext (by
           have h1 := congrArg ι h
           change ι (hsq_mem y₁.property.choose).choose = ι (hsq_mem y₂.property.choose).choose at h1
           rwa [(hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
             y₁.property.choose_spec, y₂.property.choose_spec] at h1)
         letI : Algebra (FractionRing (sqSubring S)) (FractionRing R) := (fracMap jSq hjSq_inj).toAlgebra
         ∃ d_cone : ℕ,
           HasConeDegree GS m d_cone ∧
           (numPoly w).eval 1 =
             Module.finrank (FractionRing (sqSubring S)) (FractionRing R) * d_cone)) ∧
    ((∃ e : Canonical.Omega L.untwist.indexed m (d.degree (deltaFace d J)),
        Canonical.Generates e) ∧
      (∀ p : ℕ, p ≠ m → ∀ q : ℤ,
        Subsingleton (Canonical.LocalCohomology L.untwist.indexed p q)) ∧
      ((∀ (p : ℕ) (q : ℤ), Nontrivial (Canonical.LocalCohomology L.untwist.indexed p q) →
        p = m ∧ q ≤ -d.degree (deltaFace d J) ∧
        (p : ℤ) + q ≤ (m : ℤ) - d.degree (deltaFace d J)) ∧
        Nontrivial (Canonical.LocalCohomology L.untwist.indexed m (-d.degree (deltaFace d J))))) := by
  classical
  let : IsDomain (Untwist K R) := inferInstanceAs (IsDomain R)
  have hhilb : hilbSeries L = faceSumSeries d J red :=
    (hilbSeries_untwist L).symm.trans
      ((hilbSeries_eq_of_split (faceDegreeGrading d J) L.untwist A).trans
        (hilbSeries_faceDegreeGrading d J red))
  have hcRu : Connected K (fun q (z : Untwist K R) => HR q (Untwist.val z)) :=
    connected_of_face_split d J red L.untwist A
  have hcR : Connected K HR := by
    intro x hx
    obtain ⟨c, hc⟩ := hcRu (Untwist.of K R x) hx
    refine ⟨c ^ 2, ?_⟩
    have hval := congrArg Untwist.val hc
    simpa only [Untwist.val_of, Untwist.algebraMap_eq] using hval
  obtain ⟨k, d₀, N₀, hk, hd₀, σ₀, B₀, hσ₀, hB₀, w₀, r₀, g₀, PR, hcard₀, hτ₀, hdeg⟩ :=
    filtered_face_rescaled_presentation d J red hJ L.untwist A
  have PR' : Presentation K (rescalePart HR k) (k * d₀) (fun b => k * w₀ b)
      (Untwist.val ∘ r₀) (Untwist.val ∘ g₀) :=
    Free.Presentation.original PR
  obtain ⟨σ, hσ, ℓ, x, hℓ, hx, hx_sys⟩ :=
    exists_square_system_of_orbit_sandwich GS hStd ι hι_inj hι_graded hsq_mem
  have hshift : d₀ * Fintype.card σ₀ = (d.degree (deltaFace d J)).toNat + N₀ := by
    rw [hcard₀]; exact hdeg
  obtain ⟨hcard_eq, hchain, ha_le, hpair, B, hB, w, g, FB, hser, hquot, hnatDeg, hc0, hctop,
      hrev, hsym⟩ :=
    poincare_of_rescaled_presentation L hcR hk hd₀ PR' hτ₀ hshift hx_sys
  have hcard_m : Fintype.card σ = D_J d J := hcard_eq.trans hcard₀
  have hperf := perfect_pairing_of_pairingAt L hpair
  have heval1 := eval_one_eq_field_degree_mul_coneDegree GS hStd.connected ι hι_inj hsq_mem
    hℓ hx hx_sys FB
  rw [hcard_m] at ha_le hpair hperf hser hnatDeg hctop hsym heval1
  have hcan := filtered_face_degree_canonical_unconditional d J red hJ L.untwist A
  exact ⟨hhilb, ⟨σ, hσ, ℓ, x, hcard_m, hℓ, hx, hx_sys, hchain, ha_le, hpair, hperf,
    B, hB, w, g, FB, hser, hquot, hnatDeg, hc0, hctop, hrev, hsym, heval1⟩, hcan⟩

omit [IsAlgClosed K] [Algebra.FiniteType K S] in
/-- Helper relating `CharTwo.Degree.degree` of a square-embedding `sqMap : S →+* R`
(characterized by `ι (sqMap s) = s ^ 2`) to `Module.finrank (FractionRing (sqSubring S)) (FractionRing R)`. -/
theorem finrank_sqSubring_eq_degree
    (ι : R →ₐ[K] S) (hι_inj : Function.Injective ι)
    (hsq_mem : ∀ s : S, ∃ a : R, ι a = s ^ 2)
    (sqMap : S →+* R) (hsqMap : ∀ s : S, ι (sqMap s) = s ^ 2)
    (hsqMap_inj : Function.Injective sqMap) :
    let : CharP S 2 := CharP.of_ringHom_of_ne_zero (algebraMap K S) 2 (by decide)
    let jSq : sqSubring S →+* R :=
      { toFun := fun y => (hsq_mem y.property.choose).choose
        map_one' := hι_inj (by
          rw [(hsq_mem _).choose_spec, (1 : sqSubring S).property.choose_spec, map_one]; rfl)
        map_mul' := fun y₁ y₂ => hι_inj (by
          rw [map_mul, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
            (hsq_mem _).choose_spec, y₁.property.choose_spec, y₂.property.choose_spec,
            (y₁ * y₂).property.choose_spec]; rfl)
        map_zero' := hι_inj (by
          rw [(hsq_mem _).choose_spec, (0 : sqSubring S).property.choose_spec, map_zero]; rfl)
        map_add' := fun y₁ y₂ => hι_inj (by
          rw [map_add, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
            (hsq_mem _).choose_spec, y₁.property.choose_spec, y₂.property.choose_spec,
            (y₁ + y₂).property.choose_spec]; rfl) }
    have hjSq_inj : Function.Injective jSq := fun y₁ y₂ h => Subtype.ext (by
      have h1 := congrArg ι h
      change ι (hsq_mem y₁.property.choose).choose = ι (hsq_mem y₂.property.choose).choose at h1
      rwa [(hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
        y₁.property.choose_spec, y₂.property.choose_spec] at h1)
    letI : Algebra (FractionRing (sqSubring S)) (FractionRing R) := (fracMap jSq hjSq_inj).toAlgebra
    Module.finrank (FractionRing (sqSubring S)) (FractionRing R) =
      CharTwo.Degree.degree sqMap hsqMap_inj := by
  let : CharP S 2 := CharP.of_ringHom_of_ne_zero (algebraMap K S) 2 (by decide)
  let jSq : sqSubring S →+* R :=
    { toFun := fun y => (hsq_mem y.property.choose).choose
      map_one' := hι_inj (by
        rw [(hsq_mem _).choose_spec, (1 : sqSubring S).property.choose_spec, map_one]; rfl)
      map_mul' := fun y₁ y₂ => hι_inj (by
        rw [map_mul, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
          (hsq_mem _).choose_spec, y₁.property.choose_spec, y₂.property.choose_spec,
          (y₁ * y₂).property.choose_spec]; rfl)
      map_zero' := hι_inj (by
        rw [(hsq_mem _).choose_spec, (0 : sqSubring S).property.choose_spec, map_zero]; rfl)
      map_add' := fun y₁ y₂ => hι_inj (by
        rw [map_add, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
          (hsq_mem _).choose_spec, y₁.property.choose_spec, y₂.property.choose_spec,
          (y₁ + y₂).property.choose_spec]; rfl) }
  have hjSq_ι : ∀ y : sqSubring S, ι (jSq y) = y.val := fun y => by
    change ι (hsq_mem y.property.choose).choose = y.val
    rw [(hsq_mem _).choose_spec, y.property.choose_spec]
  have hjSq_inj : Function.Injective jSq := fun y₁ y₂ h => Subtype.ext (by
    rw [← hjSq_ι y₁, ← hjSq_ι y₂, h])
  have hcomp : jSq.comp (frobSqEquiv S).toRingHom = sqMap := by
    ext s
    apply hι_inj
    rw [RingHom.comp_apply, hjSq_ι, hsqMap]
    rfl
  let eF : FractionRing S ≃+* FractionRing (sqSubring S) :=
    IsLocalization.ringEquivOfRingEquiv (FractionRing S) (FractionRing (sqSubring S)) (frobSqEquiv S)
      (by
        ext y
        simp only [Submonoid.mem_map]
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [mem_nonZeroDivisors_iff_ne_zero] at hs ⊢
          intro h0
          exact hs ((frobSqEquiv S).injective (h0.trans (map_zero (frobSqEquiv S)).symm))
        · intro hy
          refine ⟨(frobSqEquiv S).symm y, ?_, (frobSqEquiv S).apply_symm_apply y⟩
          rw [mem_nonZeroDivisors_iff_ne_zero] at hy ⊢
          intro h0
          exact hy ((frobSqEquiv S).symm.injective (h0.trans (map_zero (frobSqEquiv S).symm).symm)))
  let alg1 : Algebra (FractionRing S) (FractionRing R) :=
    (CharTwo.Degree.fieldMap sqMap hsqMap_inj).toAlgebra
  let alg2 : Algebra (FractionRing (sqSubring S)) (FractionRing R) :=
    (fracMap jSq hjSq_inj).toAlgebra
  have hcompat : ∀ z : FractionRing S,
      (RingEquiv.refl (FractionRing R)) (algebraMap (FractionRing S) (FractionRing R) z) =
        algebraMap (FractionRing (sqSubring S)) (FractionRing R) (eF z) := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    change CharTwo.Degree.fieldMap sqMap hsqMap_inj
        (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b) =
      fracMap jSq hjSq_inj
        (eF (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b))
    simp only [map_div₀, CharTwo.Degree.fieldMap_apply]
    have hstep : ∀ s : S,
        algebraMap R (FractionRing R) (sqMap s) =
          fracMap jSq hjSq_inj (eF (algebraMap S (FractionRing S) s)) := fun s => by
      dsimp only [eF]
      rw [IsLocalization.ringEquivOfRingEquiv_eq, fracMap_algebraMap]
      congr 1
      rw [← hcomp]; rfl
    rw [hstep a, hstep b]
  exact (finrank_eq_of_ringEquiv eF (RingEquiv.refl (FractionRing R)) hcompat).symm

/-- Bridge from `poincare_orbit_closure` + `OrbitRow.FieldDegrees` (`prop:degrees`) to
`h_Z(1) = 2^{f_y} * deg Z`. -/
theorem poincare_orbit_closure_eval_one_of_field_degree (red : G.Reductive)
    (hJ : OppositionStable d J)
    {HS : ℤ → S → Prop} {HR : ℤ → R → Prop}
    (GS : Grading (algebraMap K S) HS) (hStd : StandardGraded K GS)
    (L : Grading (algebraMap K R) HR)
    (ι : R →ₐ[K] S) (hι_inj : Function.Injective ι)
    (hι_graded : ∀ q x, HR q x ↔ HS q (ι x))
    (hsq_mem : ∀ s : S, ∃ a : R, ι a = s ^ 2)
    (A : Transfer.Split K (faceDegreePart d J)
      (fun q (z : Untwist K R) => HR q (Untwist.val z)))
    {f_y : ℕ} (sqMap : S →+* R) (hsqMap : ∀ s : S, ι (sqMap s) = s ^ 2)
    (hsqMap_inj : Function.Injective sqMap)
    (hfield_deg : CharTwo.Degree.degree sqMap hsqMap_inj = 2 ^ f_y) :
    ∃ (σ : Type) (_ : Fintype σ) (ℓ : σ → S) (x : σ → R)
      (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R) (d_cone : ℕ),
      Fintype.card σ = D_J d J ∧
      Normalize.Normalized (GS.part 1) ℓ ∧
      (∀ i, ι (x i) = (ℓ i) ^ 2) ∧
      FreeBasis K HR 2 w x g ∧
      (1 - seriesT ^ 2) ^ D_J d J * hilbSeries L = ofPoly (numPolyZ w) ∧
      HasConeDegree GS (D_J d J) d_cone ∧
      (numPoly w).eval 1 = 2 ^ f_y * d_cone := by
  obtain ⟨_, ⟨σ, hσ, ℓ, x, hcard, hℓ, hx, _, _, _, _, _, B, hB, w, g, FB, hser,
    _, _, _, _, _, _, heval1⟩, _⟩ :=
    poincare_orbit_closure d J red hJ GS hStd L ι hι_inj hι_graded hsq_mem A
  obtain ⟨d_cone, hdeg, heq⟩ := heval1
  have hfr := finrank_sqSubring_eq_degree ι hι_inj hsq_mem sqMap hsqMap hsqMap_inj
  refine ⟨σ, hσ, ℓ, x, B, hB, w, g, d_cone, hcard, hℓ, hx, FB, hser, hdeg, ?_⟩
  rw [heq, hfr, hfield_deg]

end OrbitClosurePoincare

/-! ## Section 3: Special Case `Z = 𝒩` (`A_𝒩 = H_G`) — 100% Unconditional Category A -/

section FullNullcone

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (G : AffineGroup K A)

/-- Integer-indexed homogeneous predicate on the reduced restricted nullcone `G.Cone`. -/
def conePart (q : ℤ) (x : G.Cone) : Prop :=
  if 0 ≤ q then x ∈ G.coneDegree q.toNat else x = 0

/-- Homogeneous degree-`q` projection on `G.Cone` induced by `Differential.restrict_component`. -/
def coneProjFun (q : ℤ) (x : G.Cone) : G.Cone :=
  G.polyD.restrict (Vertex.component q (G.polyD.restrict_surjective x).choose)

theorem coneProjFun_restrict (q : ℤ) (p : G.Q) :
    coneProjFun G q (G.polyD.restrict p) = G.polyD.restrict (Vertex.component q p) :=
  Differential.restrict_component G.model.quadratic
    (G.polyD.restrict_surjective (G.polyD.restrict p)).choose_spec q

def coneProj (q : ℤ) : G.Cone →+ G.Cone where
  toFun := coneProjFun G q
  map_zero' := by
    rw [← map_zero G.polyD.restrict, coneProjFun_restrict, map_zero, map_zero]
  map_add' x y := by
    obtain ⟨p₁, rfl⟩ := G.polyD.restrict_surjective x
    obtain ⟨p₂, rfl⟩ := G.polyD.restrict_surjective y
    rw [← map_add, coneProjFun_restrict, coneProjFun_restrict, coneProjFun_restrict,
      map_add, map_add]

/-- Canonical `Regular.Grading` on the reduced restricted nullcone coordinate ring `G.Cone`. -/
def coneGradingReg : Regular.Grading (algebraMap K G.Cone) (conePart G) where
  proj := coneProj G
  homogeneous q x := by
    obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective x
    change conePart G q (coneProjFun G q (G.polyD.restrict p))
    rw [coneProjFun_restrict]
    unfold conePart
    by_cases hq : 0 ≤ q
    · rw [ite_eq_left hq]
      refine ⟨Vertex.component q p, ?_, rfl⟩
      have hq' : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
      rw [← hq', Vertex.component_nat]
      exact MvPolynomial.homogeneousComponent_mem q.toNat p
    · rw [ite_eq_right hq]
      have hneg : q < 0 := by omega
      have h0 : Vertex.component q p = 0 := by
        induction p using MvPolynomial.induction_on' with
        | add a b ha hb => rw [map_add, ha, hb, add_zero]
        | monomial m c =>
          have hm := Vertex.hom_nat.mpr (MvPolynomial.isHomogeneous_monomial (d := m) c rfl)
          rw [hm.component_eq, ite_eq_right (by omega)]
      rw [h0, map_zero]
  on_pure := by
    intro q x hx p
    unfold conePart at hx
    by_cases hq : 0 ≤ q
    · rw [ite_eq_left hq] at hx
      obtain ⟨f, hf, rfl⟩ := hx
      change coneProjFun G p (G.polyD.restrict f) = _
      rw [coneProjFun_restrict]
      have hf' := Vertex.hom_nat.mpr ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hf)
      have hq' : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
      rw [hq'] at hf'
      rw [hf'.component_eq]
      split_ifs <;> simp
    · rw [ite_eq_right hq] at hx
      subst hx
      rw [map_zero, ite_self]
  decompose x := by
    obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective x
    refine ⟨(Finset.range (p.totalDegree + 1)).image (fun i : ℕ => (i : ℤ)), ?_⟩
    rw [Finset.sum_image (fun i _ j _ h => Int.ofNat_inj.mp h)]
    have hsum : ∑ i ∈ Finset.range (p.totalDegree + 1),
        coneProj G (i : ℤ) (G.polyD.restrict p) =
        G.polyD.restrict (∑ i ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.homogeneousComponent i p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change coneProjFun G (i : ℤ) (G.polyD.restrict p) = _
      rw [coneProjFun_restrict, Vertex.component_nat]
    rw [hsum, MvPolynomial.sum_homogeneousComponent]
  multiply := by
    intro p q x y hx hy
    unfold conePart at hx hy ⊢
    by_cases hp : 0 ≤ p
    · by_cases hq : 0 ≤ q
      · rw [ite_eq_left hp] at hx
        rw [ite_eq_left hq] at hy
        rw [ite_eq_left (by omega : 0 ≤ p + q)]
        obtain ⟨f, hf, rfl⟩ := hx
        obtain ⟨g, hg, rfl⟩ := hy
        refine ⟨f * g, ?_, map_mul G.polyD.restrict f g⟩
        have hnat : p.toNat + q.toNat = (p + q).toNat := by omega
        rw [← hnat]
        exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (((MvPolynomial.mem_homogeneousSubmodule _ _).mp hf).mul
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hg))
      · rw [ite_eq_right hq] at hy
        rw [hy, mul_zero]
        split_ifs
        · exact Submodule.zero_mem _
        · rfl
    · rw [ite_eq_right hp] at hx
      rw [hx, zero_mul]
      split_ifs
      · exact Submodule.zero_mem _
      · rfl
  scalar c := by
    unfold conePart
    rw [ite_eq_left (le_refl 0)]
    refine ⟨MvPolynomial.C c, ?_, ?_⟩
    · exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_C G.Index c)
    · exact AlgHom.commutes G.polyD.restrict c
  positive := by
    intro q x hq hx
    unfold conePart at hx
    rw [ite_eq_right (by omega : ¬ 0 ≤ q)] at hx
    exact hx

/-- `G.Cone` is unconditionally a standard-graded `K`-algebra (connected, generated in degree `1`). -/
theorem standardGraded_cone : StandardGraded K (coneGradingReg G) where
  connected := by
    intro x hx
    unfold conePart at hx
    rw [ite_eq_left (le_refl 0)] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hp0 : p.IsHomogeneous 0 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hp
    have hpC : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      ext m
      by_cases hm : m = 0
      · subst hm; rw [MvPolynomial.coeff_C, ite_eq_left rfl]; rfl
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
        by_contra hne
        have hw := hp0 hne
        have hdeg : Finsupp.degree m = 0 := by
          rw [Finsupp.degree_eq_sum, ← hw]
          simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one]
          exact (Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi).symm
        apply hm
        ext i
        have hle := Finsupp.le_degree i m
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    refine ⟨MvPolynomial.constantCoeff p, ?_⟩
    change algebraMap K G.Cone (MvPolynomial.constantCoeff p) = G.polyD.restrict p
    conv_rhs => rw [hpC]
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  gen_deg_one := by
    refine ⟨G.Index, inferInstance, fun i => G.polyD.restrict (MvPolynomial.X i), ?_, ?_⟩
    · intro i
      unfold conePart
      rw [ite_eq_left (by decide : (0 : ℤ) ≤ 1)]
      exact ⟨MvPolynomial.X i,
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i), rfl⟩
    · have heq : MvPolynomial.aeval (R := K) (fun i : G.Index => G.polyD.restrict (MvPolynomial.X i)) =
          G.polyD.restrict := by
        apply MvPolynomial.algHom_ext
        intro i
        simp
      rw [heq]
      exact G.polyD.restrict_surjective

theorem evalH_graded_iff_conePart (hinj : Function.Injective G.evalH) (q : ℤ) (x : G.H) :
    x ∈ G.cupDegree q ↔ conePart G q (G.evalH x) := by
  unfold conePart
  by_cases hq : 0 ≤ q
  · rw [ite_eq_left hq]
    have h1 : G.cupDegree q = G.Hq q.toNat := by
      rw [AffineGroup.cupDegree, ite_eq_left hq]
    rw [h1]
    exact (G.evalH_graded_iff hinj x q.toNat).symm
  · rw [ite_eq_right hq]
    rw [G.cupDegree_neg (by omega), Submodule.mem_bot]
    exact ⟨fun h => by rw [h, map_zero], fun h => hinj (h.trans (map_zero G.evalH).symm)⟩

/-- Augmentation homomorphism `AddMonoidAlgebra ℤ α →+ ℤ` summing all coefficients. -/
def augChar {α : Type} : AddMonoidAlgebra ℤ α →+ ℤ where
  toFun f := f.coeff.sum fun _ c => c
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- General weight-decomposition dimension formula: for any finite-dimensional `T`-stable
submodule `U` of a rational `G`-representation `V`, `finrank K U = augChar (integralChar V U)`. -/
theorem finrank_eq_sum_integralChar [IsAlgClosed K]
    {F : G.Flag} (d : F.Data)
    {M : Type} [AddCommGroup M] [Module K M] (V : G.Representation M)
    (U : Submodule K M) (hfin : Module.Finite K U)
    (hU : ∀ t ∈ d.weights.torus, ∀ x ∈ U, V.onPoints t x ∈ U) :
    (Module.finrank K U : ℤ) = augChar (d.integralChar V U hfin) := by
  let p := d.split V
  let S : Finset F.P := (d.integralChar V U hfin).coeff.support
  have hS : ∀ μ : F.P, U ⊓ d.schemeWeight V μ ≠ ⊥ → μ ∈ S := by
    intro μ hne
    change μ ∈ (d.integralChar V U hfin).coeff.support
    rw [Finsupp.mem_support_iff, d.integralChar_coeff]
    have hfin_μ : Module.Finite K (U ⊓ d.schemeWeight V μ : Submodule K M) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    have hpos : 0 < Module.finrank K (U ⊓ d.schemeWeight V μ : Submodule K M) := by
      have hnt : Nontrivial (U ⊓ d.schemeWeight V μ : Submodule K M) :=
        Submodule.nontrivial_iff_ne_bot.mpr hne
      exact Module.finrank_pos
    exact_mod_cast Nat.ne_of_gt hpos
  let e : U ≃ₗ[K] (∀ μ : S, (U ⊓ d.schemeWeight V μ.val : Submodule K M)) :=
    { toFun := fun x μ =>
        ⟨p.proj μ.val x.val, p.proj_mem hU x.property μ.val,
          by rw [d.schemeWeight_eq]; exact p.weight_proj μ.val x.val⟩
      invFun := fun f =>
        ⟨∑ μ : S, (f μ).val, Submodule.sum_mem _ fun μ _ => (f μ).property.1⟩
      left_inv := fun x => by
        apply Subtype.ext
        change ∑ μ : S, p.proj μ.val x.val = x.val
        apply sub_eq_zero.mp
        apply p.zero_of_proj
        intro ν
        rw [map_sub, map_sum]
        have hterm (μ : S) : p.proj ν (p.proj μ.val x.val) =
            if ν = μ.val then p.proj ν x.val else 0 := by
          by_cases h : ν = μ.val
          · subst h; rw [ite_eq_left rfl]; exact p.proj_same (p.weight_proj μ.val x.val)
          · rw [ite_eq_right h]; exact p.proj_other h (p.weight_proj μ.val x.val)
        by_cases hν : ν ∈ S
        · rw [Finset.sum_eq_single ⟨ν, hν⟩]
          · rw [hterm, ite_eq_left rfl, sub_self]
          · intro μ _ hμ
            have hne : ν ≠ μ.val := fun he => hμ (Subtype.ext he.symm)
            rw [hterm μ, ite_eq_right hne]
          · intro hn; exact (hn (Finset.mem_univ _)).elim
        · have h0 : ∑ μ : S, p.proj ν (p.proj μ.val x.val) = 0 :=
            Finset.sum_eq_zero fun μ _ => by
              have hne : ν ≠ μ.val := fun he => hν (he ▸ μ.property)
              rw [hterm μ, ite_eq_right hne]
          have hbot : U ⊓ d.schemeWeight V ν = ⊥ := by
            by_contra hne; exact hν (hS ν hne)
          have hpx : p.proj ν x.val = 0 := by
            have hmem : p.proj ν x.val ∈ U ⊓ d.schemeWeight V ν :=
              ⟨p.proj_mem hU x.property ν, by rw [d.schemeWeight_eq]; exact p.weight_proj ν x.val⟩
            rw [hbot] at hmem
            exact hmem
          rw [h0, hpx, sub_self]
      right_inv := fun f => by
        ext μ
        change p.proj μ.val (∑ ν : S, (f ν).val) = (f μ).val
        rw [map_sum, Finset.sum_eq_single μ]
        · have h : (f μ).val ∈ d.weights.eig V.onPoints μ.val :=
            Eq.mp (congrArg (fun W : Submodule K M => (f μ).val ∈ W)
              (d.schemeWeight_eq V μ.val)) (f μ).property.2
          exact p.proj_same h
        · intro ν _ hν
          have h : (f ν).val ∈ d.weights.eig V.onPoints ν.val :=
            Eq.mp (congrArg (fun W : Submodule K M => (f ν).val ∈ W)
              (d.schemeWeight_eq V ν.val)) (f ν).property.2
          exact p.proj_other (fun he => hν (Subtype.ext he.symm)) h
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      map_add' := fun _ _ => by ext μ; exact map_add (p.proj μ.val) _ _
      map_smul' := fun _ _ => by ext μ; exact map_smul (p.proj μ.val) _ _ }
  have hfin_comp (μ : S) : Module.Finite K (U ⊓ d.schemeWeight V μ.val : Submodule K M) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  change ∑ μ : S, (Module.finrank K (U ⊓ d.schemeWeight V μ.val : Submodule K M) : ℤ) =
    ∑ μ ∈ S, (d.integralChar V U hfin).coeff μ
  rw [Finset.sum_coe_sort S
    (fun μ => (Module.finrank K (U ⊓ d.schemeWeight V μ : Submodule K M) : ℤ))]
  refine Finset.sum_congr rfl fun μ _ => (d.integralChar_coeff V U hfin μ).symm

/-- **Unconditional Degree-by-Degree Dimension Formula for `H_G`**:
`dim_K H_G^q = ∑_{λ ∈ d.Λ, d(λ) = q} dim_K ∇(λ)` for every connected reductive `G` and `q : ℕ`. -/
theorem finrank_Hq_eq_sum_nabla [IsAlgClosed K]
    {F : G.Flag} (d : F.Data) (red : G.Reductive) (q : ℕ) :
    Module.finrank K (G.Hq q) =
      ∑ i ∈ (d.charDegree_finite red q).toFinset, Module.finrank K (d.nabla i.val) := by
  have hcup_stab : ∀ t ∈ d.weights.torus, ∀ x ∈ Untwist.sub (G.Hq q),
      (G.cupUntwist red.smooth).rep.onPoints t x ∈ Untwist.sub (G.Hq q) := by
    intro t _ x hx
    rw [← G.untwistGrading_nat] at hx ⊢
    exact untwistGrading_stable red.smooth q t x hx
  have hLHS : (Module.finrank K (G.Hq q) : ℤ) = augChar (d.cupChar red q) := by
    rw [← finrank_untwist_sub (G.Hq q)]
    exact finrank_eq_sum_integralChar G d (G.cupUntwist red.smooth).rep
      (Untwist.sub (G.Hq q)) ((theoremB K G red F d).character.finite_degree q) hcup_stab
  have hRHS_each : ∀ i : d.Λ, (Module.finrank K (d.nabla i.val) : ℤ) = augChar (d.nablaChar red i) := by
    intro i
    let : Module.Finite K (d.nabla i.val) := (d.ext_character red).finite_sections i
    have htop : ∀ t ∈ d.weights.torus, ∀ x ∈ (⊤ : Submodule K (d.nabla i.val)),
        (Induced.rep (G.separating_of_smooth red.smooth) d.weights i.val).onPoints t x ∈
          (⊤ : Submodule K (d.nabla i.val)) := fun _ _ _ _ => trivial
    have h1 := finrank_eq_sum_integralChar G d
      (Induced.rep (G.separating_of_smooth red.smooth) d.weights i.val)
      (⊤ : Submodule K (d.nabla i.val)) inferInstance htop
    have htop_rank : Module.finrank K (⊤ : Submodule K (d.nabla i.val)) =
        Module.finrank K (d.nabla i.val) := finrank_top K (d.nabla i.val)
    rwa [htop_rank] at h1
  have hseries := congrArg (MvPowerSeries.coeff (Finsupp.single () q)) (d.cup_character_series red)
  rw [Formal.coefficient_id, Formal.coefficient _ _ _ q (d.charDegree_finite red q).toFinset
    (fun _ => Set.Finite.mem_toFinset _)] at hseries
  have heps := congrArg augChar hseries
  rw [map_sum, ← hLHS] at heps
  have hcast : (Module.finrank K (G.Hq q) : ℤ) =
      ((∑ i ∈ (d.charDegree_finite red q).toFinset, Module.finrank K (d.nabla i.val) : ℕ) : ℤ) := by
    rw [heps, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (hRHS_each i).symm
  exact_mod_cast hcast

/-- Unconditional Hilbert series identity for `H_G`:
`hilbSeries G.internalGrading = ∑_{λ ∈ d.Λ} (dim_K ∇(λ)) t^{d(λ)} = faceSumSeries d ∅ red`. -/
theorem hilbSeries_cup_eq_nabla_sum [IsAlgClosed K]
    {F : G.Flag} (d : F.Data) (red : G.Reductive) :
    hilbSeries G.internalGrading =
      Formal.sum (fun i : d.Λ => (Module.finrank K (d.nabla i.val) : ℤ))
        d.charDegree (d.charDegree_finite red) ∧
    hilbSeries G.internalGrading = faceSumSeries d ∅ red := by
  have hpart : ∀ q : ℕ, Module.finrank K (G.internalGrading.part (q : ℤ)) =
      Module.finrank K (G.Hq q) := fun q => by
    have hEq : G.internalGrading.part (q : ℤ) = G.Hq q := by
      ext x
      change x ∈ G.cupDegree (q : ℤ) ↔ x ∈ G.Hq q
      rw [AffineGroup.cupDegree, ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast]
    rw [hEq]
  have h1 : hilbSeries G.internalGrading =
      Formal.sum (fun i : d.Λ => (Module.finrank K (d.nabla i.val) : ℤ))
        d.charDegree (d.charDegree_finite red) := by
    apply Formal.ext
    intro q
    rw [hilbSeries_coeff, hpart q, finrank_Hq_eq_sum_nabla G d red q,
      Formal.coefficient _ _ _ q (d.charDegree_finite red q).toFinset
        (fun _ => Set.Finite.mem_toFinset _), Nat.cast_sum]
  refine ⟨h1, ?_⟩
  rw [h1]
  apply Formal.ext
  intro q
  rw [Formal.coefficient _ _ _ q (d.charDegree_finite red q).toFinset
      (fun _ => Set.Finite.mem_toFinset _), faceSumSeries_coeff]
  refine Finset.sum_bij (fun (i : d.Λ) _ => (⟨i.val, mem_face.mpr ⟨i.property, fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩ : face d ∅))
    (fun i hi => ?_) (fun i₁ _ i₂ _ h => Subtype.ext (congrArg (fun j : face d ∅ => j.val) h))
    (fun j hj => ?_) (fun _ _ => rfl)
  · rw [Set.Finite.mem_toFinset] at hi ⊢
    exact hi
  · refine ⟨faceToΛ d ∅ j, ?_, Subtype.ext rfl⟩
    rw [Set.Finite.mem_toFinset] at hj ⊢
    exact hj

/-- **Evenness of `d.D = 2⟨ρ, η⟩` (`inputs/cohomology.tex` L3170)**:
For every connected reductive group `G`, `d.D` is ALWAYS even!
Proved directly via the fixed-point-free involution `a ↦ -s_b(a)` on `{a ∈ Φ^+ \ {b} | s_b(a) ∉ Φ^+}`. -/
theorem even_D_reductive [IsAlgClosed K]
    {F : G.Flag} (d : F.Data) (red : G.Reductive) : Even d.D := by
  let := red.domain
  obtain ⟨rank, hr_nd⟩ := root_structure K G red F d
  let p := rank.ordinary red hr_nd
  have hsp : p.parameters.RootSpaces := rank.ordinary_spaces red hr_nd
  have hinv : d.InvolutiveLongest := (hsp.longestRepresentative rank.central).involutive
  have hD_deg : (d.D : ℤ) = d.degree (∑ a ∈ d.roots, a) := by
    have ⟨_, _, hδ, _, _, hdeg⟩ := face_empty hsp.support p.expansion hinv
    rw [← hδ]; exact hdeg.symm
  -- It suffices to show `2 ∣ ⟨∑_{a ∈ Φ^+} a, b^∨⟩` for EVERY `b ∈ d.roots`.
  have heven_root : ∀ b ∈ d.roots, (2 : ℤ) ∣ Lattice.pair (∑ a ∈ d.roots, a) (d.coroot b) := by
    intro b hb
    let sb := d.rootReflection b
    have hsb_inv : ∀ x, sb (sb x) = x := fun x => by
      dsimp only [sb]
      rw [← mul_apply_eq_comp, d.reflection_involution b hb, one_apply_eq_self]
    have hsb_b : sb b = -b := d.reflection_neg b hb
    have hbb : Lattice.pair b (d.coroot b) = 2 := (d.reflection b hb).1
    let Aset := d.roots.filter (fun a => sb a ∈ d.roots)
    let Bset := d.roots.filter (fun a => sb a ∉ d.roots)
    have hsplit : ∑ a ∈ d.roots, Lattice.pair a (d.coroot b) =
        (∑ a ∈ Aset, Lattice.pair a (d.coroot b)) + (∑ a ∈ Bset, Lattice.pair a (d.coroot b)) :=
      (Finset.sum_filter_add_sum_filter_not d.roots (fun a => sb a ∈ d.roots) _).symm
    rw [Lattice.sum_pair, hsplit]
    -- Part 1: `sb` permutes `Aset` and negates `pair · (coroot b)`, so the `Aset` sum is `0`.
    have hA_sum : ∑ a ∈ Aset, Lattice.pair a (d.coroot b) = 0 := by
      have hsb_pair : ∀ x, Lattice.pair (sb x) (d.coroot b) = -Lattice.pair x (d.coroot b) := fun x => by
        rw [reflection_apply, sub_pair, smul_pair, hbb]
        ring
      have hbij : ∑ a ∈ Aset, Lattice.pair (sb a) (d.coroot b) =
          ∑ a ∈ Aset, Lattice.pair a (d.coroot b) := by
        refine Finset.sum_bij (fun a _ => sb a) (fun a ha => ?_) (fun a₁ _ a₂ _ h => ?_)
          (fun a ha => ?_) (fun _ _ => rfl)
        · rw [Finset.mem_filter] at ha ⊢
          exact ⟨ha.2, by rw [hsb_inv]; exact ha.1⟩
        · have := congrArg sb h; rwa [hsb_inv, hsb_inv] at this
        · rw [Finset.mem_filter] at ha
          exact ⟨sb a, Finset.mem_filter.mpr ⟨ha.2, by rw [hsb_inv]; exact ha.1⟩, hsb_inv a⟩
      simp_rw [hsb_pair, Finset.sum_neg_distrib] at hbij
      omega
    -- Part 2: `b ∈ Bset`, and on `Bset.erase b`, `τ(a) = -sb a` is a fixed-point-free involution
    -- preserving `pair · (coroot b)`.
    have hb_mem : b ∈ Bset := by
      rw [Finset.mem_filter]
      refine ⟨hb, ?_⟩
      rw [hsb_b]
      exact hsp.support.signed.asymmetric hb
    have hB_split : ∑ a ∈ Bset, Lattice.pair a (d.coroot b) =
        Lattice.pair b (d.coroot b) + ∑ a ∈ Bset.erase b, Lattice.pair a (d.coroot b) :=
      (Finset.add_sum_erase Bset _ hb_mem).symm
    rw [hA_sum, zero_add, hB_split, hbb]
    refine dvd_add (dvd_refl 2) ?_
    let Cset := Bset.erase b
    let τ : F.P → F.P := fun a => -(sb a)
    have hτ_inv : ∀ x, τ (τ x) = x := fun x => by
      dsimp only [τ]
      rw [map_neg, neg_neg, hsb_inv x]
    have hτ_mem : ∀ a ∈ Cset, τ a ∈ Cset := by
      intro a ha
      rw [Finset.mem_erase, Finset.mem_filter] at ha ⊢
      have hneg_pos : -sb a ∈ d.roots :=
        (hsp.support.signed b hb a ha.2.1).resolve_left ha.2.2
      refine ⟨?_, hneg_pos, ?_⟩
      · intro htb
        have h1 : sb a = -b := by
          have := congrArg Neg.neg htb
          simpa [τ] using this
        have h2 : a = b := by
          have := congrArg sb h1
          rw [hsb_inv a, map_neg, hsb_b, neg_neg] at this
          exact this
        exact ha.1 h2
      · change sb (-sb a) ∉ d.roots
        rw [map_neg, hsb_inv a]
        exact hsp.support.signed.asymmetric ha.2.1
    have hτ_nofix : ∀ a ∈ Cset, τ a ≠ a := by
      intro a ha hfix
      rw [Finset.mem_erase, Finset.mem_filter] at ha
      have h2a : (2 : ℤ) • a = Lattice.pair a (d.coroot b) • b := by
        have h1 : -(a - Lattice.pair a (d.coroot b) • b) = a := by
          simpa [τ, sb, reflection_apply] using hfix
        rw [neg_sub] at h1
        have h2 : Lattice.pair a (d.coroot b) • b = a + a := eq_add_of_sub_eq h1
        rw [h2, two_zsmul]
      have ha_pos : a ∈ d.roots := ha.2.1
      have haa : Lattice.pair a (d.coroot a) = 2 := (d.reflection a ha_pos).1
      have hprod4 : Lattice.pair a (d.coroot b) * Lattice.pair b (d.coroot a) = 4 := by
        have h1 := congrArg (fun x => Lattice.pair x (d.coroot a)) h2a
        rw [smul_pair, smul_pair, haa] at h1
        linarith
      have hpair_pos : 0 < Lattice.pair a (d.coroot b) := by
        have hpair_ne : Lattice.pair a (d.coroot b) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod4; omega
        by_contra hle
        push Not at hle
        have hsum0 : (2 : ℤ) • a + (-Lattice.pair a (d.coroot b)) • b = 0 := by
          rw [neg_smul, h2a, add_neg_cancel]
        have hha : 0 < d.height a := hsp.support.positive a ha_pos
        have hhb : 0 < d.height b := hsp.support.positive b hb
        have hh0 := congrArg d.height hsum0
        rw [d.height_add, d.height_zero] at hh0
        have hsm1 : d.height ((2 : ℤ) • a) = 2 * d.height a := smul_pair 2 a d.twiceRho
        have hsm2 : d.height ((-Lattice.pair a (d.coroot b)) • b) =
            (-Lattice.pair a (d.coroot b)) * d.height b := smul_pair _ b d.twiceRho
        rw [hsm1, hsm2] at hh0
        nlinarith
      have hcases : Lattice.pair a (d.coroot b) = 1 ∨ Lattice.pair a (d.coroot b) = 2 ∨
          Lattice.pair a (d.coroot b) = 4 := by
        have hba_pos : 0 < Lattice.pair b (d.coroot a) := by nlinarith
        have hle4 : Lattice.pair a (d.coroot b) ≤ 4 := by nlinarith
        interval_cases (Lattice.pair a (d.coroot b)) <;> omega
      rcases hcases with h1 | h2 | h4
      · rw [h1, one_smul, two_zsmul] at h2a
        exact hr_nd a ha_pos (h2a.symm ▸ hb)
      · rw [h2] at h2a
        exact ha.1 (smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0) h2a)
      · rw [h4] at h2a
        have h2b : (2 : ℤ) • b = a := by
          apply smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0)
          dsimp only
          rw [smul_smul, h2a]
          rfl
        rw [two_zsmul] at h2b
        exact hr_nd b hb (h2b.symm ▸ ha_pos)
    have hτ_val : ∀ a : F.P, Lattice.pair (τ a) (d.coroot b) = Lattice.pair a (d.coroot b) := fun a => by
      dsimp only [τ, sb]
      rw [neg_pair, reflection_apply, sub_pair, smul_pair, hbb]
      ring
    -- Sum of a `τ`-invariant function over a finite set with a fixed-point-free involution `τ` is even!
    have heven_inv : ∀ (T : Finset F.P), (∀ x ∈ T, τ x ∈ T) → (∀ x ∈ T, τ x ≠ x) →
        (2 : ℤ) ∣ ∑ x ∈ T, Lattice.pair x (d.coroot b) := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hT_mem hT_nofix
        by_cases hemp : T = ∅
        · subst hemp; simp
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          let T' := (T.erase x).erase (τ x)
          have hτx_mem : τ x ∈ T.erase x := Finset.mem_erase.mpr ⟨hT_nofix x hx, hT_mem x hx⟩
          have hT'_sub : T' ⊂ T :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
               fun h => Finset.notMem_erase x T (by
                 have hxT' : x ∈ T' := h.symm ▸ hx
                 exact (Finset.mem_erase.mp hxT').2)⟩
          have hT'_mem : ∀ y ∈ T', τ y ∈ T' := by
            intro y hy
            have hy1 := Finset.mem_erase.mp hy
            have hy2 := Finset.mem_erase.mp hy1.2
            refine Finset.mem_erase.mpr ⟨fun h => hy2.1 (by have := congrArg τ h; rwa [hτ_inv, hτ_inv] at this),
              Finset.mem_erase.mpr ⟨fun h => hy1.1 (by have := congrArg τ h; rwa [hτ_inv] at this),
                hT_mem y hy2.2⟩⟩
          have hT'_nofix : ∀ y ∈ T', τ y ≠ y := fun y hy => hT_nofix y (hT'_sub.1 hy)
          have hsum_step : ∑ y ∈ T, Lattice.pair y (d.coroot b) =
              Lattice.pair x (d.coroot b) + Lattice.pair (τ x) (d.coroot b) +
                ∑ y ∈ T', Lattice.pair y (d.coroot b) := by
            rw [← Finset.add_sum_erase T _ hx, ← Finset.add_sum_erase (T.erase x) _ hτx_mem, add_assoc]
          rw [hsum_step, hτ_val x, ← two_mul]
          exact dvd_add (dvd_mul_right 2 _) (ih T' hT'_sub hT'_mem hT'_nofix)
    exact heven_inv Cset hτ_mem hτ_nofix
  have hpair_sum_r : ∀ (x : F.P) (S : Finset F.P) (f : F.P → F.Y),
      Lattice.pair x (∑ b ∈ S, f b) = ∑ b ∈ S, Lattice.pair x (f b) := by
    intro x S f
    induction S using Finset.induction_on with
    | empty => simp [Lattice.pair]
    | @insert b U hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, Lattice.pair_add, ih]
  have hdvd : (2 : ℤ) ∣ (d.D : ℤ) := by
    rw [hD_deg]
    change (2 : ℤ) ∣ Lattice.pair (∑ a ∈ d.roots, a) (∑ b ∈ d.cascade, d.coroot b)
    rw [hpair_sum_r]
    exact Finset.dvd_sum fun b hb => heven_root b (d.recursion.subset hb)
  obtain ⟨k, hk⟩ := hdvd
  have hk_nn : 0 ≤ k := by omega
  exact ⟨k.toNat, by omega⟩

/-- **100% UNCONDITIONAL Category A Theorem — Full Nullcone `Z = 𝒩` (`A_𝒩 = H_G`)**:
Covers every claim of `inputs/cohomology.tex` L3161–3172 and L3197–3201 for EVERY connected
reductive group `G` over an algebraically closed field of characteristic 2 with ZERO extra
hypotheses:
1. `hilbSeries G.internalGrading = ∑_{λ ∈ d.Λ} (dim_K ∇(λ)) t^{d(λ)}`,
2. `Even d.D`, `D_J d ∅ = d.D`, `d.degree (deltaFace d ∅) = d.D`,
3. Linear Noether normalization `ℓ : σ → G.Cone` (`|σ| = d.D`) and squares `x : σ → G.H`
   (`G.evalH (x i) = (ℓ i)²`, `System K _ 2 x`),
4. `Regular.Chain x ∅`, Artinian Gorenstein quotient `PairingAt K x _ d.D` + perfect
   multiplication pairing in socle degree `d.D`,
5. `FreeBasis K _ 2 w x g`, `(1 - t²)^{d.D} * hilbSeries G.internalGrading = ofPoly (numPolyZ w)`,
   `h_𝒩.coeff j = dim_K (H_G / (x))_j`, exact degree `d.D`, `h_𝒩(0) = h_𝒩(d.D) = 1`,
   palindromic `h_𝒩.reverse = h_𝒩`,
6. **Evaluation at 1**: `∃ degN, HasConeDegree (coneGradingReg G) d.D degN ∧ h_𝒩.eval 1 = 2 ^ d.f * degN`,
7. **Castelnuovo–Mumford regularity `= 0`**:
   `∀ p q, Nontrivial (LocalCohomology G.cupGrading p q) → p = d.D ∧ q ≤ -d.D ∧ p + q ≤ 0`,
   and `Nontrivial (LocalCohomology G.cupGrading d.D (-d.D))`.
   *(Note: scalar Hilbert-series palindromicity + `Even d.D` are proved here; the `T`-equivariant
   character-series rational reciprocity `P_G(t⁻¹) = t^D P_G(t)` in `ℤ[P](t)` at L3162–3169 is
   outside the formalized scope.)* -/
theorem poincare_full_nullcone [IsAlgClosed K]
    {F : G.Flag} (d : F.Data) (red : G.Reductive) :
    let _ : IsDomain G.Cone := CharTwo.G2SL4.reductive_cone_isDomain G red F d
    let _ : IsDomain G.H := CharTwo.G2SL4.reductive_H_isDomain G red F d
    hilbSeries G.internalGrading =
      Formal.sum (fun i : d.Λ => (Module.finrank K (d.nabla i.val) : ℤ))
        d.charDegree (d.charDegree_finite red) ∧
    Even d.D ∧
    D_J d ∅ = d.D ∧
    d.degree (deltaFace d ∅) = d.D ∧
    (∃ (σ : Type) (_ : Fintype σ) (ℓ : σ → G.Cone) (x : σ → G.H),
      Fintype.card σ = d.D ∧
      Normalize.Normalized ((coneGradingReg G).part 1) ℓ ∧
      (∀ i, G.evalH (x i) = (ℓ i) ^ 2) ∧
      System K (fun q z => z ∈ G.cupDegree q) 2 x ∧
      Regular.Chain x ∅ ∧
      PairingAt K x (fun q z => z ∈ G.cupDegree q) d.D ∧
      (∃ φ : (G.H ⧸ generated x Finset.univ) →ₗ[K] K,
        (∀ (q : ℤ) (y : G.H ⧸ generated x Finset.univ),
          q ≠ (d.D : ℤ) → y ∈ FreeBasis.quotPart G.internalGrading x q → φ y = 0) ∧
        (∀ (q : ℕ) (y : G.H ⧸ generated x Finset.univ),
          y ∈ FreeBasis.quotPart G.internalGrading x q → y ≠ 0 →
          q ≤ d.D ∧ ∃ z ∈ FreeBasis.quotPart G.internalGrading x (d.D - q : ℕ), φ (y * z) ≠ 0)) ∧
      ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → G.H),
        FreeBasis K (fun q z => z ∈ G.cupDegree q) 2 w x g ∧
        (1 - seriesT ^ 2) ^ d.D * hilbSeries G.internalGrading = ofPoly (numPolyZ w) ∧
        (∀ j, (numPoly w).coeff j = Module.finrank K (FreeBasis.quotPart G.internalGrading x (j : ℤ))) ∧
        (numPoly w).natDegree = d.D ∧
        (numPoly w).coeff 0 = 1 ∧
        (numPoly w).coeff d.D = 1 ∧
        (numPoly w).reverse = numPoly w ∧
        (∀ j ≤ d.D, (numPoly w).coeff (d.D - j) = (numPoly w).coeff j) ∧
        (∃ degN : ℕ,
          HasConeDegree (coneGradingReg G) d.D degN ∧
          (numPoly w).eval 1 = 2 ^ d.f * degN)) ∧
    ((∀ (p : ℕ) (q : ℤ), Nontrivial (Canonical.LocalCohomology G.cupGrading p q) →
      p = d.D ∧ q ≤ -(d.D : ℤ) ∧ (p : ℤ) + q ≤ 0) ∧
     Nontrivial (Canonical.LocalCohomology G.cupGrading d.D (-(d.D : ℤ)))) := by
  classical
  let := red.domain
  let := CharTwo.G2SL4.reductive_cone_isDomain G red F d
  let := CharTwo.G2SL4.reductive_H_isDomain G red F d
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  obtain ⟨rank, hr_nd⟩ := root_structure K G red F d
  let p_ord := rank.ordinary red hr_nd
  have hsp : p_ord.parameters.RootSpaces := rank.ordinary_spaces red hr_nd
  have hinv : d.InvolutiveLongest := (hsp.longestRepresentative rank.central).involutive
  have ⟨_, _, _, _, hD_empty, hdeg_empty⟩ := face_empty hsp.support p_ord.expansion hinv
  have heven := even_D_reductive G d red
  have hhilb := (hilbSeries_cup_eq_nabla_sum G d red).1
  -- Normalization of `G.H` (`cup_normalization`).
  obtain ⟨hnorm, _⟩ := d.cup_normalization red
  -- Regularity `= 0` via `Normalization.local_dual` + `regularity_of_canonical`.
  have hidx_eq : G.internalGrading.indexed = G.cupGrading := by
    have hsp_eq : G.internalGrading.indexed.space = G.cupGrading.space := by
      funext q; ext x; rfl
    cases h1 : G.internalGrading.indexed
    cases h2 : G.cupGrading
    rw [h1, h2] at hsp_eq
    simp only [IndexedAlgebra.mk.injEq]
    exact hsp_eq
  have hdual := hnorm.local_dual G.internalGrading
  have hreg : (∀ (p : ℕ) (q : ℤ), Nontrivial (Canonical.LocalCohomology G.cupGrading p q) →
      p = d.D ∧ q ≤ -(d.D : ℤ) ∧ (p : ℤ) + q ≤ 0) ∧
      Nontrivial (Canonical.LocalCohomology G.cupGrading d.D (-(d.D : ℤ))) := by
    have hreg0 := regularity_of_canonical G.internalGrading
      (hidx_eq.symm ▸ hdual.2) (hidx_eq.symm ▸ hdual.1)
    rw [hidx_eq] at hreg0
    simpa only [sub_self] using hreg0
  -- Connectedness of `G.H` (`cupDegree 0 = K · 1` via `G.evalH` embedding into `G.Cone`).
  have hι_inj : Function.Injective G.evalH :=
    CharTwo.G2SL4.evalH_injective_of_reductive G red
  have hι_graded : ∀ q x, x ∈ G.cupDegree q ↔ conePart G q (G.evalH x) :=
    evalH_graded_iff_conePart G hι_inj
  have hcH : Connected K (fun q z => z ∈ G.cupDegree q) := by
    intro x hx
    have hcx := (hι_graded 0 x).mp hx
    obtain ⟨c, hc⟩ := (standardGraded_cone G).connected (G.evalH x) hcx
    refine ⟨c, hι_inj ?_⟩
    rw [AlgHom.commutes, hc]
  -- Extract degree-2 square system of parameters on `G.H` from `G.Cone`.
  obtain ⟨σ, hσ, ℓ, x, hℓ, hx, hx_sys⟩ :=
    exists_square_system_of_orbit_sandwich (coneGradingReg G) (standardGraded_cone G)
      G.evalH hι_inj hι_graded G.evalH_squares
  -- Unpack `hnorm` as a `k = 1` rescaled presentation!
  obtain ⟨d₀, σ₀, B₀, hσ₀, hB₀, w₀, r₀, g₀, b₀, τ₀, P₀, hD_card, hwb₀, hτ₀⟩ := hnorm
  have hP₁ : Presentation K (rescalePart (fun q z => z ∈ G.cupDegree q) 1) (1 * d₀)
      (fun b => 1 * w₀ b) r₀ g₀ := by
    have heqP : rescalePart (fun q z => z ∈ G.cupDegree q) 1 = (fun q z => z ∈ G.cupDegree q) := by
      funext q z
      unfold rescalePart
      rw [Nat.cast_one, ite_eq_left (one_dvd q), Int.ediv_one]
    have h1d : 1 * d₀ = d₀ := one_mul d₀
    have h1w : (fun b : B₀ => 1 * w₀ b) = w₀ := funext fun b => one_mul (w₀ b)
    rw [heqP, h1d, h1w]
    exact P₀
  have hshift : d₀ * Fintype.card σ₀ = d.D + w₀ b₀ := by
    rw [hwb₀, hD_card]
    have hpos := P₀.pos
    have : (d₀ - 1) * Fintype.card σ₀ + Fintype.card σ₀ = d₀ * Fintype.card σ₀ := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ hpos
    omega
  obtain ⟨hcard_eq, hchain, _, hpair, B, hB, w, g, FB, hser, hquot, hnatDeg, hc0, hctop,
      hrev, hsym⟩ :=
    poincare_of_rescaled_presentation G.internalGrading hcH (by decide : 0 < 1) P₀.pos hP₁
      ⟨τ₀, hτ₀⟩ hshift hx_sys
  have hcard_D : Fintype.card σ = d.D := hcard_eq.trans hD_card.symm
  have h2sub : 2 * Fintype.card σ - d.D = d.D := by omega
  rw [hcard_D] at hser
  rw [h2sub] at hpair hnatDeg hctop hsym
  have hperf := perfect_pairing_of_pairingAt G.internalGrading hpair
  have heval1 := eval_one_eq_field_degree_mul_coneDegree (coneGradingReg G)
    (standardGraded_cone G).connected G.evalH hι_inj G.evalH_squares hℓ hx hx_sys FB
  rw [hcard_D] at heval1
  obtain ⟨degN, hdegN, heval_eq⟩ := heval1
  have hfr := finrank_sqSubring_eq_degree G.evalH hι_inj G.evalH_squares
    (CharTwo.G2SL4.sqMapH G red) (CharTwo.G2SL4.evalH_sqMapH G red)
    (CharTwo.G2SL4.sqMapH_injective G red)
  have hfdeg := CharTwo.G2SL4.sqMapH_field_degree G red F d
  rw [hfr, hfdeg] at heval_eq
  exact ⟨hhilb, heven, hD_empty, hdeg_empty,
    ⟨σ, hσ, ℓ, x, hcard_D, hℓ, hx, hx_sys, hchain, hpair, hperf,
      B, hB, w, g, FB, hser, hquot, hnatDeg, hc0, hctop, hrev, hsym,
      ⟨degN, hdegN, heval_eq⟩⟩,
    hreg⟩

/-- **Instantiability Witness for `poincare_orbit_closure`**: For every connected reductive `G`
over algebraically closed char-2 `K`, the full nullcone (`J = ∅`, `R = G.H`, `S = G.Cone`,
`ι = G.evalH`) literally constructs the exact `Untwist`-based `Transfer.Split` hypothesis of
`poincare_orbit_closure` from `(theoremB K G red F d).comparison`. -/
theorem full_nullcone_orbit_split [IsAlgClosed K]
    {F : G.Flag} (d : F.Data) (red : G.Reductive) :
    Nonempty (Transfer.Split K (faceDegreePart d ∅)
      (fun q (z : Untwist K G.H) => z.val ∈ G.cupDegree q)) := by
  let := red.domain
  let := d.cartan_domain red
  have hc := (theoremB K G red F d).cohomological
  obtain ⟨E⟩ := hc.associated
  let T := E.split d.cartanDegreeGrading G.untwistGrading
  have hface_empty : face d ∅ = d.Λ := by ext x; simp [mem_face]
  let e : cartanFace d ∅ ≃ₐ[K] d.Cartan :=
    AlgEquiv.ofAlgHom (faceIncl d ∅) (faceProj d ∅ (Finset.empty_subset _))
      (by
        apply AlgHom.ext; intro x; apply Indexed.ext; intro i
        rw [AlgHom.comp_apply, AlgHom.id_apply, faceIncl_coeff]
        have hi : i.val ∈ face d ∅ := hface_empty.symm ▸ i.property
        rw [dite_eq_left hi, faceProj_coeff]
        rfl)
      (faceProj_comp_faceIncl d ∅ (Finset.empty_subset _))
  refine ⟨{
    lift := e.toLinearEquiv.trans T.lift
    graded := fun q x => by
      change G.untwistPart q (T.lift (e x)) ↔ faceDegreePart d ∅ q x
      rw [T.graded q (e x)]
      exact faceIncl_degree d ∅ q x
    proj := fun n => e.symm.toLinearEquiv.toLinearMap.comp
      ((T.proj n).comp e.toLinearEquiv.toLinearMap)
    project := fun {q x} hx i => by
      change faceDegreePart d ∅ q (e.symm (T.proj i (e x)))
      rw [← faceIncl_degree d ∅ q, show faceIncl d ∅ (e.symm (T.proj i (e x))) = T.proj i (e x)
        from e.apply_symm_apply _]
      exact T.project ((faceIncl_degree d ∅ q x).mpr hx) i
    orthogonal := fun i j x => by
      change e.symm (T.proj i (e (e.symm (T.proj j (e x))))) = _
      rw [e.apply_symm_apply, T.orthogonal i j (e x)]
      split_ifs <;> simp
    decompose := fun x => by
      obtain ⟨S, hS⟩ := T.decompose (e x)
      refine ⟨S, ?_⟩
      change ∑ i ∈ S, e.symm (T.proj i (e x)) = x
      rw [← map_sum, hS, e.symm_apply_apply]
    leading := fun {n m x y} hx hy i hi => by
      have hx' : T.proj n (e x) = e x := by
        have := congrArg e hx
        simpa using this
      have hy' : T.proj m (e y) = e y := by
        have := congrArg e hy
        simpa using this
      change e.symm (T.proj i (e (e.symm (T.lift.symm (T.lift (e x) * T.lift (e y)))))) = _
      rw [e.apply_symm_apply, T.leading hx' hy' i hi]
      split_ifs with h
      · rw [← map_mul, e.symm_apply_apply]
      · exact map_zero e.symm
  }⟩

end FullNullcone

/-! ## Section 4: Concrete Examples — `SL₃` and `SL₄ / G₂` (`inputs/cohomology.tex` L3202–3212) -/

section ConcreteExamples

/-- Helper: coefficient recurrence for multiplying by `(1 - X^2)` in `ℤ[X]`. -/
private theorem coeff_mul_one_sub_X_sq (p : Polynomial ℤ) (n : ℕ) :
    (p * (1 - Polynomial.X ^ 2)).coeff n =
      p.coeff n - if 2 ≤ n then p.coeff (n - 2) else 0 := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']

/-- Every odd-degree coefficient of `(1 - X^2)^m` vanishes. -/
private theorem coeff_one_sub_X_sq_pow_odd (m : ℕ) :
    ∀ n : ℕ, n % 2 = 1 → ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff n = 0 := by
  induction m with
  | zero =>
    intro n hn
    rw [pow_zero, Polynomial.coeff_one, ite_eq_right (by omega)]
  | succ m ih =>
    intro n hn
    rw [pow_succ, coeff_mul_one_sub_X_sq, ih n hn]
    by_cases h2 : 2 ≤ n
    · rw [ite_eq_left h2, ih (n - 2) (by omega), sub_self]
    · rw [ite_eq_right h2, sub_self]

/-- Helper: computing `(1 - X^2)^m * H(t)` coefficient by coefficient in `Formal.Series ℤ`. -/
theorem hilb_numPoly_coeff_eq {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop} (G : Grading (algebraMap K R) H)
    {B : Type} [Fintype B] {w : B → ℕ} {m : ℕ}
    (hser : (1 - seriesT ^ 2) ^ m * hilbSeries G = ofPoly (numPolyZ w)) (n : ℕ) :
    ((numPoly w).coeff n : ℤ) =
      ∑ x ∈ Finset.antidiagonal n,
        ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff x.1 *
          (Module.finrank K (G.part (x.2 : ℤ)) : ℤ) := by
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single () n)) hser
  have hden : (1 - seriesT ^ 2 : Formal.Series ℤ) ^ m =
      ofPoly ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ m) := by
    rw [ofPoly_pow, ofPoly_sub, ofPoly_one, ofPoly_X_pow]
  rw [hden, coeff_mul_series_single, ofPoly_coeff, numPolyZ_coeff] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ofPoly_coeff, hilbSeries_coeff]

/-- **Concrete Example 1 — `SL₃` (`inputs/cohomology.tex` L3205, L3210), 100% UNCONDITIONAL**:
For `G = SL₃` over ANY algebraically closed characteristic-2 field `K`:
- `D = 4`, `f = 0`, odd cohomology vanishes, `dim H^2 = 8` (`dim H^{2a} = (a+1)^3`),
- exact Hilbert numerator `h_𝒩(t) = 1 + 4 t² + t⁴` (`= 1 + 4s + s²`),
- `h_𝒩(1) = 6` and `deg 𝒩_{SL₃} = 6`,
- Castelnuovo–Mumford regularity `= 0`. -/
theorem poincare_SL3 (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    let G := CharTwo.SL3.group K
    let d := CharTwo.SL3.stdData K
    d.D = 4 ∧ d.f = 0 ∧
    Module.finrank K (G.Hq 2) = 8 ∧
    (∀ a : ℕ, G.Hq (2 * a + 1) = ⊥) ∧
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ),
      (1 - seriesT ^ 2) ^ 4 * hilbSeries G.internalGrading = ofPoly (numPolyZ w) ∧
      numPoly w = 1 + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 4 ∧
      (numPoly w).eval 1 = 6 ∧
      HasConeDegree (coneGradingReg G) 4 6 ∧
      ((∀ (p : ℕ) (q : ℤ), Nontrivial (Canonical.LocalCohomology G.cupGrading p q) →
        p = 4 ∧ q ≤ -4 ∧ (p : ℤ) + q ≤ 0) ∧
       Nontrivial (Canonical.LocalCohomology G.cupGrading 4 (-4))) := by
  let G := CharTwo.SL3.group K
  let d := CharTwo.SL3.stdData K
  let red := CharTwo.SL3.reductive K
  have hD : d.D = 4 := CharTwo.SL3.stdData_D K
  have hf : d.f = 0 := CharTwo.SL3.stdData_f K
  have hodd : ∀ a : ℕ, G.Hq (2 * a + 1) = ⊥ := fun a => (CharTwo.SL3.odd_cohomology_vanish K a).1
  have heven_dim : ∀ a : ℕ, Module.finrank K (G.Hq (2 * a)) = (a + 1) ^ 3 := fun a => by
    rw [← finrank_untwist_sub (G.Hq (2 * a))]
    exact CharTwo.SL3.finrank_Hq_even K a
  have hpart_dim : ∀ n : ℕ, Module.finrank K (G.internalGrading.part (n : ℤ)) =
      if n % 2 = 0 then (n / 2 + 1) ^ 3 else 0 := fun n => by
    have hEq : G.internalGrading.part (n : ℤ) = G.Hq n := by
      ext x; change x ∈ G.cupDegree (n : ℤ) ↔ x ∈ G.Hq n
      rw [AffineGroup.cupDegree, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
    rw [hEq]
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he]
      have hn : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn]
      exact heven_dim (n / 2)
    · rw [ite_eq_right he]
      have hn : n = 2 * (n / 2) + 1 := by omega
      rw [hn, hodd (n / 2), finrank_bot]
  have hdim2 : Module.finrank K (G.Hq 2) = 8 := by
    simpa using heven_dim 1
  obtain ⟨_, _, _, _, ⟨σ, hσ, ℓ, x, _, _, _, _, _, _, _, B, hB, w, g, _,
      hser, _, hnatDeg, hc0, hctop, hrev, hsym, ⟨degN, hdegN, heval1⟩⟩, hreg⟩ :=
    poincare_full_nullcone G d red
  rw [hD] at hser hnatDeg hctop hsym hdegN hreg
  rw [hf] at heval1
  have hpoly4 : (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 4 =
      1 - 4 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 6 + Polynomial.X ^ 8 := by
    ring
  have hcoeff_eq : ∀ n : ℕ, ((numPoly w).coeff n : ℤ) =
      ∑ x ∈ Finset.antidiagonal n,
        ((1 - 4 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 6 +
          Polynomial.X ^ 8 : Polynomial ℤ).coeff x.1) *
          ((if x.2 % 2 = 0 then (x.2 / 2 + 1) ^ 3 else 0 : ℕ) : ℤ) := fun n => by
    rw [hilb_numPoly_coeff_eq G.internalGrading hser n, hpoly4]
    refine Finset.sum_congr rfl fun p _ => by rw [hpart_dim p.2]
  have hc1 : (numPoly w).coeff 1 = 0 := by
    have h := hcoeff_eq 1
    rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide] at h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow] at h
    exact_mod_cast h
  have hc2 : (numPoly w).coeff 2 = 4 := by
    have h := hcoeff_eq 2
    rw [show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide] at h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow] at h
    exact_mod_cast h
  have hc3 : (numPoly w).coeff 3 = 0 := by
    simpa [hc1] using hsym 1 (by decide : 1 ≤ 4)
  have hnum_eq : numPoly w = 1 + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 4 := by
    ext n
    by_cases hle : n ≤ 4
    · interval_cases n
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hc0]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hc1]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hc2]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hc3]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hctop]; norm_num
    · have hgt : (numPoly w).natDegree < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X_pow, ite_eq_right (by omega : n ≠ 0),
        ite_eq_right (by omega : n ≠ 2), ite_eq_right (by omega : n ≠ 4)]
      norm_num
  have hev6 : (numPoly w).eval 1 = 6 := by
    rw [hnum_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
    norm_num
  have hdeg6 : degN = 6 := by
    rw [hev6, pow_zero, one_mul] at heval1
    exact heval1.symm
  rw [hdeg6] at hdegN
  exact ⟨hD, hf, hdim2, hodd, B, hB, w, hser, hnum_eq, hev6, hdegN, hreg⟩

/-! ### `SL₄` and `G₂` (`inputs/cohomology.tex` L3207–3212) -/

attribute [local instance] CharTwo.G2SL4.SL4.finite_type

/-- For `SL₄`, every `λ ∈ (SL4.stdData K).Λ` has even degree `d(λ)` and is a nonnegative integer
combination of `ω₀ + ω₂` (degree 2) and `ω₁` (degree 2). -/
theorem SL4_mem_Λ_iff (K : Type) [Field K] [CharP K 2] [Infinite K] (x : Lattice 3) :
    x ∈ (CharTwo.G2SL4.SL4.stdData K).Λ ↔
      ∃ a b : ℕ, x = a • (CharTwo.G2SL4.SL4.ω₀ + CharTwo.G2SL4.SL4.ω₂) + b • CharTwo.G2SL4.SL4.ω₁ := by
  let d := CharTwo.G2SL4.SL4.stdData K
  rw [d.mem_Λ]
  constructor
  · rintro ⟨hw, hdom⟩
    have hc0 : d.coroot CharTwo.G2SL4.SL4.α₀ = ![1, -1, 0] := by
      change CharTwo.G2SL4.SL4.corootMap CharTwo.G2SL4.SL4.α₀ = _; decide
    have hc1 : d.coroot CharTwo.G2SL4.SL4.α₁ = ![0, 1, -1] := by
      change CharTwo.G2SL4.SL4.corootMap CharTwo.G2SL4.SL4.α₁ = _; decide
    have hc2 : d.coroot CharTwo.G2SL4.SL4.α₂ = ![0, 0, 1] := by
      change CharTwo.G2SL4.SL4.corootMap CharTwo.G2SL4.SL4.α₂ = _; decide
    have h0 := hdom CharTwo.G2SL4.SL4.α₀ (show CharTwo.G2SL4.SL4.α₀ ∈ CharTwo.G2SL4.SL4.posRoots by decide)
    have h1 := hdom CharTwo.G2SL4.SL4.α₁ (show CharTwo.G2SL4.SL4.α₁ ∈ CharTwo.G2SL4.SL4.posRoots by decide)
    have h2 := hdom CharTwo.G2SL4.SL4.α₂ (show CharTwo.G2SL4.SL4.α₂ ∈ CharTwo.G2SL4.SL4.posRoots by decide)
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2
    have hx0 := congrFun hw 0
    have hx1 := congrFun hw 1
    have hx2 := congrFun hw 2
    simp only [d, CharTwo.G2SL4.SL4.stdData, CharTwo.G2SL4.SL4.w0Equiv,
      Lattice.pair, Fin.sum_univ_three,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 hx0 hx1 hx2
    have ha_nn : 0 ≤ x 2 := by omega
    have hb_nn : 0 ≤ x 1 - x 2 := by omega
    refine ⟨x 2 |>.toNat, (x 1 - x 2).toNat, ?_⟩
    funext i
    fin_cases i <;>
      simp [CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂] <;> omega
  · rintro ⟨a, b, rfl⟩
    have hc0 : d.coroot CharTwo.G2SL4.SL4.α₀ = ![1, -1, 0] := by
      change CharTwo.G2SL4.SL4.corootMap CharTwo.G2SL4.SL4.α₀ = _; decide
    have hc1 : d.coroot CharTwo.G2SL4.SL4.α₁ = ![0, 1, -1] := by
      change CharTwo.G2SL4.SL4.corootMap CharTwo.G2SL4.SL4.α₁ = _; decide
    have hc2 : d.coroot CharTwo.G2SL4.SL4.α₂ = ![0, 0, 1] := by
      change CharTwo.G2SL4.SL4.corootMap CharTwo.G2SL4.SL4.α₂ = _; decide
    have hc01 : d.coroot CharTwo.G2SL4.SL4.α₀₁ = ![1, 0, -1] := by
      change CharTwo.G2SL4.SL4.corootMap CharTwo.G2SL4.SL4.α₀₁ = _; decide
    have hc12 : d.coroot CharTwo.G2SL4.SL4.α₁₂ = ![0, 1, 0] := by
      change CharTwo.G2SL4.SL4.corootMap CharTwo.G2SL4.SL4.α₁₂ = _; decide
    have hc012 : d.coroot CharTwo.G2SL4.SL4.α₀₁₂ = ![1, 0, 0] := by
      change CharTwo.G2SL4.SL4.corootMap CharTwo.G2SL4.SL4.α₀₁₂ = _; decide
    refine ⟨?_, ?_⟩
    · funext i
      fin_cases i <;>
        simp [d, CharTwo.G2SL4.SL4.stdData, CharTwo.G2SL4.SL4.w0Equiv,
          CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂] <;> omega
    · intro r hr
      simp only [d, CharTwo.G2SL4.SL4.stdData, CharTwo.G2SL4.SL4.posRoots,
        Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hc0]; simp [CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂,
          Lattice.pair, Fin.sum_univ_three]; omega
      · rw [hc1]; simp [CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂,
          Lattice.pair, Fin.sum_univ_three]
      · rw [hc2]; simp [CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂,
          Lattice.pair, Fin.sum_univ_three]
      · rw [hc01]; simp [CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂,
          Lattice.pair, Fin.sum_univ_three]; omega
      · rw [hc12]; simp [CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂,
          Lattice.pair, Fin.sum_univ_three]; omega
      · rw [hc012]; simp [CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂,
          Lattice.pair, Fin.sum_univ_three]; omega

theorem SL4_degree_comb (K : Type) [Field K] [CharP K 2] [Infinite K] (a b : ℕ) :
    (CharTwo.G2SL4.SL4.stdData K).degree
      (a • (CharTwo.G2SL4.SL4.ω₀ + CharTwo.G2SL4.SL4.ω₂) + b • CharTwo.G2SL4.SL4.ω₁) =
      2 * (a + b : ℤ) := by
  have hη : (CharTwo.G2SL4.SL4.stdData K).η = (![1, 1, -1] : Lattice 3) := by
    change ∑ r ∈ ({CharTwo.G2SL4.SL4.α₀₁₂, CharTwo.G2SL4.SL4.α₁} : Finset (Lattice 3)),
      CharTwo.G2SL4.SL4.corootMap r = ![1, 1, -1]
    rw [Finset.sum_pair (by decide)]
    decide
  change Lattice.pair _ (CharTwo.G2SL4.SL4.stdData K).η = _
  rw [hη]
  simp [CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂,
    Lattice.pair, Fin.sum_univ_three]
  ring

/-- Odd cohomology of `SL₄` vanishes unconditionally (`H^{2a+1}(SL₄) = 0`), and `dim H^2`,
`dim H^4` decompose into the exact Weyl-module sums from `cohomology.tex` L3211. -/
theorem SL4_even_and_low_degree_decomp (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    let G := CharTwo.G2SL4.SL4.group K
    let d := CharTwo.G2SL4.SL4.stdData K
    (∀ a : ℕ, G.Hq (2 * a + 1) = ⊥) ∧
    Module.finrank K (G.Hq 2) =
      Module.finrank K (d.nabla (CharTwo.G2SL4.SL4.ω₀ + CharTwo.G2SL4.SL4.ω₂)) +
      Module.finrank K (d.nabla CharTwo.G2SL4.SL4.ω₁) ∧
    Module.finrank K (G.Hq 4) =
      Module.finrank K (d.nabla (2 • (CharTwo.G2SL4.SL4.ω₀ + CharTwo.G2SL4.SL4.ω₂))) +
      Module.finrank K (d.nabla ((CharTwo.G2SL4.SL4.ω₀ + CharTwo.G2SL4.SL4.ω₂) + CharTwo.G2SL4.SL4.ω₁)) +
      Module.finrank K (d.nabla (2 • CharTwo.G2SL4.SL4.ω₁)) := by
  let G := CharTwo.G2SL4.SL4.group K
  let d := CharTwo.G2SL4.SL4.stdData K
  let red := CharTwo.G2SL4.SL4.reductive K
  have hodd : ∀ a : ℕ, G.Hq (2 * a + 1) = ⊥ := by
    intro a
    have hfin := finrank_Hq_eq_sum_nabla G d red (2 * a + 1)
    have hemp : (d.charDegree_finite red (2 * a + 1)).toFinset = ∅ := by
      ext i
      simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]
      intro hdeg
      obtain ⟨u, v, huv⟩ := (SL4_mem_Λ_iff K i.val).mp i.property
      have h1 := d.charDegree_eq red i
      rw [hdeg, huv, SL4_degree_comb K u v] at h1
      omega
    rw [hemp, Finset.sum_empty] at hfin
    let : Module.Finite K (Untwist.sub (G.Hq (2 * a + 1))) :=
      (theoremB K G red (CharTwo.G2SL4.SL4.stdFlag K) d).character.finite_degree (2 * a + 1)
    have hdim0 : Module.finrank K (Untwist.sub (G.Hq (2 * a + 1))) = 0 := by
      rw [finrank_untwist_sub, hfin]
    have hsub : Subsingleton (Untwist.sub (G.Hq (2 * a + 1))) :=
      Module.subsingleton_of_rank_zero (R := K) (by
        rw [← Module.finrank_eq_rank (R := K), hdim0, Nat.cast_zero])
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx0 : (⟨Untwist.of K G.H x, hx⟩ : Untwist.sub (G.Hq (2 * a + 1))) = 0 :=
      Subsingleton.elim _ _
    exact congrArg (fun z : Untwist.sub (G.Hq (2 * a + 1)) => Untwist.val z.val) hx0
  -- Degree 2 weights: `{(1,0), (0,1)}`.
  let l10 : d.Λ := ⟨CharTwo.G2SL4.SL4.ω₀ + CharTwo.G2SL4.SL4.ω₂,
    (SL4_mem_Λ_iff K _).mpr ⟨1, 0, by simp⟩⟩
  let l01 : d.Λ := ⟨CharTwo.G2SL4.SL4.ω₁,
    (SL4_mem_Λ_iff K _).mpr ⟨0, 1, by simp⟩⟩
  have hS2 : (d.charDegree_finite red 2).toFinset = {l10, l01} := by
    ext i
    rw [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hdeg
      obtain ⟨u, v, huv⟩ := (SL4_mem_Λ_iff K i.val).mp i.property
      have h1 := d.charDegree_eq red i
      rw [hdeg, huv, SL4_degree_comb K u v] at h1
      have huv1 : u + v = 1 := by omega
      have hcases : (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; apply Subtype.ext; simpa [l10] using huv
      · right; apply Subtype.ext; simpa [l01] using huv
    · rintro (rfl | rfl)
      · exact (d.charDegree_iff red l10 2).mpr (by simpa [l10] using SL4_degree_comb K 1 0)
      · exact (d.charDegree_iff red l01 2).mpr (by simpa [l01] using SL4_degree_comb K 0 1)
  have hdim2 : Module.finrank K (G.Hq 2) =
      Module.finrank K (d.nabla l10.val) + Module.finrank K (d.nabla l01.val) := by
    rw [finrank_Hq_eq_sum_nabla G d red 2, hS2, Finset.sum_pair]
    intro h
    have := congrArg Subtype.val h
    change CharTwo.G2SL4.SL4.ω₀ + CharTwo.G2SL4.SL4.ω₂ = CharTwo.G2SL4.SL4.ω₁ at this
    exact absurd this (by decide)
  -- Degree 4 weights: `{(2,0), (1,1), (0,2)}`.
  let l20 : d.Λ := ⟨2 • (CharTwo.G2SL4.SL4.ω₀ + CharTwo.G2SL4.SL4.ω₂),
    (SL4_mem_Λ_iff K _).mpr ⟨2, 0, by simp⟩⟩
  let l11 : d.Λ := ⟨(CharTwo.G2SL4.SL4.ω₀ + CharTwo.G2SL4.SL4.ω₂) + CharTwo.G2SL4.SL4.ω₁,
    (SL4_mem_Λ_iff K _).mpr ⟨1, 1, by simp⟩⟩
  let l02 : d.Λ := ⟨2 • CharTwo.G2SL4.SL4.ω₁,
    (SL4_mem_Λ_iff K _).mpr ⟨0, 2, by simp⟩⟩
  have hS4 : (d.charDegree_finite red 4).toFinset = {l20, l11, l02} := by
    ext i
    rw [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hdeg
      obtain ⟨u, v, huv⟩ := (SL4_mem_Λ_iff K i.val).mp i.property
      have h1 := d.charDegree_eq red i
      rw [hdeg, huv, SL4_degree_comb K u v] at h1
      have huv2 : u + v = 2 := by omega
      have hcases : (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨ (u = 0 ∧ v = 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; apply Subtype.ext; simpa [l20] using huv
      · right; left; apply Subtype.ext; simpa [l11] using huv
      · right; right; apply Subtype.ext; simpa [l02] using huv
    · rintro (rfl | rfl | rfl)
      · exact (d.charDegree_iff red l20 4).mpr (by simpa [l20] using SL4_degree_comb K 2 0)
      · exact (d.charDegree_iff red l11 4).mpr (by simpa [l11] using SL4_degree_comb K 1 1)
      · exact (d.charDegree_iff red l02 4).mpr (by simpa [l02] using SL4_degree_comb K 0 2)
  have hne20_11 : l20 ≠ l11 := fun h => by
    have h1 := congrFun (congrArg Subtype.val h) 0
    simp [l20, l11, CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂] at h1
  have hne20_02 : l20 ≠ l02 := fun h => by
    have h1 := congrFun (congrArg Subtype.val h) 0
    simp [l20, l02, CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂] at h1
  have hne11_02 : l11 ≠ l02 := fun h => by
    have h1 := congrFun (congrArg Subtype.val h) 0
    simp [l11, l02, CharTwo.G2SL4.SL4.ω₀, CharTwo.G2SL4.SL4.ω₁, CharTwo.G2SL4.SL4.ω₂] at h1
  have hdim4 : Module.finrank K (G.Hq 4) =
      Module.finrank K (d.nabla l20.val) + Module.finrank K (d.nabla l11.val) +
      Module.finrank K (d.nabla l02.val) := by
    rw [finrank_Hq_eq_sum_nabla G d red 4, hS4,
      Finset.sum_insert (by simp [hne20_11, hne20_02]),
      Finset.sum_pair hne11_02, add_assoc]
  exact ⟨hodd, hdim2, hdim4⟩

/-- Closed-form low coefficients `0, 2, 4` of `(1 - X^2)^m` in `ℤ[X]`. -/
private theorem coeff_one_sub_X_sq_pow_024 (m : ℕ) :
    ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff 0 = 1 ∧
    ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff 2 = -(m : ℤ) ∧
    ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff 4 = (m : ℤ) * ((m : ℤ) - 1) / 2 := by
  induction m with
  | zero =>
    refine ⟨by simp, by simp [Polynomial.coeff_one], by simp [Polynomial.coeff_one]⟩
  | succ m ih =>
    obtain ⟨h0, h2, h4⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, coeff_mul_one_sub_X_sq]; simp [h0]
    · rw [pow_succ, coeff_mul_one_sub_X_sq]
      simp only [le_refl, ite_true, Nat.sub_self, h2, h0]
      push_cast; ring
    · rw [pow_succ, coeff_mul_one_sub_X_sq]
      simp only [show 2 ≤ 4 by decide, ite_true, show 4 - 2 = 2 by rfl, h4, h2]
      have heven_m : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) - 1) := by
        rcases Int.even_or_odd (m : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * ((m : ℤ) - 1), by rw [ht]; ring⟩
        · exact ⟨(m : ℤ) * t, by rw [ht]; ring⟩
      obtain ⟨q, hq⟩ := heven_m
      have hq1 : (m : ℤ) * ((m : ℤ) - 1) / 2 = q := by
        rw [hq, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
      have hq2 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = 2 * (q + (m : ℤ)) := by
        push_cast; linarith
      rw [hq1, hq2, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
      ring

/-- Abstract degree-8 even-cohomology palindromic numerator template (parameterized by an
abstract reductive `G` to keep elaboration instant on concrete matrix groups like `SL₄`). -/
private theorem poincare_even_deg8_abstract
    {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (red : G.Reductive) {F : G.Flag} (d : F.Data)
    (hD : d.D = 8) (hf : d.f = 1) (hodd : ∀ a : ℕ, G.Hq (2 * a + 1) = ⊥) :
    ∃ (h : Polynomial ℕ) (degN : ℕ),
      (1 - seriesT ^ 2) ^ 8 * hilbSeries G.internalGrading =
        ofPoly (h.map (Nat.castRingHom ℤ)) ∧
      h.natDegree = 8 ∧
      h.reverse = h ∧
      (∀ k, h.coeff (2 * k + 1) = 0) ∧
      ((h.coeff 2 : ℤ) = (Module.finrank K (G.Hq 2) : ℤ) - 8) ∧
      ((h.coeff 4 : ℤ) = (Module.finrank K (G.Hq 4) : ℤ) -
        8 * (Module.finrank K (G.Hq 2) : ℤ) + 28) ∧
      HasConeDegree (coneGradingReg G) 8 degN ∧
      h.eval 1 = 2 * degN ∧
      (Module.finrank K (G.Hq 2) = 21 → Module.finrank K (G.Hq 4) = 168 →
        h = 1 + 13 * Polynomial.X ^ 2 + 28 * Polynomial.X ^ 4 +
            13 * Polynomial.X ^ 6 + Polynomial.X ^ 8 ∧
        h.eval 1 = 56 ∧ degN = 28) := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, B, hB, w, _, _,
      hser, _, hnatDeg, hc0, hctop, hrev, hsym, ⟨degN, hdegN, heval⟩⟩, _⟩ :=
    poincare_full_nullcone G d red
  rw [hD] at hser hnatDeg hctop hsym hdegN
  rw [hf, pow_one] at heval
  have hpart : ∀ n : ℕ, Module.finrank K (G.internalGrading.part (n : ℤ)) =
      Module.finrank K (G.Hq n) := fun n => by
    have hEq : G.internalGrading.part (n : ℤ) = G.Hq n := by
      ext x; change x ∈ G.cupDegree (n : ℤ) ↔ x ∈ G.Hq n
      rw [AffineGroup.cupDegree, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
    rw [hEq]
  have hc8_0 : ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 8).coeff 0 = 1 :=
    (coeff_one_sub_X_sq_pow_024 8).1
  have hc8_2 : ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 8).coeff 2 = -8 := by
    simpa using (coeff_one_sub_X_sq_pow_024 8).2.1
  have hc8_4 : ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 8).coeff 4 = 28 := by
    have h := (coeff_one_sub_X_sq_pow_024 8).2.2
    norm_num at h
    exact h
  have hdim0 : Module.finrank K (G.Hq 0) = 1 := by
    have h0 := hilb_numPoly_coeff_eq G.internalGrading hser 0
    rw [hc0, show Finset.antidiagonal 0 = {(0, 0)} by decide, Finset.sum_singleton,
      hpart 0, hc8_0, one_mul] at h0
    exact_mod_cast h0.symm
  have hdim_odd : ∀ k : ℕ, Module.finrank K (G.Hq (2 * k + 1)) = 0 := fun k => by
    rw [hodd k, finrank_bot]
  have hodd_num : ∀ k : ℕ, (numPoly w).coeff (2 * k + 1) = 0 := by
    intro k
    have h := hilb_numPoly_coeff_eq G.internalGrading hser (2 * k + 1)
    have hzero : ∑ x ∈ Finset.antidiagonal (2 * k + 1),
        ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 8).coeff x.1 *
          (Module.finrank K (G.internalGrading.part (x.2 : ℤ)) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 % 2 = 1
      · have hx2_eq : x.2 = 2 * (x.2 / 2) + 1 := by omega
        rw [hpart x.2, hx2_eq, hdim_odd (x.2 / 2), Nat.cast_zero, mul_zero]
      · have hx1_odd : x.1 % 2 = 1 := by omega
        rw [coeff_one_sub_X_sq_pow_odd 8 x.1 hx1_odd, zero_mul]
    rw [hzero] at h
    exact_mod_cast h
  have hc2_eq : ((numPoly w).coeff 2 : ℤ) = (Module.finrank K (G.Hq 2) : ℤ) - 8 := by
    have h := hilb_numPoly_coeff_eq G.internalGrading hser 2
    have hanti2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [hanti2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hpart 2, hpart 1, hpart 0,
      hc8_0, hc8_2, hdim0, coeff_one_sub_X_sq_pow_odd 8 1 (by decide), hdim_odd 0] at h
    omega
  have hc4_eq : ((numPoly w).coeff 4 : ℤ) =
      (Module.finrank K (G.Hq 4) : ℤ) - 8 * (Module.finrank K (G.Hq 2) : ℤ) + 28 := by
    have h := hilb_numPoly_coeff_eq G.internalGrading hser 4
    have hanti4 : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
    rw [hanti4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hpart 4, hpart 3, hpart 2, hpart 1, hpart 0,
      hc8_0, hc8_2, hc8_4, hdim0, coeff_one_sub_X_sq_pow_odd 8 1 (by decide),
      coeff_one_sub_X_sq_pow_odd 8 3 (by decide), hdim_odd 0, hdim_odd 1] at h
    omega
  refine ⟨numPoly w, degN, hser, hnatDeg, hrev, hodd_num, hc2_eq, hc4_eq, hdegN, heval, ?_⟩
  intro h21 h168
  have hc2_13 : (numPoly w).coeff 2 = 13 := by omega
  have hc4_28 : (numPoly w).coeff 4 = 28 := by omega
  have hc6_13 : (numPoly w).coeff 6 = 13 := by
    have := hsym 2 (by decide : 2 ≤ 8)
    simpa [hc2_13] using this
  have hnum_eq : numPoly w =
      1 + 13 * Polynomial.X ^ 2 + 28 * Polynomial.X ^ 4 +
      13 * Polynomial.X ^ 6 + Polynomial.X ^ 8 := by
    ext n
    by_cases hle : n ≤ 8
    · interval_cases n
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hc0]; norm_num
      · have h1 := hodd_num 0
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, h1]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hc2_13]; norm_num
      · have h3 := hodd_num 1
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, h3]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hc4_28]; norm_num
      · have h5 := hodd_num 2
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, h5]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hc6_13]; norm_num
      · have h7 := hodd_num 3
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, h7]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_pow, hctop]; norm_num
    · have hgt : (numPoly w).natDegree < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X_pow, ite_eq_right (by omega : n ≠ 0),
        ite_eq_right (by omega : n ≠ 2), ite_eq_right (by omega : n ≠ 4),
        ite_eq_right (by omega : n ≠ 6), ite_eq_right (by omega : n ≠ 8)]
      norm_num
  have hev56 : (numPoly w).eval 1 = 56 := by
    rw [hnum_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
    norm_num
  have hdeg28 : degN = 28 := by omega
  exact ⟨hnum_eq, hev56, hdeg28⟩

/-- Abstract helper: any degree-preserving algebra isomorphism `G₁.H ≃ₐ[K] G₂.H` preserves
the formal Hilbert series `hilbSeries G.internalGrading`. -/
private theorem hilbSeries_eq_of_graded_algEquiv
    {K A₁ A₂ : Type} [Field K] [CharP K 2]
    [CommRing A₁] [Algebra K A₁] [Algebra.FiniteType K A₁]
    [CommRing A₂] [Algebra K A₂] [Algebra.FiniteType K A₂]
    (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    (eH : G₁.H ≃ₐ[K] G₂.H) (heH : ∀ q x, eH x ∈ G₂.Hq q ↔ x ∈ G₁.Hq q) :
    hilbSeries G₁.internalGrading = hilbSeries G₂.internalGrading := by
  apply Formal.ext
  intro q
  rw [hilbSeries_coeff, hilbSeries_coeff]
  congr 1
  let e : G₁.internalGrading.part (q : ℤ) ≃ₗ[K] G₂.internalGrading.part (q : ℤ) :=
    { toFun := fun ⟨x, hx⟩ => ⟨eH x, by
        change eH x ∈ G₂.cupDegree (q : ℤ)
        rw [AffineGroup.cupDegree, ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast, heH]
        change x ∈ G₁.cupDegree (q : ℤ) at hx
        rwa [AffineGroup.cupDegree, ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast] at hx⟩
      invFun := fun ⟨y, hy⟩ => ⟨eH.symm y, by
        change eH.symm y ∈ G₁.cupDegree (q : ℤ)
        rw [AffineGroup.cupDegree, ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast,
          ← heH, eH.apply_symm_apply]
        change y ∈ G₂.cupDegree (q : ℤ) at hy
        rwa [AffineGroup.cupDegree, ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast] at hy⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (eH.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (eH.apply_symm_apply y)
      map_add' := fun _ _ => Subtype.ext (map_add eH _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul eH _ _) }
  exact e.finrank_eq

/-- **Concrete Example 2a — `SL₄` Unconditional Template (`inputs/cohomology.tex` L3207–3212, Category A)**:
Unconditionally proves for `SL₄`: `D = 8, f = 1`, odd cohomology vanishes, the Hilbert numerator
`h ∈ ℕ[X]` over `(1 - t²)⁸` is palindromic of degree 8 with only even powers, satisfies
`h.coeff 2 = dim H² - 8` and `h.coeff 4 = dim H⁴ - 8 dim H² + 28`, and `h(1) = 2 * deg 𝒩_{SL₄}`. -/
theorem poincare_SL4_unconditional (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    let G4 := CharTwo.G2SL4.SL4.group K
    ∃ (h : Polynomial ℕ) (degSL4 : ℕ),
      (1 - seriesT ^ 2) ^ 8 * hilbSeries G4.internalGrading =
        ofPoly (h.map (Nat.castRingHom ℤ)) ∧
      h.natDegree = 8 ∧
      h.reverse = h ∧
      (∀ k, h.coeff (2 * k + 1) = 0) ∧
      ((h.coeff 2 : ℤ) = (Module.finrank K (G4.Hq 2) : ℤ) - 8) ∧
      ((h.coeff 4 : ℤ) = (Module.finrank K (G4.Hq 4) : ℤ) -
        8 * (Module.finrank K (G4.Hq 2) : ℤ) + 28) ∧
      HasConeDegree (coneGradingReg G4) 8 degSL4 ∧
      h.eval 1 = 2 * degSL4 := by
  obtain ⟨h, degSL4, hser, hnatDeg, hrev, hodd, hc2, hc4, hdeg, heval, _⟩ :=
    poincare_even_deg8_abstract (CharTwo.G2SL4.SL4.group K) (CharTwo.G2SL4.SL4.reductive K)
      (CharTwo.G2SL4.SL4.stdData K) (CharTwo.G2SL4.SL4.stdData_invariants K).2.2.1
      (CharTwo.G2SL4.SL4.stdData_invariants K).2.2.2.2 (SL4_even_and_low_degree_decomp K).1
  exact ⟨h, degSL4, hser, hnatDeg, hrev, hodd, hc2, hc4, hdeg, heval⟩

/-- **Concrete Example 2b — `SL₄` Explicit Numerator (`inputs/cohomology.tex` L3207, L3211, Category B)**:
Given the two low-degree Weyl dimensions `dim H²(SL₄) = 21` (`15 + 6`) and
`dim H⁴(SL₄) = 168` (`84 + 64 + 20`), proves `h_𝒩 = 1 + 13 X² + 28 X⁴ + 13 X⁶ + X⁸`,
`h_𝒩(1) = 56`, and `deg 𝒩_{SL₄} = 28`. -/
theorem poincare_SL4_explicit (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (h2 : Module.finrank K ((CharTwo.G2SL4.SL4.group K).Hq 2) = 21)
    (h4 : Module.finrank K ((CharTwo.G2SL4.SL4.group K).Hq 4) = 168) :
    let G4 := CharTwo.G2SL4.SL4.group K
    let hSL4 : Polynomial ℕ :=
      1 + 13 * Polynomial.X ^ 2 + 28 * Polynomial.X ^ 4 + 13 * Polynomial.X ^ 6 + Polynomial.X ^ 8
    (1 - seriesT ^ 2) ^ 8 * hilbSeries G4.internalGrading =
      ofPoly (hSL4.map (Nat.castRingHom ℤ)) ∧
    hSL4.eval 1 = 56 ∧
    HasConeDegree (coneGradingReg G4) 8 28 := by
  obtain ⟨h, degSL4, hser, _, _, _, _, _, hdeg, _, hspec⟩ :=
    poincare_even_deg8_abstract (CharTwo.G2SL4.SL4.group K) (CharTwo.G2SL4.SL4.reductive K)
      (CharTwo.G2SL4.SL4.stdData K) (CharTwo.G2SL4.SL4.stdData_invariants K).2.2.1
      (CharTwo.G2SL4.SL4.stdData_invariants K).2.2.2.2 (SL4_even_and_low_degree_decomp K).1
  obtain ⟨hnum, hev, hdeg28⟩ := hspec h2 h4
  subst hnum; subst hdeg28
  exact ⟨hser, hev, hdeg⟩

/-- **Concrete Example 2c — Concrete Restricted Lie Algebra `g₂` (`g2RLie K`, Category A)**:
Without ANY `LieIsoPsl4` hypothesis, proves that the concrete 14-dimensional restricted Lie algebra
`g₂` (`CharTwo.G2SL4.g2RLie K`, `g2D K`) has identical degree-`q` cohomology dimensions to `SL₄`
for every `q : ℕ`, vanishing odd cohomology, and field degree `Degree.degree (sqMapG2 K) = 4`
(versus `2` for `SL₄`). -/
theorem poincare_g2RLie_concrete (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    (∀ q : ℕ, Module.finrank K ((CharTwo.G2SL4.g2D K).piece (homogeneousSubmodule (Fin 14) K q)) =
      Module.finrank K ((CharTwo.G2SL4.SL4.group K).Hq q)) ∧
    (∀ a : ℕ, (CharTwo.G2SL4.g2D K).piece (homogeneousSubmodule (Fin 14) K (2 * a + 1)) = ⊥) ∧
    (letI : IsDomain (CharTwo.G2SL4.g2Cone K) := CharTwo.G2SL4.g2Cone_isDomain K
     letI : IsDomain (CharTwo.G2SL4.g2D K).H := CharTwo.G2SL4.g2H_isDomain K
     CharTwo.Degree.degree (R := CharTwo.G2SL4.g2Cone K) (S := (CharTwo.G2SL4.g2D K).H)
       (CharTwo.G2SL4.sqMapDiff (CharTwo.G2SL4.g2D K) (CharTwo.G2SL4.eval_g2D_injective K))
       (CharTwo.G2SL4.sqMapDiff_injective (CharTwo.G2SL4.g2D K) (CharTwo.G2SL4.eval_g2D_injective K)) = 4) := by
  have hdim : ∀ q : ℕ,
      Module.finrank K ((CharTwo.G2SL4.g2D K).piece (homogeneousSubmodule (Fin 14) K q)) =
        Module.finrank K ((CharTwo.G2SL4.SL4.group K).Hq q) := fun q => by
    let eH := CharTwo.G2SL4.cohomG2ToSl4 K
    let heH := CharTwo.G2SL4.cohomG2ToSl4_degree K q
    let e : (CharTwo.G2SL4.g2D K).piece (homogeneousSubmodule (Fin 14) K q) ≃ₗ[K]
        (CharTwo.G2SL4.SL4.group K).Hq q :=
      { toFun := fun ⟨x, hx⟩ => ⟨eH x, (heH x).mpr hx⟩
        invFun := fun ⟨y, hy⟩ => ⟨eH.symm y, (heH (eH.symm y)).mp (by rwa [eH.apply_symm_apply])⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (eH.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (eH.apply_symm_apply y)
        map_add' := fun _ _ => Subtype.ext (map_add eH _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul eH _ _) }
    exact e.finrank_eq
  have hodd : ∀ a : ℕ,
      (CharTwo.G2SL4.g2D K).piece (homogeneousSubmodule (Fin 14) K (2 * a + 1)) = ⊥ := fun a => by
    rw [Submodule.eq_bot_iff]; intro x hx
    have h1 : CharTwo.G2SL4.cohomG2ToSl4 K x ∈ (CharTwo.G2SL4.SL4.group K).Hq (2 * a + 1) :=
      (CharTwo.G2SL4.cohomG2ToSl4_degree K (2 * a + 1) x).mpr hx
    rw [(SL4_even_and_low_degree_decomp K).1 a, Submodule.mem_bot] at h1
    exact (CharTwo.G2SL4.cohomG2ToSl4 K).injective (h1.trans (map_zero _).symm)
  exact ⟨hdim, hodd, CharTwo.G2SL4.g2_sqMap_field_degree K⟩

/-- **Concrete Example 2d — Abstract Reductive `G` of Type `G₂` vs `SL₄` (`inputs/cohomology.tex` L3207–3212, Category B)**:
Every connected reductive group `G` of type `G₂` (`D = 8, f = 2`, conditioned on `L : LieIsoPsl4 G`)
has identical Hilbert series and identical palindromic degree-8 Hilbert numerator as `SL₄`,
satisfying `deg 𝒩_{SL₄} = 2 * deg 𝒩_G`, and under `dim H²(SL₄) = 21, dim H⁴(SL₄) = 168`:
`h_𝒩 = 1 + 13 X² + 28 X⁴ + 13 X⁶ + X⁸`, `h_𝒩(1) = 56`, `deg 𝒩_{SL₄} = 28`, `deg 𝒩_{G₂} = 14`. -/
theorem poincare_SL4_and_G2 (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (redG : G.Reductive) {F : G.Flag} {dG : F.Data}
    (htG : CharTwo.DegreeTable.HasType dG CharTwo.DegreeTable.typeG2)
    (scG : CharTwo.DegreeTable.SimplyConnected htG)
    (L : CharTwo.G2SL4.LieIsoPsl4 G) :
    let G4 := CharTwo.G2SL4.SL4.group K
    hilbSeries G.internalGrading = hilbSeries G4.internalGrading ∧
    ∃ (h : Polynomial ℕ) (degSL4 degG2 : ℕ),
      (1 - seriesT ^ 2) ^ 8 * hilbSeries G4.internalGrading =
        ofPoly (h.map (Nat.castRingHom ℤ)) ∧
      (1 - seriesT ^ 2) ^ 8 * hilbSeries G.internalGrading =
        ofPoly (h.map (Nat.castRingHom ℤ)) ∧
      h.natDegree = 8 ∧
      h.reverse = h ∧
      (∀ k, h.coeff (2 * k + 1) = 0) ∧
      ((h.coeff 2 : ℤ) = (Module.finrank K (G4.Hq 2) : ℤ) - 8) ∧
      ((h.coeff 4 : ℤ) = (Module.finrank K (G4.Hq 4) : ℤ) -
        8 * (Module.finrank K (G4.Hq 2) : ℤ) + 28) ∧
      HasConeDegree (coneGradingReg G4) 8 degSL4 ∧
      HasConeDegree (coneGradingReg G) 8 degG2 ∧
      h.eval 1 = 2 * degSL4 ∧
      h.eval 1 = 4 * degG2 ∧
      degSL4 = 2 * degG2 ∧
      (Module.finrank K (G4.Hq 2) = 21 → Module.finrank K (G4.Hq 4) = 168 →
        h = 1 + 13 * Polynomial.X ^ 2 + 28 * Polynomial.X ^ 4 +
            13 * Polynomial.X ^ 6 + Polynomial.X ^ 8 ∧
        h.eval 1 = 56 ∧ degSL4 = 28 ∧ degG2 = 14) := by
  have hinvG := CharTwo.G2SL4.typeG2_invariants redG htG scG
  have hDG : dG.D = 8 := hinvG.2.2.1
  have hfG : dG.f = 2 := hinvG.2.2.2.2
  have hhilb_eq : hilbSeries G.internalGrading =
      hilbSeries (CharTwo.G2SL4.SL4.group K).internalGrading :=
    hilbSeries_eq_of_graded_algEquiv G (CharTwo.G2SL4.SL4.group K) L.cohomH L.cohomH_degree
  obtain ⟨h, degSL4, hser4, hnatDeg4, hrev4, hodd4, hc2_4, hc4_4, hdegSL4, heval4, hspec4⟩ :=
    poincare_even_deg8_abstract (CharTwo.G2SL4.SL4.group K) (CharTwo.G2SL4.SL4.reductive K)
      (CharTwo.G2SL4.SL4.stdData K) (CharTwo.G2SL4.SL4.stdData_invariants K).2.2.1
      (CharTwo.G2SL4.SL4.stdData_invariants K).2.2.2.2 (SL4_even_and_low_degree_decomp K).1
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, BG, hBG, wG, _, _,
      hserG, _, _, _, _, _, _, ⟨degG2, hdegG2, hevalG⟩⟩, _⟩ :=
    poincare_full_nullcone G dG redG
  rw [hDG] at hserG hdegG2
  rw [hfG] at hevalG
  have hwG_eq : numPoly wG = h := by
    have hZ : numPolyZ wG = h.map (Nat.castRingHom ℤ) :=
      ofPoly_injective (by rw [← hserG, hhilb_eq, hser4])
    ext n
    have := congrArg (fun p : Polynomial ℤ => p.coeff n) hZ
    rw [numPolyZ_coeff, Polynomial.coeff_map] at this
    exact Int.ofNat.inj (by simpa using this)
  rw [hwG_eq] at hevalG
  have hevalG' : h.eval 1 = 4 * degG2 := by simpa using hevalG
  have hrel : degSL4 = 2 * degG2 := by omega
  refine ⟨hhilb_eq, h, degSL4, degG2, hser4, hhilb_eq.symm ▸ hser4,
    hnatDeg4, hrev4, hodd4, hc2_4, hc4_4, hdegSL4, hdegG2, heval4, hevalG', hrel, ?_⟩
  intro h21 h168
  obtain ⟨hnum, hev56, hdeg28⟩ := hspec4 h21 h168
  exact ⟨hnum, hev56, hdeg28, by omega⟩

end ConcreteExamples

end CharTwo.Extension2C.PoincareOrbits
