import Extension.FaceData
import Extension.FaceCartan
import Extension.WeylInvolutions
import Extension.RootWeights
import Extension.Rigidity
import CharTwo.VertexOrbitOpenConclusion
import CharTwo.DegreeTheorem
import CharTwo.VertexOrbit
import CharTwo.VertexOrbitInvariantRing
import CharTwo.HeightFiltration
import CharTwo.VertexGoodFiltration
import CharTwo.LocalJetAdjoint
import CharTwo.VertexOrbitRankDifferential
import CharTwo.SymbolSL
import CharTwo.SymbolPGL
import CharTwo.ExamplePGL2Cotner
import CharTwo.CentralTorus

/-!
# Orbit Geometry for Theorem C (`cohomology.tex`, Sections `sec:orbits` and `sec:matching`)

This module formalizes the core orbit-geometry results of Sections `sec:orbits` and `sec:matching`
(`baseline/cohomology.tex`, lines 1796–2441):

1. **Restriction to closed invariant subvarieties (`prop:restriction`)**:
   surviving weight set `Λ(Z)`, prime-face characterization `Λ(Z) = face d J` for domains,
   multiplicity-one highest vectors and strictness of `M_V → M_Z` for the height filtration `W`
   under the explicit Haboush geometric-reductivity power-lifting hypothesis, associated-graded
   projection onto `Λ(Z)`, good filtration on `ker (M_V → M_Z)` with complementary costandard
   factors, and via `FaceCartan.filtered_face_*`: normality, Gorensteinness, strong `F`-regularity,
   and `dim Z = dim A_Z = D_J`.
2. **Faces, intersections, and boundary codimension (`cor:faces`)**:
   inclusion of closed invariant subsets ↔ inclusion of surviving weight sets,
   `gr_W(I₁ ∩ I₂) = gr_W I₁ ∩ gr_W I₂`, `gr_W(I₁ + I₂) = gr_W I₁ + gr_W I₂`, primality and
   face-Cartan transfer for `I₁ + I₂`, finiteness of faces, and boundary codimension `≥ 2`.
3. **Open representatives & orbit saturation (`prop:representatives`, `eq:orbit`)**
4. **Orbit cover, degrees, and squares (`prop:degrees`, `cor:squares`)**
5. **Central translations (`cor:translations`)**
6. **Second-order jet obstruction & orbit dimensions (`prop:pairs`)**
7. **Face occurrence criterion & `A₂` commutator (`cor:pairs`)**
8. **When are all invariants squares? (`cor:square-index`)**
9. **Smooth loci (`cor:smooth`)**
-/

namespace CharTwo.Extension.OrbitGeometry
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.RootWeights
open CharTwo.Extension.Rigidity
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.Vertex.Positive
open CharTwo.Local.Jet CharTwo.Symbol
open MvPolynomial AddMonoidAlgebra
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

/-! ## Section 1: `prop:restriction` — Surviving Weights, Height Strictness, Good Filtration & Transfer -/

section Restriction

variable {K A B_V B_Z : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B_V] [Algebra K B_V] [CommRing B_Z] [Algebra K B_Z]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Helper: positive natural multiples detect membership in `d.Λ`. -/
theorem mem_Λ_of_nsmul_mem {n : ℕ} (hn : 0 < n) {a : F.P} (ha : n • a ∈ d.Λ) : a ∈ d.Λ := by
  rw [d.mem_Λ] at ha ⊢
  refine ⟨?_, fun b hb => ?_⟩
  · have h1 : (n : ℤ) • a = (n : ℤ) • (-d.w₀ a) := by
      rw [natCast_zsmul, ha.1, smul_neg, ← map_zsmul, natCast_zsmul]
    exact smul_right_injective F.P (by positivity : (n : ℤ) ≠ 0) h1
  · have h2 := ha.2 b hb
    rw [← natCast_zsmul, smul_pair] at h2
    exact nonneg_of_mul_nonneg_right h2 (by positivity : (0 : ℤ) < n)

/-- Helper: dominance on `simpleRoots d.roots` implies dominance on all `d.roots`. -/
theorem dominant_of_simple_nonneg [Infinite K] (h : d.RootSupport) {x : F.P}
    (hx : ∀ α ∈ simpleRoots d.roots, 0 ≤ Lattice.pair x (d.coroot α)) : d.Dominant x := by
  intro b hb
  have hcl : b ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
    rw [← h.positive.simple_closure (Finset.Subset.refl _)]
    exact AddSubmonoid.subset_closure hb
  obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_closure hcl
  have hmb : 0 < d.metric b b := d.metric_pos ((d.positive b).mp hb).1
  have hmet : 2 * d.metric x b = Lattice.pair x (d.coroot b) * d.metric b b :=
    (d.metric_pair hb x).symm
  have hsum : 0 ≤ 2 * d.metric x b := by
    rw [← hc, metric_sum_right, Finset.mul_sum]
    refine Finset.sum_nonneg fun α hα => ?_
    have hαr : α ∈ d.roots := (mem_simpleRoots.mp hα).1
    rw [← natCast_zsmul, metric_smul_right]
    have h1 : 2 * ((c α : ℤ) * d.metric x α) = (c α : ℤ) * (2 * d.metric x α) := by ring
    rw [h1, ← d.metric_pair hαr x]
    have hmα : 0 < d.metric α α := d.metric_pos ((d.positive α).mp hαr).1
    have hpair := hx α hα
    positivity
  rw [hmet] at hsum
  exact nonneg_of_mul_nonneg_left hsum hmb

/-- Uniqueness of the opposition-stable subset `J` cutting out a face `face d J`. -/
theorem face_unique_of_opp [Infinite K] (h : d.RootSupport) (hd : d.NoDouble) (o : d.Opposes)
    {J₁ J₂ : Finset F.P} (h₁ : OppositionStable d J₁) (h₂ : OppositionStable d J₂)
    (heq : ∀ lam : d.Λ, lam.val ∈ face d J₁ ↔ lam.val ∈ face d J₂) : J₁ = J₂ := by
  have hsub : ∀ {S₁ S₂ : Finset F.P}, OppositionStable d S₁ → OppositionStable d S₂ →
      (∀ lam : d.Λ, lam.val ∈ face d S₁ → lam.val ∈ face d S₂) → S₂ ⊆ S₁ := by
    intro S₁ S₂ hS₁ hS₂ himp α hα₂
    by_contra hα₁
    have hδ := deltaFace_mem_face h hd o hS₁
    have hδ₂ : deltaFace d S₁ ∈ face d S₂ :=
      himp ⟨deltaFace d S₁, face_le_Λ d S₁ hδ.1⟩ hδ.1
    have hzero : Lattice.pair (deltaFace d S₁) (d.coroot α) = 0 :=
      (mem_face.mp hδ₂).2 α hα₂
    have hge2 := hδ.2 α (Finset.mem_sdiff.mpr ⟨hS₂.1 hα₂, hα₁⟩)
    omega
  exact Finset.Subset.antisymm (hsub h₂ h₁ fun lam hlam => (heq lam).mpr hlam)
    (hsub h₁ h₂ fun lam hlam => (heq lam).mp hlam)

/-- **Prime-face theorem (`prop:restriction`, L1846–1850)**:
any subset `S ⊆ d.Λ` containing `0` and satisfying `lam + μ ∈ S ↔ lam ∈ S ∧ μ ∈ S`
is equal to `face d J` for a unique opposition-stable `J ⊆ simpleRoots d.roots`. -/
theorem prime_subset_eq_face [Infinite K] (h : d.RootSupport) (hd : d.NoDouble) (o : d.Opposes)
    (w : d.Representative) {S : Set d.Λ}
    (h0 : (0 : d.Λ) ∈ S)
    (hadd : ∀ x y : d.Λ, x + y ∈ S ↔ x ∈ S ∧ y ∈ S) :
    ∃! J : Finset F.P, OppositionStable d J ∧ ∀ lam : d.Λ, lam ∈ S ↔ lam.val ∈ face d J := by
  classical
  let J : Finset F.P :=
    (simpleRoots d.roots).filter (fun α => ∀ lam : d.Λ, lam ∈ S → Lattice.pair lam.val (d.coroot α) = 0)
  have hJsub : J ⊆ simpleRoots d.roots := Finset.filter_subset _ _
  have hJopp : OppositionStable d J := by
    refine ⟨hJsub, fun α hα => ?_⟩
    obtain ⟨hαs, hαpair⟩ := Finset.mem_filter.mp hα
    refine Finset.mem_filter.mpr ⟨(simpleRoots_opp_stable o w.involutive).2 α hαs, fun lam hlam => ?_⟩
    have hαr : α ∈ d.roots := (mem_simpleRoots.mp hαs).1
    have hlamΓ : -d.w₀ lam.val = lam.val := ((d.mem_Γ lam.val).mp lam.property.1).symm
    have hp := o.pair w lam.val α hαr
    rw [hlamΓ] at hp
    rw [hp, hαpair lam hlam]
  have hS_nsmul : ∀ (n : ℕ) (x : d.Λ), x ∈ S → n • x ∈ S := by
    intro n x hx
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [succ_nsmul]; exact (hadd _ _).mpr ⟨ih, hx⟩
  have hS_sum : ∀ {ι : Type} (T : Finset ι) (f : ι → d.Λ),
      (∀ i ∈ T, f i ∈ S) → ∑ i ∈ T, f i ∈ S := by
    intro ι T f hf
    induction T using Finset.induction_on with
    | empty => simpa using h0
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi]
      exact (hadd _ _).mpr ⟨hf i (Finset.mem_insert_self i T),
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)⟩
  have hiff : ∀ lam : d.Λ, lam ∈ S ↔ lam.val ∈ face d J := by
    intro lam
    constructor
    · intro hlam
      exact mem_face.mpr ⟨lam.property, fun α hα => (Finset.mem_filter.mp hα).2 lam hlam⟩
    · intro hlam
      have hwit : ∀ α : ↥(simpleRoots d.roots \ J),
          ∃ x : d.Λ, x ∈ S ∧ 0 < Lattice.pair x.val (d.coroot α.val) := by
        rintro ⟨α, hα⟩
        obtain ⟨hαs, hαnJ⟩ := Finset.mem_sdiff.mp hα
        have hnot : ¬ ∀ x : d.Λ, x ∈ S → Lattice.pair x.val (d.coroot α) = 0 := fun hall =>
          hαnJ (Finset.mem_filter.mpr ⟨hαs, hall⟩)
        push Not at hnot
        obtain ⟨x, hxS, hxne⟩ := hnot
        have hxge : 0 ≤ Lattice.pair x.val (d.coroot α) := x.property.2 α (mem_simpleRoots.mp hαs).1
        exact ⟨x, hxS, lt_of_le_of_ne hxge (Ne.symm hxne)⟩
      choose wit hwitS hwitPos using hwit
      let μ : d.Λ := ∑ α : ↥(simpleRoots d.roots \ J), wit α
      have hμS : μ ∈ S := hS_sum Finset.univ wit fun α _ => hwitS α
      have hμ_val : μ.val = ∑ α : ↥(simpleRoots d.roots \ J), (wit α).val := by
        change (AddSubmonoid.subtype d.Λ) μ = _
        rw [map_sum]
        rfl
      have hμ_pos : ∀ α ∈ simpleRoots d.roots \ J, 0 < Lattice.pair μ.val (d.coroot α) := by
        intro α hα
        rw [hμ_val, sum_pair]
        have hnonneg : ∀ β ∈ (Finset.univ : Finset ↥(simpleRoots d.roots \ J)),
            0 ≤ Lattice.pair (wit β).val (d.coroot α) := fun β _ =>
          (wit β).property.2 α (mem_simpleRoots.mp (Finset.mem_sdiff.mp hα).1).1
        exact lt_of_lt_of_le (hwitPos ⟨α, hα⟩)
          (Finset.single_le_sum hnonneg (Finset.mem_univ (⟨α, hα⟩ : ↥(simpleRoots d.roots \ J))))
      let M : ℕ := (simpleRoots d.roots).sup (fun α => (Lattice.pair lam.val (d.coroot α)).toNat) + 1
      let κval : F.P := (M : ℤ) • μ.val - lam.val
      have hκΓ : κval ∈ d.Γ :=
        d.Γ.sub_mem (d.Γ.smul_mem (M : ℤ) μ.property.1) lam.property.1
      have hκdom : d.Dominant κval := by
        apply dominant_of_simple_nonneg h
        intro α hαs
        rw [show κval = (M : ℤ) • μ.val - lam.val from rfl, sub_pair, smul_pair]
        by_cases hαJ : α ∈ J
        · have h1 : Lattice.pair lam.val (d.coroot α) = 0 := (mem_face.mp hlam).2 α hαJ
          have h2 : Lattice.pair μ.val (d.coroot α) = 0 := (Finset.mem_filter.mp hαJ).2 μ hμS
          rw [h1, h2]; simp
        · have hpos := hμ_pos α (Finset.mem_sdiff.mpr ⟨hαs, hαJ⟩)
          have hle : (Lattice.pair lam.val (d.coroot α)).toNat < M :=
            Nat.lt_succ_of_le (Finset.le_sup (f := fun β => (Lattice.pair lam.val (d.coroot β)).toNat) hαs)
          have hnonneg : 0 ≤ Lattice.pair lam.val (d.coroot α) :=
            lam.property.2 α (mem_simpleRoots.mp hαs).1
          have hcast : ((Lattice.pair lam.val (d.coroot α)).toNat : ℤ) = Lattice.pair lam.val (d.coroot α) :=
            Int.toNat_of_nonneg hnonneg
          nlinarith
      let κ : d.Λ := ⟨κval, hκΓ, hκdom⟩
      have hsum_eq : lam + κ = M • μ := by
        apply Subtype.ext
        change lam.val + ((M : ℤ) • μ.val - lam.val) = (M : ℕ) • μ.val
        rw [natCast_zsmul]; abel
      have hMμS : M • μ ∈ S := hS_nsmul M μ hμS
      rw [← hsum_eq] at hMμS
      exact ((hadd lam κ).mp hMμS).1
  refine ⟨J, ⟨hJopp, hiff⟩, fun J' ⟨hJ'opp, hJ'iff⟩ => ?_⟩
  exact (face_unique_of_opp h hd o hJopp hJ'opp fun lam => (hiff lam).symm.trans (hJ'iff lam)).symm

section HighestAndRestriction

variable {X_V : G.AlgebraAction B_V} {X_Z : G.AlgebraAction B_Z}

/-- Pointwise `G`-equivariance of an algebra homomorphism `res : B_V →ₐ[K] B_Z`. -/
def PointEquivariant (X_V : G.AlgebraAction B_V) (X_Z : G.AlgebraAction B_Z)
    (res : B_V →ₐ[K] B_Z) : Prop :=
  ∀ (g : G.Point K) (x : B_V), res (X_V.act g x) = X_Z.act g (res x)

theorem PointEquivariant.of_equivariant {res : B_V →ₐ[K] B_Z} (heq : X_V.Equivariant X_Z res) :
    PointEquivariant X_V X_Z res := by
  intro g x
  have h1 := (AlgebraAction.equivariant_iff.mp heq) x
  have h2 := congrArg (Bar.FiniteGroup.slice g.eval.toLinearMap) h1
  change X_Z.rep.onPoints g (res x) = _ at h2
  rw [X_Z.act_rep] at h2
  rw [← X_V.act_rep]
  change res (Bar.FiniteGroup.slice g.eval.toLinearMap (X_V.ρ x)) = X_Z.act g (res x)
  rw [h2]
  generalize X_V.ρ x = t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul b a =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bar.FiniteGroup.slice_simple,
      Bar.FiniteGroup.slice_simple, map_smul]

theorem PointEquivariant.map_upperFixed {res : B_V →ₐ[K] B_Z}
    (heq : PointEquivariant X_V X_Z res) {x : B_V} (hx : x ∈ X_V.upperFixed F) :
    res x ∈ X_Z.upperFixed F := fun u hu => by
  rw [← heq u x, hx u hu]

/-- Helper: every element of an algebraically closed field of char 2 has a `2^e`-th root. -/
theorem exists_pow_two_pow_eq [CharP K 2] [IsAlgClosed K] (e : ℕ) (c : K) :
    ∃ r : K, r ^ (2 ^ e) = c :=
  IsAlgClosed.exists_pow_nat_eq c (Nat.two_pow_pos e)

/-- Helper: Frobenius sub-pow in char 2 commutative ring: `(x - y)^(2^e) = x^(2^e) - y^(2^e)`. -/
theorem sub_pow_two_pow {R : Type} [CommRing R] [CharP R 2] (e : ℕ) (x y : R) :
    (x - y) ^ (2 ^ e) = x ^ (2 ^ e) - y ^ (2 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq]

/-- Dimension equality `dim Z = dim A_Z = D_J` (`prop:restriction`, L1851–1852):
if `A_Z → k[Z]` is injective and every square of `k[Z]` lies in the image of `A_Z`, then
`ringKrullDim k[Z] = ringKrullDim A_Z`. -/
theorem dim_eq_of_squares_inclusion {A_Z R_Z : Type} [CommRing A_Z] [Algebra K A_Z]
    [CommRing R_Z] [Algebra K R_Z] (ι : A_Z →ₐ[K] R_Z) (hinj : Function.Injective ι)
    (hsq : ∀ b : R_Z, ∃ a : A_Z, ι a = b ^ 2) :
    ringKrullDim R_Z = ringKrullDim A_Z := by
  have hker : RingHom.ker ι.toRingHom ≤ nilradical A_Z := by
    rw [(RingHom.injective_iff_ker_eq_bot ι.toRingHom).mp hinj]
    exact bot_le
  exact (Local.Squares.dim (f := ι.toRingHom) hsq hker).symm

/-- Transfer of normality, Gorensteinness, and Krull dimension from `Untwist K A_Z` back to
`A_Z` itself (`prop:restriction`, L1815–1817). -/
theorem prop_restriction_untwist_descent [CharP K 2] {A_Z : Type} [CommRing A_Z] [Algebra K A_Z]
    [IsDomain (Untwist K A_Z)] {J : Finset F.P}
    (hnorm : IsIntegrallyClosed (Untwist K A_Z))
    (hgor : Gorenstein (Untwist K A_Z))
    (hdim : ringKrullDim (Untwist K A_Z) = ↑(D_J d J)) :
    IsDomain A_Z ∧ IsIntegrallyClosed A_Z ∧ Gorenstein A_Z ∧ ringKrullDim A_Z = ↑(D_J d J) := by
  let e : Untwist K A_Z ≃+* A_Z := (Untwist.of K A_Z).symm
  have : IsDomain A_Z := e.symm.toMulEquiv.isDomain (Untwist K A_Z)
  exact ⟨this, IsIntegrallyClosed.of_equiv e, gorenstein_equiv e hgor,
    (ringKrullDim_eq_of_ringEquiv e.symm).trans hdim⟩

variable [Infinite K]

theorem PointEquivariant.map_weight {res : B_V →ₐ[K] B_Z}
    (heq : PointEquivariant X_V X_Z res) {a : F.P} {x : B_V} (hx : x ∈ d.weight X_V.rep a) :
    res x ∈ d.weight X_Z.rep a := by
  rw [d.eig_iff X_Z.rep]
  intro t
  rw [X_Z.act_rep, ← heq, ← X_V.act_rep, (d.eig_iff X_V.rep).mp hx t, map_smul]

theorem PointEquivariant.map_proj {res : B_V →ₐ[K] B_Z}
    (heq : PointEquivariant X_V X_Z res) (i : F.P) (x : B_V) :
    res ((d.split X_V.rep).proj i x) = (d.split X_Z.rep).proj i (res x) :=
  (d.split X_V.rep).natural (d.split X_Z.rep) res.toLinearMap
    (fun t _ y => by rw [X_V.act_rep, X_Z.act_rep]; exact heq t y) i x

theorem PointEquivariant.map_W {res : B_V →ₐ[K] B_Z}
    (heq : PointEquivariant X_V X_Z res) {m : ℤ} {x : B_V} (hx : x ∈ d.W X_V.rep m) :
    res x ∈ d.W X_Z.rep m :=
  (d.split X_V.rep).level_map (d.split X_Z.rep) res.toLinearMap
    (fun g y => by rw [X_V.act_rep, X_Z.act_rep]; exact heq g y) hx

/-- Canonical nonzero highest-weight vector of weight `lam ∈ d.Λ` from `uV : d.UpperIso X_V`. -/
def highestVec (uV : d.UpperIso X_V) (lam : d.Λ) : X_V.upperFixed F :=
  uV.equiv.symm (AddMonoidAlgebra.single lam 1)

theorem highestVec_weight (uV : d.UpperIso X_V) (lam : d.Λ) :
    (highestVec uV lam).val ∈ d.weight X_V.rep lam.val := by
  rw [uV.weight]
  intro i hi
  rw [highestVec, AlgEquiv.apply_symm_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne (fun he => hi (congrArg Subtype.val he))]

theorem highestVec_ne_zero [Nontrivial B_V] (uV : d.UpperIso X_V) (lam : d.Λ) :
    (highestVec uV lam).val ≠ 0 := by
  intro hz
  have h1 : highestVec uV lam = 0 := Subtype.ext hz
  have h2 := congrArg uV.equiv h1
  rw [highestVec, AlgEquiv.apply_symm_apply, map_zero] at h2
  have h3 := congrArg (fun f : AddMonoidAlgebra K d.Λ => f.coeff lam) h2
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at h3
  exact one_ne_zero h3

theorem highestVec_zero (uV : d.UpperIso X_V) : highestVec uV 0 = 1 := by
  apply uV.equiv.injective
  rw [highestVec, AlgEquiv.apply_symm_apply, map_one, AddMonoidAlgebra.one_def]

theorem highestVec_add (uV : d.UpperIso X_V) (lam μ : d.Λ) :
    highestVec uV (lam + μ) = highestVec uV lam * highestVec uV μ := by
  apply uV.equiv.injective
  rw [map_mul, highestVec, highestVec, highestVec, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AddMonoidAlgebra.single_mul_single, one_mul]

theorem highestVec_nsmul (uV : d.UpperIso X_V) (n : ℕ) (lam : d.Λ) :
    highestVec uV (n • lam) = highestVec uV lam ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero, highestVec_zero]
  | succ n ih => rw [succ_nsmul, pow_succ, highestVec_add, ih]

theorem upperFixed_weight_mem_Λ (uV : d.UpperIso X_V) {a : F.P} {x : X_V.upperFixed F}
    (hx : x.val ∈ d.weight X_V.rep a) (hne : x.val ≠ 0) : a ∈ d.Λ := by
  by_contra hna
  have hz : uV.equiv x = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    exact (uV.weight a x).mp hx i (fun he => hna (he ▸ i.property))
  have hx0 : x = 0 := uV.equiv.injective (hz.trans (map_zero _).symm)
  exact hne (congrArg Subtype.val hx0)

theorem upperFixed_eq_smul_highestVec (uV : d.UpperIso X_V) {lam : d.Λ} {x : X_V.upperFixed F}
    (hx : x.val ∈ d.weight X_V.rep lam.val) :
    x = (uV.equiv x).coeff lam • highestVec uV lam := by
  apply uV.equiv.injective
  rw [map_smul, highestVec, AlgEquiv.apply_symm_apply]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_apply]
  by_cases hi : i = lam
  · subst hi; rw [Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [Finsupp.single_eq_of_ne hi, smul_zero,
      (uV.weight lam.val x).mp hx i (fun he => hi (Subtype.ext he))]

/-- The surviving weight set `Λ(Z) ⊆ d.Λ` of an equivariant restriction `res : B_V →ₐ[K] B_Z`:
weights `lam ∈ d.Λ` whose highest line restricts nontrivially (`cohomology.tex`, L1806–1808). -/
def survivingWeights (uV : d.UpperIso X_V) (res : B_V →ₐ[K] B_Z) : Set d.Λ :=
  {lam | res (highestVec uV lam).val ≠ 0}

theorem zero_mem_survivingWeights [Nontrivial B_Z] (uV : d.UpperIso X_V) (res : B_V →ₐ[K] B_Z) :
    (0 : d.Λ) ∈ survivingWeights uV res := by
  change res (highestVec uV 0).val ≠ 0
  rw [highestVec_zero, Subalgebra.coe_one, map_one]
  exact one_ne_zero

theorem survivingWeights_add_iff [IsDomain B_Z] (uV : d.UpperIso X_V) (res : B_V →ₐ[K] B_Z)
    (lam μ : d.Λ) :
    lam + μ ∈ survivingWeights uV res ↔
      lam ∈ survivingWeights uV res ∧ μ ∈ survivingWeights uV res := by
  change res (highestVec uV (lam + μ)).val ≠ 0 ↔ _
  rw [highestVec_add, Subalgebra.coe_mul, map_mul, mul_ne_zero_iff]
  rfl

/-- For any domain quotient `B_Z`, `survivingWeights uV res` is a unique face `face d J`
with `OppositionStable d J` (`prop:restriction`, L1846–1850). -/
theorem survivingWeights_eq_face_of_domain [IsDomain B_Z]
    (h : d.RootSupport) (hd : d.NoDouble) (o : d.Opposes) (w : d.Representative)
    (uV : d.UpperIso X_V) (res : B_V →ₐ[K] B_Z) :
    ∃! J : Finset F.P, OppositionStable d J ∧
      ∀ lam : d.Λ, lam ∈ survivingWeights uV res ↔ lam.val ∈ face d J :=
  prime_subset_eq_face h hd o w (zero_mem_survivingWeights uV res)
    (survivingWeights_add_iff uV res)

/-- **Explicit Haboush geometric-reductivity power-lifting hypothesis** (`prop:restriction`,
L1820–1831): every highest vector `v ∈ (M_Z)^U_a` has a `2^e`-th power lifting to a highest
vector of weight `2^e • a` in `M_V`. -/
def HaboushPowerLift (d : F.Data) (X_V : G.AlgebraAction B_V) (X_Z : G.AlgebraAction B_Z)
    (res : B_V →ₐ[K] B_Z) : Prop :=
  ∀ (a : F.P) (v : X_Z.upperFixed F), v.val ∈ d.weight X_Z.rep a →
    ∃ (e : ℕ) (u : X_V.upperFixed F),
      u.val ∈ d.weight X_V.rep ((2 ^ e : ℕ) • a) ∧ res u.val = v.val ^ (2 ^ e)

/-- **Highest-vector multiplicity-one and surjectivity** (`prop:restriction`, L1833–1838):
from `HaboushPowerLift` and `IsReduced B_Z`, every nonzero `v ∈ (M_Z)^U_a` has `a ∈ Λ(Z)`
and is a scalar multiple of `res (highestVec uV a)`. -/
theorem restriction_highest_mult_one [CharP K 2] [IsAlgClosed K] [IsReduced B_Z]
    (uV : d.UpperIso X_V) {res : B_V →ₐ[K] B_Z}
    (hhab : HaboushPowerLift d X_V X_Z res)
    {a : F.P} (v : X_Z.upperFixed F) (hv : v.val ∈ d.weight X_Z.rep a) (hne : v.val ≠ 0) :
    ∃ (ha : a ∈ d.Λ), ⟨a, ha⟩ ∈ survivingWeights uV res ∧
      ∃ c : K, v.val = c • res (highestVec uV ⟨a, ha⟩).val := by
  have _ : Nontrivial B_Z := ⟨v.val, 0, hne⟩
  let _ : CharP B_Z 2 := charP_of_injective_ringHom (algebraMap K B_Z).injective 2
  obtain ⟨e, u, hu_wt, hu_eq⟩ := hhab a v hv
  have hv_pow_ne : v.val ^ (2 ^ e) ≠ 0 := fun hz =>
    hne (IsReduced.eq_zero v.val ⟨2 ^ e, hz⟩)
  have hu_ne : u.val ≠ 0 := fun hz => hv_pow_ne (by rw [← hu_eq, hz, map_zero])
  have hpow_mem : (2 ^ e : ℕ) • a ∈ d.Λ := upperFixed_weight_mem_Λ uV hu_wt hu_ne
  have ha : a ∈ d.Λ := mem_Λ_of_nsmul_mem (Nat.two_pow_pos e) hpow_mem
  let lam : d.Λ := ⟨a, ha⟩
  have hu_smul : u = (uV.equiv u).coeff ((2 ^ e : ℕ) • lam) • highestVec uV ((2 ^ e : ℕ) • lam) :=
    upperFixed_eq_smul_highestVec uV (lam := (2 ^ e : ℕ) • lam) hu_wt
  obtain ⟨r, hr⟩ := exists_pow_two_pow_eq e ((uV.equiv u).coeff ((2 ^ e : ℕ) • lam))
  have hres_eq : v.val ^ (2 ^ e) = (r • res (highestVec uV lam).val) ^ (2 ^ e) := by
    rw [← hu_eq, congrArg Subtype.val hu_smul, Subalgebra.coe_smul, map_smul,
      highestVec_nsmul, Subalgebra.coe_pow, map_pow, smul_pow, hr]
  have hdiff_pow : (v.val - r • res (highestVec uV lam).val) ^ (2 ^ e) = 0 := by
    rw [sub_pow_two_pow, hres_eq, sub_self]
  have hveq : v.val = r • res (highestVec uV lam).val :=
    sub_eq_zero.mp (IsReduced.eq_zero _ ⟨2 ^ e, hdiff_pow⟩)
  have hsurv : lam ∈ survivingWeights uV res := fun hz =>
    hne (by rw [hveq, hz, smul_zero])
  exact ⟨ha, hsurv, r, hveq⟩

theorem restriction_upperFixed_surjective [CharP K 2] [IsAlgClosed K] [IsReduced B_Z]
    (uV : d.UpperIso X_V) {res : B_V →ₐ[K] B_Z}
    (hhab : HaboushPowerLift d X_V X_Z res) :
    ∀ v : X_Z.upperFixed F, ∃ u : X_V.upperFixed F, res u.val = v.val := by
  intro v
  let s := d.split X_Z.rep
  have hterm : ∀ i : F.P, ∃ u : X_V.upperFixed F, res u.val = s.proj i v.val := by
    intro i
    by_cases h0 : s.proj i v.val = 0
    · exact ⟨0, by rw [Subalgebra.coe_zero, map_zero, h0]⟩
    · let vi : X_Z.upperFixed F := ⟨s.proj i v.val, d.upper_proj X_Z v i⟩
      obtain ⟨ha, _, c, hc⟩ := restriction_highest_mult_one uV hhab vi (s.weight_proj i v.val) h0
      exact ⟨c • highestVec uV ⟨i, ha⟩, by rw [Subalgebra.coe_smul, map_smul, ← hc]⟩
  choose u hu using hterm
  refine ⟨∑ i ∈ s.support v.val, u i, ?_⟩
  have hcoe : (∑ i ∈ s.support v.val, u i : X_V.upperFixed F).val =
      ∑ i ∈ s.support v.val, (u i).val := map_sum (X_V.upperFixed F).val _ _
  rw [hcoe, map_sum]
  calc
    ∑ i ∈ s.support v.val, res (u i).val = ∑ i ∈ s.support v.val, s.proj i v.val :=
      Finset.sum_congr rfl fun i _ => hu i
    _ = v.val := s.sum_proj v.val

/-- Bundle of the algebraic/representation consequences of `prop:restriction` for `res : B_V →ₐ[K] B_Z`. -/
structure RestrictionResult (d : F.Data) (X_V : G.AlgebraAction B_V) (X_Z : G.AlgebraAction B_Z)
    (uV : d.UpperIso X_V) (hV : d.HeightIso X_V) (res : B_V →ₐ[K] B_Z) : Prop where
  /-- `res` is surjective on `B_V → B_Z`. -/
  surjective : Function.Surjective res
  /-- `res` is strict for the height filtration `W`: `res (W_m B_V) = W_m B_Z`. -/
  strict_W : ∀ m : ℤ, (d.W X_V.rep m).map res.toLinearMap = d.W X_Z.rep m
  /-- Highest vectors survive with multiplicity one. -/
  highest_surj : ∀ v : X_Z.upperFixed F, ∃ u : X_V.upperFixed F, res u.val = v.val
  /-- Associated graded projection: `x ∈ W_m B_V` maps into `W_{m-1} B_Z` iff its top Cartan
  coefficients at all surviving weights of height `m` vanish. -/
  gr_proj : ∀ (m : ℤ) (x : B_V) (hx : x ∈ d.W X_V.rep m),
    res x ∈ d.W X_Z.rep (m - 1) ↔
      ∀ i : d.Λ, d.height i.val = m → i ∈ survivingWeights uV res →
        (hV.equiv (d.leading X_V m x hx)).val.coeff i = 0
  /-- `ker res` admits a good filtration whose successive quotients are the complementary
  costandard modules `∇(i)` for `i ∉ survivingWeights uV res`. -/
  ker_good : ∃ (stage : ℕ → Submodule K B_V)
      (hstab : ∀ n (g : G.Point K), ∀ x ∈ stage n, X_V.act g x ∈ stage n),
    stage 0 = ⊥ ∧
    Monotone stage ∧
    (∀ x, x ∈ RingHom.ker res.toRingHom ↔ ∃ n, x ∈ stage n) ∧
    (∀ n, stage n = stage (n + 1) ∨
      ∃ i : d.Λ, i ∉ survivingWeights uV res ∧
        ∃ p : stage (n + 1) →ₗ[K] d.nabla i.val,
          Function.Surjective p ∧
          (∀ x : stage (n + 1), p x = 0 ↔ x.val ∈ stage n) ∧
          ∀ (g : G.Point K) (x : stage (n + 1)),
            p ⟨X_V.act g x.val, hstab (n + 1) g x.val x.property⟩ =
              inducedAct d.weights i.val g (p x))

/-- **Core height-strictness and good-filtration theorem (`prop:restriction`, L1810–1845)**:
assuming `HaboushPowerLift` and `IsReduced B_Z`, restriction `res : B_V →ₐ[K] B_Z` is surjective,
strict for `W`, projects `gr_W` onto the summands indexed by `Λ(Z)`, and its kernel has a
good filtration by the complementary costandard modules. -/
theorem prop_restriction_general [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsReduced B_Z] (red : G.Reductive)
    (uV : d.UpperIso X_V) (hV : d.HeightIso X_V) {res : B_V →ₐ[K] B_Z}
    (heq : PointEquivariant X_V X_Z res) (hhab : HaboushPowerLift d X_V X_Z res) :
    RestrictionResult d X_V X_Z uV hV res := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let ord := rank.ordinary red hr
  have hexp : d.Expansion := ord.expansion
  have hcon : d.ContractsBoth := ord.parameters.contracts ord.positive
  have hsec : d.HasSections := ord.ordinary.twoSided.has_sections
  obtain ⟨upV, _⟩ := hcon.rational X_V.rep
  obtain ⟨upZ, downZ⟩ := hcon.rational X_Z.rep
  -- Step 1: W_m B_Z = ⊥ for m < 0.
  have hWZ_neg : ∀ {m : ℤ}, m < 0 → d.W X_Z.rep m = ⊥ := by
    intro m hm
    by_contra hn
    let s := d.split X_Z.rep
    obtain ⟨i, x, hx, hne, hi⟩ := s.highest upZ (s.level_stable m) (m := m)
      (fun _ h => s.bound h) hn
    have hle := d.W_weight X_Z.rep hx hi.1 hne
    let xi : X_Z.upperFixed F := ⟨x, fun u hu => (X_Z.act_rep u x).symm.trans (hi.2 u hu)⟩
    obtain ⟨hiΛ, _, _⟩ := restriction_highest_mult_one uV hhab xi hi.1 hne
    exact hm.not_ge ((d.height_nonneg ⟨i, hiΛ⟩).trans hle)
  -- Step 2: E_i(x) = (hV.equiv (leading m x)).coeff i 1 depends only on proj i x.
  have hlead_smul : ∀ (m : ℤ) (c : K) (y : B_V) (hy : y ∈ d.W X_V.rep m),
      d.leading X_V m (c • y) (Submodule.smul_mem _ c hy) = c • d.leading X_V m y hy := fun m c y hy =>
    map_smul ((d.heightFiltration X_V).term m) c ⟨y, hy⟩
  have hlead_congr : ∀ (m : ℤ) {x₁ x₂ : B_V} (h₁ : x₁ ∈ d.W X_V.rep m) (h₂ : x₂ ∈ d.W X_V.rep m),
      x₁ = x₂ → d.leading X_V m x₁ h₁ = d.leading X_V m x₂ h₂ := by
    rintro m x _ h₁ h₂ rfl; rfl
  have hE_proj : ∀ (m : ℤ) (i : d.Λ) (x : B_V) (hx : x ∈ d.W X_V.rep m),
      (hV.equiv (d.leading X_V m x hx)).val.coeff i 1 =
      (hV.equiv (d.leading X_V m ((d.split X_V.rep).proj i.val x) (d.proj_W X_V hx i.val))).val.coeff i 1 := by
    intro m i x hx
    let s := d.split X_V.rep
    have hlin : ∀ (y : B_V) (hy : y ∈ d.W X_V.rep m) (j : F.P),
        y ∈ d.weight X_V.rep j → j ≠ i.val →
        (hV.equiv (d.leading X_V m y hy)).val.coeff i 1 = 0 := by
      intro y hy j hj hne
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
      have hact := hV.action m y hy (F.T.τ t) i 1
      have hLHS : X_V.act (F.T.τ t) y = (character j t : K) • y := by
        rw [← X_V.act_rep]; exact (d.eig_iff X_V.rep).mp hj t
      have hL : (hV.equiv (d.leading X_V m (X_V.act (F.T.τ t) y) (d.W_act X_V hy (F.T.τ t)))).val.coeff i 1 =
          (character j t : K) * (hV.equiv (d.leading X_V m y hy)).val.coeff i 1 := by
        rw [hlead_congr m (d.W_act X_V hy (F.T.τ t)) (Submodule.smul_mem _ _ hy) hLHS,
          hlead_smul, map_smul]
        rfl
      have hR : (hV.equiv (d.leading X_V m y hy)).val.coeff i ((F.T.τ t)⁻¹ * 1) =
          (character i.val t : K) * (hV.equiv (d.leading X_V m y hy)).val.coeff i 1 := by
        rw [mul_one, ← one_mul (F.T.τ t)⁻¹]
        have h1 := ((hV.equiv (d.leading X_V m y hy)).property i).2.2 1 (F.T.τ t) ⟨t, rfl⟩
        change _ = F.T.χ i.val (F.T.τ t) * _ at h1
        rwa [Torus.χ_apply] at h1
      rw [hL, hR] at hact
      have hsub0 : ((character j t : K) - (character i.val t : K)) *
          (hV.equiv (d.leading X_V m y hy)).val.coeff i 1 = 0 := by
        rw [sub_mul, hact, sub_self]
      have hdiff_ne : (character j t : K) - (character i.val t : K) ≠ 0 :=
        sub_ne_zero.mpr (fun he => ht (Units.ext he))
      exact (mul_eq_zero.mp hsub0).resolve_left hdiff_ne
    have hlead_sum : d.leading X_V m x hx =
        ∑ j ∈ s.support x, d.leading X_V m (s.proj j x) (d.proj_W X_V hx j) := by
      have hsub : (⟨x, hx⟩ : (d.heightFiltration X_V).space m) =
          ∑ j ∈ s.support x, (⟨s.proj j x, d.proj_W X_V hx j⟩ : (d.heightFiltration X_V).space m) := by
        apply Subtype.ext; rw [Submodule.coe_sum]; exact (s.sum_proj x).symm
      change (d.heightFiltration X_V).term m ⟨x, hx⟩ = _
      rw [hsub, map_sum]
      rfl
    have hcoeff_sum : (hV.equiv (d.leading X_V m x hx)).val.coeff i 1 =
        ∑ j ∈ s.support x, (hV.equiv (d.leading X_V m (s.proj j x) (d.proj_W X_V hx j))).val.coeff i 1 := by
      rw [hlead_sum, map_sum]
      have hcoe : (∑ j ∈ s.support x, hV.equiv (d.leading X_V m (s.proj j x) (d.proj_W X_V hx j))).val =
          ∑ j ∈ s.support x, (hV.equiv (d.leading X_V m (s.proj j x) (d.proj_W X_V hx j))).val :=
        map_sum d.cartanFamily.sums.val _ _
      rw [hcoe, AddMonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom i (∑ j ∈ s.support x, (hV.equiv (d.leading X_V m (s.proj j x) (d.proj_W X_V hx j))).val.coeff)) 1 = _
      rw [map_sum, Finset.sum_apply]
      rfl
    rw [hcoeff_sum]
    by_cases hi_supp : i.val ∈ s.support x
    · rw [Finset.sum_eq_single i.val]
      · intro j _ hj; exact hlin _ _ j (s.weight_proj j x) hj
      · intro hna; exact (hna hi_supp).elim
    · rw [Finset.sum_eq_zero (fun j hj => hlin _ _ j (s.weight_proj j x) (fun he => hi_supp (he ▸ hj)))]
      have h0 : s.proj i.val x = 0 := s.zero_outside hi_supp
      have hlead0 : d.leading X_V m (s.proj i.val x) (d.proj_W X_V hx i.val) = 0 := by
        rw [hlead_congr m (d.proj_W X_V hx i.val) (Submodule.zero_mem _) h0]
        exact map_zero ((d.heightFiltration X_V).term m)
      rw [hlead0, map_zero]; rfl
  -- Step 3: For each i : d.Λ, highestVec uV i ∈ W_{ht i} and has nonzero E_i-evaluation α_i.
  have hhv_W_and_alpha : ∀ i : d.Λ,
      ∃ (hw : (highestVec uV i).val ∈ d.W X_V.rep (d.height i.val)),
        (hV.equiv (d.leading X_V (d.height i.val) (highestVec uV i).val hw)).val.coeff i 1 ≠ 0 := by
    intro i
    let m := d.height i.val
    obtain ⟨f, hf1⟩ := hsec i
    let elem : d.Cartan := d.cartanFamily.incl i f
    have helem_ht : elem ∈ d.cartanPiece d.height m := by
      intro j hj
      change (AddMonoidAlgebra.single i f.val).coeff j = 0
      rw [AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (fun he => hj (by rw [he]))]
    obtain ⟨z, hz⟩ := hV.equiv.surjective elem
    have hz_grade : z ∈ (d.heightFiltration X_V).grade m :=
      (hV.height m z).mp (hz.symm ▸ helem_ht)
    obtain ⟨x, hx_lead⟩ := hz_grade
    have hx_eval : (hV.equiv (d.leading X_V m x.val x.property)).val.coeff i 1 = 1 := by
      change (hV.equiv ((d.heightFiltration X_V).term m x)).val.coeff i 1 = 1
      rw [hx_lead, hz]
      change (AddMonoidAlgebra.single i f.val).coeff i 1 = 1
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      exact hf1
    rw [hE_proj m i x.val x.property] at hx_eval
    have hpx_hi := (d.split X_V.rep).proj_highest upV x.property (i := i.val) rfl
    let px_up : X_V.upperFixed F :=
      ⟨(d.split X_V.rep).proj i.val x.val, fun u hu => (X_V.act_rep u _).symm.trans (hpx_hi.2 u hu)⟩
    have hpx_smul := upperFixed_eq_smul_highestVec uV (lam := i) (x := px_up) hpx_hi.1
    set c := (uV.equiv px_up).coeff i
    have hpx_val : (d.split X_V.rep).proj i.val x.val = c • (highestVec uV i).val :=
      congrArg Subtype.val hpx_smul
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hpx0 : (d.split X_V.rep).proj i.val x.val = 0 := by rw [hpx_val, hc0, zero_smul]
      have hlead0 : d.leading X_V m ((d.split X_V.rep).proj i.val x.val) (d.proj_W X_V x.property i.val) = 0 := by
        rw [hlead_congr m (d.proj_W X_V x.property i.val) (Submodule.zero_mem _) hpx0]
        exact map_zero ((d.heightFiltration X_V).term m)
      rw [hlead0, map_zero] at hx_eval
      exact zero_ne_one hx_eval
    have hhv_W : (highestVec uV i).val ∈ d.W X_V.rep m := by
      have h1 : (highestVec uV i).val = c⁻¹ • (d.split X_V.rep).proj i.val x.val := by
        rw [hpx_val, inv_smul_smul₀ hc_ne]
      rw [h1]
      exact Submodule.smul_mem _ _ (d.proj_W X_V x.property i.val)
    refine ⟨hhv_W, fun hzero => ?_⟩
    rw [hlead_congr m (d.proj_W X_V x.property i.val) (Submodule.smul_mem _ c hhv_W) hpx_val,
      hlead_smul, map_smul] at hx_eval
    change c * (hV.equiv (d.leading X_V m (highestVec uV i).val hhv_W)).val.coeff i 1 = 1 at hx_eval
    rw [hzero, mul_zero] at hx_eval
    exact zero_ne_one hx_eval
  let α : d.Λ → K := fun i =>
    (hV.equiv (d.leading X_V (d.height i.val) (highestVec uV i).val (hhv_W_and_alpha i).choose)).val.coeff i 1
  have hα_ne : ∀ i : d.Λ, α i ≠ 0 := fun i => (hhv_W_and_alpha i).choose_spec
  have hφ_exists : ∀ i : d.Λ, ∃ φ : B_Z →ₗ[K] K,
      i ∈ survivingWeights uV res → φ (res (highestVec uV i).val) = α i := by
    intro i
    by_cases hi : i ∈ survivingWeights uV res
    · let b := Module.Basis.ofVectorSpace K B_Z
      have hne_repr : b.repr (res (highestVec uV i).val) ≠ 0 := fun h0 =>
        hi (b.repr.injective (h0.trans (map_zero _).symm))
      obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (res (highestVec uV i).val) idx ≠ 0 := by
        by_contra! hall
        exact hne_repr (Finsupp.ext hall)
      refine ⟨(α i * (b.repr (res (highestVec uV i).val) idx)⁻¹) • b.coord idx, fun _ => ?_⟩
      rw [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, mul_assoc,
        inv_mul_cancel₀ hidx, mul_one]
    · exact ⟨0, fun h => (hi h).elim⟩
  choose φ hφ using hφ_exists
  -- Step 4: Exact naturality identity.
  have hnat : ∀ (m : ℤ) (i : d.Λ) (hi : d.height i.val = m) (hsurv : i ∈ survivingWeights uV res)
      (x : B_V) (hx : x ∈ d.W X_V.rep m),
      (d.split X_Z.rep).matrix (φ i) i.val (res x) = (hV.equiv (d.leading X_V m x hx)).val.coeff i := by
    intro m i hi hsurv x hx
    subst hi
    funext g
    rw [Weights.Split.matrix_apply, X_Z.act_rep, ← heq g⁻¹ x, ← heq.map_proj i.val (X_V.act g⁻¹ x)]
    have hact_gx := d.W_act X_V hx g⁻¹
    have hproj_hi := (d.split X_V.rep).proj_highest upV hact_gx (i := i.val) rfl
    let v_up : X_V.upperFixed F :=
      ⟨(d.split X_V.rep).proj i.val (X_V.act g⁻¹ x),
        fun u hu => (X_V.act_rep u _).symm.trans (hproj_hi.2 u hu)⟩
    have hv_smul := upperFixed_eq_smul_highestVec uV (lam := i) (x := v_up) hproj_hi.1
    set c := (uV.equiv v_up).coeff i
    have hv_val : (d.split X_V.rep).proj i.val (X_V.act g⁻¹ x) = c • (highestVec uV i).val :=
      congrArg Subtype.val hv_smul
    rw [hv_val, map_smul, map_smul, hφ i hsurv, smul_eq_mul]
    have hR : (hV.equiv (d.leading X_V (d.height i.val) x hx)).val.coeff i g =
        (hV.equiv (d.leading X_V (d.height i.val) (X_V.act g⁻¹ x) hact_gx)).val.coeff i 1 := by
      have h1 := hV.action (d.height i.val) x hx g⁻¹ i 1
      rw [inv_inv, mul_one] at h1
      exact h1.symm
    rw [hR, hE_proj (d.height i.val) i (X_V.act g⁻¹ x) hact_gx,
      hlead_congr (d.height i.val) (d.proj_W X_V hact_gx i.val)
        (Submodule.smul_mem _ c (hhv_W_and_alpha i).choose) hv_val,
      hlead_smul, map_smul]
    rfl
  -- Step 5: Row maps on B_Z and B_V.
  let survRow (m : ℤ) : Finset (hexp.row m) :=
    Finset.univ.filter (fun i : hexp.row m => i.val ∈ survivingWeights uV res)
  let matZ (m : ℤ) (i : hexp.row m) : d.W X_Z.rep m →ₗ[K] d.nabla i.val.val :=
    ((d.split X_Z.rep).matrix (φ i.val) i.val.val |>.domRestrict (d.W X_Z.rep m)).codRestrict
      (d.nabla i.val.val) (fun z => by
        have hi : d.height i.val.val = m := hexp.mem_row.mp i.property
        refine ⟨?_, fun g _ hu => ?_, fun g _ ht => (d.split X_Z.rep).matrix_torus _ _ _ g ht⟩
        · let f := (φ i.val).comp ((d.split X_Z.rep).proj i.val.val)
          refine ⟨G.σ (Representation.coeff X_Z.rep f z.val), funext fun g => ?_⟩
          change g.eval (G.σ _) = _
          rw [← Point.inv_eval]
          exact Representation.coeff_eval X_Z.rep f (G.pointDual g⁻¹) z.val
        · have hz_ht : z.val ∈ d.W X_Z.rep (d.height i.val.val) := by
            rw [hi]; exact z.property
          exact (d.split X_Z.rep).matrix_lower downZ (φ i.val) hz_ht g hu)
  let rowsZ (m : ℤ) : d.W X_Z.rep m →ₗ[K] (∀ i : survRow m, d.nabla i.val.val.val) :=
    LinearMap.pi fun i => matZ m i.val
  have hrowsZ_ker : ∀ (m : ℤ) (z : d.W X_Z.rep m),
      rowsZ m z = 0 ↔ z.val ∈ d.W X_Z.rep (m - 1) := by
    intro m z
    constructor
    · intro hz g i hi
      change m - 1 < d.height i at hi
      by_cases hi' : m < d.height i
      · exact z.property g i hi'
      have he : d.height i = m := by omega
      by_contra hne
      have hact := d.W_act X_Z z.property g
      have hhi := (d.split X_Z.rep).proj_highest upZ hact (i := i) he
      let xi : X_Z.upperFixed F :=
        ⟨(d.split X_Z.rep).proj i (X_Z.act g z.val),
          fun u hu => (X_Z.act_rep u _).symm.trans (hhi.2 u hu)⟩
      have hxi_ne : xi.val ≠ 0 := by
        change (d.split X_Z.rep).proj i (X_Z.act g z.val) ≠ 0
        rwa [← X_Z.act_rep]
      obtain ⟨hiΛ, hsurv, c, hc⟩ := restriction_highest_mult_one uV hhab xi hhi.1 hxi_ne
      have hc_ne : c ≠ 0 := fun hc0 => hxi_ne (by rw [hc, hc0, zero_smul])
      let j : hexp.row m := ⟨⟨i, hiΛ⟩, hexp.mem_row.mpr he⟩
      have hj : j ∈ survRow m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurv⟩
      have h0 := congrFun (congrArg Subtype.val (congrFun hz ⟨j, hj⟩)) g⁻¹
      change φ ⟨i, hiΛ⟩ ((d.split X_Z.rep).proj i (X_Z.rep.onPoints (g⁻¹)⁻¹ z.val)) = 0 at h0
      rw [inv_inv, X_Z.act_rep] at h0
      change φ ⟨i, hiΛ⟩ xi.val = 0 at h0
      rw [hc, map_smul, hφ ⟨i, hiΛ⟩ hsurv, smul_eq_mul] at h0
      exact (mul_ne_zero hc_ne (hα_ne ⟨i, hiΛ⟩)) h0
    · intro hz
      funext i
      apply Subtype.ext
      funext g
      change φ i.val.val ((d.split X_Z.rep).proj i.val.val.val (X_Z.rep.onPoints g⁻¹ z.val)) = 0
      have hi : m - 1 < d.height i.val.val.val := by
        have := hexp.mem_row.mp i.val.property; omega
      rw [hz g⁻¹ i.val.val.val hi, map_zero]
  let rowV (m : ℤ) : d.W X_V.rep m →ₗ[K] (∀ i : hexp.row m, d.nabla i.val.val) :=
    LinearMap.pi fun i =>
      { toFun := fun x => ⟨(hV.equiv (d.leading X_V m x.val x.property)).val.coeff i.val,
          (hV.equiv (d.leading X_V m x.val x.property)).property i.val⟩
        map_add' := fun x y => by
          apply Subtype.ext
          have h1 : d.leading X_V m (x.val + y.val) (Submodule.add_mem _ x.property y.property) =
              d.leading X_V m x.val x.property + d.leading X_V m y.val y.property :=
            map_add ((d.heightFiltration X_V).term m) x y
          change (hV.equiv (d.leading X_V m (x.val + y.val) _)).val.coeff i.val = _
          rw [h1, map_add]; rfl
        map_smul' := fun c x => by
          apply Subtype.ext
          change (hV.equiv (d.leading X_V m (c • x.val) _)).val.coeff i.val = _
          rw [hlead_smul, map_smul]; rfl }
  have hrowV_surj : ∀ m : ℤ, Function.Surjective (rowV m) := by
    intro m v
    let elem : d.Cartan := ∑ i : hexp.row m, d.cartanFamily.incl i.val (v i)
    have helem_ht : elem ∈ d.cartanPiece d.height m := by
      intro j hj
      have hcoe : elem.val = ∑ i : hexp.row m, (d.cartanFamily.incl i.val (v i)).val :=
        map_sum d.cartanFamily.sums.val _ _
      rw [hcoe, AddMonoidAlgebra.coeff_sum]
      change Finsupp.applyAddHom j (∑ i : hexp.row m, (d.cartanFamily.incl i.val (v i)).val.coeff) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      change (AddMonoidAlgebra.single i.val (v i).val).coeff j = 0
      rw [AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (fun (he : j = i.val) => hj (he ▸ hexp.mem_row.mp i.property))]
    obtain ⟨z, hz⟩ := hV.equiv.surjective elem
    obtain ⟨x, hx⟩ := (hV.height m z).mp (hz.symm ▸ helem_ht)
    refine ⟨x, funext fun i => Subtype.ext ?_⟩
    change (hV.equiv ((d.heightFiltration X_V).term m x)).val.coeff i.val = (v i).val
    rw [hx, hz]
    have hcoe : elem.val = ∑ j : hexp.row m, (d.cartanFamily.incl j.val (v j)).val :=
      map_sum d.cartanFamily.sums.val _ _
    rw [hcoe, AddMonoidAlgebra.coeff_sum]
    change Finsupp.applyAddHom i.val (∑ j : hexp.row m, (d.cartanFamily.incl j.val (v j)).val.coeff) = (v i).val
    rw [map_sum, Finset.sum_eq_single i]
    · change (AddMonoidAlgebra.single i.val (v i).val).coeff i.val = (v i).val
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro j _ hji
      change (AddMonoidAlgebra.single j.val (v j).val).coeff i.val = 0
      rw [AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (fun (he : i.val = j.val) => hji (Subtype.ext he.symm))]
    · intro hna; exact (hna (Finset.mem_univ i)).elim
  have hrowV_ker : ∀ (m : ℤ) (x : d.W X_V.rep m),
      rowV m x = 0 ↔ x.val ∈ d.W X_V.rep (m - 1) := by
    intro m x
    constructor
    · intro hx
      apply ((d.heightFiltration X_V).term_zero_iff x).mp
      apply hV.equiv.injective
      rw [map_zero]
      apply d.cartan_ext
      intro i
      by_cases hi : d.height i.val = m
      · exact congrArg Subtype.val (congrFun hx ⟨i, hexp.mem_row.mpr hi⟩)
      · exact ((hV.height m _).mpr ⟨x, rfl⟩) i hi
    · intro hx
      funext i
      apply Subtype.ext
      have h0 : d.leading X_V m x.val x.property = 0 :=
        ((d.heightFiltration X_V).term_zero_iff x).mpr hx
      change (hV.equiv (d.leading X_V m x.val x.property)).val.coeff i.val = 0
      rw [h0, map_zero]; rfl
  have hrows_compat : ∀ (m : ℤ) (x : d.W X_V.rep m) (i : survRow m),
      rowsZ m ⟨res x.val, heq.map_W x.property⟩ i = rowV m x i.val := by
    intro m x i
    apply Subtype.ext
    exact hnat m i.val.val (hexp.mem_row.mp i.val.property) (Finset.mem_filter.mp i.property).2
      x.val x.property
  -- Step 6: Strictness of res on every stage d.W X_V.rep m → d.W X_Z.rep m.
  have hstrict : ∀ m : ℤ, (d.W X_V.rep m).map res.toLinearMap = d.W X_Z.rep m := by
    suffices h : ∀ (n : ℕ) (m : ℤ), m < n →
        (d.W X_V.rep m).map res.toLinearMap = d.W X_Z.rep m by
      intro m
      rcases lt_or_ge m 0 with hm | hm
      · exact h 0 m hm
      · exact h (m.toNat + 1) m (by omega)
    intro n
    induction n with
    | zero =>
      intro m hm
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩; exact heq.map_W hx
      · rw [hWZ_neg (by omega)]; exact bot_le
    | succ n ih =>
      intro m hm
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩; exact heq.map_W hx
      · intro z hz
        let v : ∀ i : hexp.row m, d.nabla i.val.val := fun i =>
          if hi : i ∈ survRow m then rowsZ m ⟨z, hz⟩ ⟨i, hi⟩ else 0
        obtain ⟨x, hx⟩ := hrowV_surj m v
        have hdiff : z - res x.val ∈ d.W X_Z.rep (m - 1) := by
          apply (hrowsZ_ker m ⟨z - res x.val, Submodule.sub_mem _ hz (heq.map_W x.property)⟩).mp
          funext i
          have hsub_eq : (⟨z - res x.val, Submodule.sub_mem _ hz (heq.map_W x.property)⟩ : d.W X_Z.rep m) =
              ⟨z, hz⟩ - ⟨res x.val, heq.map_W x.property⟩ := rfl
          rw [hsub_eq, map_sub, Pi.sub_apply, hrows_compat m x i, hx]
          change rowsZ m ⟨z, hz⟩ i - (if hi : i.val ∈ survRow m then rowsZ m ⟨z, hz⟩ ⟨i.val, hi⟩ else 0) = 0
          rw [dite_eq_left i.property, sub_self]
        have hprev := ih (m - 1) (by omega)
        rw [← hprev] at hdiff
        obtain ⟨y, hy, hy_eq⟩ := hdiff
        refine ⟨x.val + y, Submodule.add_mem _ x.property (d.W_mono X_V.rep (by omega) hy), ?_⟩
        change res (x.val + y) = z
        rw [map_add, show res y = z - res x.val from hy_eq, add_sub_cancel]
  -- Step 7: Surjectivity of res.
  have hsurj : Function.Surjective res := by
    intro z
    obtain ⟨m, hm⟩ := d.W_exhaustive X_Z.rep z
    rw [← hstrict m] at hm
    obtain ⟨x, _, hx⟩ := hm
    exact ⟨x, hx⟩
  -- Step 8: Associated-graded projection formula.
  have hgr_proj : ∀ (m : ℤ) (x : B_V) (hx : x ∈ d.W X_V.rep m),
      res x ∈ d.W X_Z.rep (m - 1) ↔
        ∀ i : d.Λ, d.height i.val = m → i ∈ survivingWeights uV res →
          (hV.equiv (d.leading X_V m x hx)).val.coeff i = 0 := by
    intro m x hx
    rw [← hrowsZ_ker m ⟨res x, heq.map_W hx⟩]
    constructor
    · intro h0 i hi hsurv
      let j : hexp.row m := ⟨i, hexp.mem_row.mpr hi⟩
      have hj : j ∈ survRow m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurv⟩
      have h1 := congrFun h0 ⟨j, hj⟩
      rw [hrows_compat m ⟨x, hx⟩ ⟨j, hj⟩] at h1
      exact congrArg Subtype.val h1
    · intro h0
      funext i
      rw [hrows_compat m ⟨x, hx⟩ i]
      exact Subtype.ext (h0 i.val.val (hexp.mem_row.mp i.val.property) (Finset.mem_filter.mp i.property).2)
  -- Step 9: Good filtration on ker res with complementary costandard factors.
  let I : Submodule K B_V := (RingHom.ker res.toRingHom).restrictScalars K
  have hI_stable : ∀ (g : G.Point K) (x : B_V), x ∈ I → X_V.act g x ∈ I := by
    intro g x hx
    change res (X_V.act g x) = 0
    rw [heq g x, show res x = 0 from hx, map_zero]
  let compRow (m : ℤ) : Finset (hexp.row m) :=
    Finset.univ.filter (fun i : hexp.row m => i.val ∉ survivingWeights uV res)
  let kerPart (m : ℤ) (S : Finset (compRow m)) : Submodule K B_V :=
    { carrier := {x | x ∈ I ∧ ∃ hx : x ∈ d.W X_V.rep m,
        ∀ i : compRow m, i ∉ S → (rowV m ⟨x, hx⟩ i.val).val = 0}
      zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, fun i _ => by
        change (rowV m 0 i.val).val = 0; rw [map_zero]; rfl⟩
      add_mem' := by
        rintro x y ⟨hxI, hxW, hx0⟩ ⟨hyI, hyW, hy0⟩
        refine ⟨Submodule.add_mem _ hxI hyI, Submodule.add_mem _ hxW hyW, fun i hi => ?_⟩
        have hsum : (⟨x + y, Submodule.add_mem _ hxW hyW⟩ : d.W X_V.rep m) =
            ⟨x, hxW⟩ + ⟨y, hyW⟩ := rfl
        rw [hsum, map_add, Pi.add_apply, Submodule.coe_add, hx0 i hi, hy0 i hi, add_zero]
      smul_mem' := by
        rintro c x ⟨hxI, hxW, hx0⟩
        refine ⟨Submodule.smul_mem _ c hxI, Submodule.smul_mem _ c hxW, fun i hi => ?_⟩
        have hsm : (⟨c • x, Submodule.smul_mem _ c hxW⟩ : d.W X_V.rep m) = c • ⟨x, hxW⟩ := rfl
        rw [hsm, map_smul, Pi.smul_apply, Submodule.coe_smul, hx0 i hi, smul_zero] }
  have hkerPart_stable : ∀ m S (g : G.Point K) (x : B_V),
      x ∈ kerPart m S → X_V.act g x ∈ kerPart m S := by
    rintro m S g x ⟨hxI, hxW, hx0⟩
    refine ⟨hI_stable g x hxI, d.W_act X_V hxW g, fun i hi => funext fun y => ?_⟩
    change (hV.equiv (d.leading X_V m (X_V.act g x) (d.W_act X_V hxW g))).val.coeff i.val.val y = 0
    rw [hV.action m x hxW g i.val.val y]
    exact congrFun (hx0 i hi) (g⁻¹ * y)
  have hkerPart_empty : ∀ m, kerPart m ∅ = I ⊓ d.W X_V.rep (m - 1) := by
    intro m
    ext x
    constructor
    · rintro ⟨hxI, hxW, hx0⟩
      refine ⟨hxI, (hrowV_ker m ⟨x, hxW⟩).mp (funext fun i => Subtype.ext ?_)⟩
      by_cases hsurv : i.val ∈ survivingWeights uV res
      · have hzero : res x ∈ d.W X_Z.rep (m - 1) := by
          rw [show res x = 0 from hxI]; exact Submodule.zero_mem _
        exact (hgr_proj m x hxW).mp hzero i.val (hexp.mem_row.mp i.property) hsurv
      · exact hx0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurv⟩⟩ (Finset.notMem_empty _)
    · rintro ⟨hxI, hxW⟩
      have hxWm := d.W_mono X_V.rep (by omega : m - 1 ≤ m) hxW
      refine ⟨hxI, hxWm, fun i _ => ?_⟩
      exact congrArg Subtype.val (congrFun ((hrowV_ker m ⟨x, hxWm⟩).mpr hxW) i.val)
  have hkerPart_univ : ∀ m, kerPart m Finset.univ = I ⊓ d.W X_V.rep m := by
    intro m
    ext x
    exact ⟨fun ⟨hxI, hxW, _⟩ => ⟨hxI, hxW⟩,
      fun ⟨hxI, hxW⟩ => ⟨hxI, hxW, fun i hi => (hi (Finset.mem_univ i)).elim⟩⟩
  have hkerStep : ∀ (m : ℤ) (S : Finset (compRow m)) (i : compRow m), i ∉ S →
      ∃ (p : kerPart m (insert i S) →ₗ[K] d.nabla i.val.val.val),
        Function.Surjective p ∧
        (∀ x : kerPart m (insert i S), p x = 0 ↔ x.val ∈ kerPart m S) ∧
        ∀ (g : G.Point K) (x : kerPart m (insert i S)),
          p ⟨X_V.act g x.val, hkerPart_stable m (insert i S) g x.val x.property⟩ =
            inducedAct d.weights i.val.val.val g (p x) := by
    intro m S i hiS
    let p : kerPart m (insert i S) →ₗ[K] d.nabla i.val.val.val :=
      { toFun := fun x => rowV m ⟨x.val, x.property.2.1⟩ i.val
        map_add' := fun x y => by
          change rowV m (⟨x.val, x.property.2.1⟩ + ⟨y.val, y.property.2.1⟩) i.val = _
          rw [map_add, Pi.add_apply]
        map_smul' := fun c x => by
          change rowV m (c • ⟨x.val, x.property.2.1⟩) i.val = _
          rw [map_smul, Pi.smul_apply]; rfl }
    refine ⟨p, ?_, ?_, ?_⟩
    · intro f
      let v : ∀ j : hexp.row m, d.nabla j.val.val := Pi.single i.val f
      obtain ⟨x, hx⟩ := hrowV_surj m v
      have hres_prev : res x.val ∈ d.W X_Z.rep (m - 1) := by
        apply (hgr_proj m x.val x.property).mpr
        intro k hk hsurv
        have hkj : (⟨k, hexp.mem_row.mpr hk⟩ : hexp.row m) ≠ i.val := fun he =>
          (Finset.mem_filter.mp i.property).2 (by
            have : k = i.val.val := congrArg Subtype.val he
            exact this ▸ hsurv)
        have h1 := congrFun hx ⟨k, hexp.mem_row.mpr hk⟩
        dsimp only [v] at h1
        rw [Pi.single_eq_of_ne hkj] at h1
        exact congrArg Subtype.val h1
      rw [← hstrict (m - 1)] at hres_prev
      obtain ⟨x', hx', hx'_eq⟩ := hres_prev
      let y := x.val - x'
      have hyI : y ∈ I := by
        change res (x.val - x') = 0
        rw [map_sub, show res x' = res x.val from hx'_eq, sub_self]
      have hyW : y ∈ d.W X_V.rep m :=
        Submodule.sub_mem _ x.property (d.W_mono X_V.rep (by omega) hx')
      have hy_row : rowV m ⟨y, hyW⟩ = v := by
        have hsub : (⟨y, hyW⟩ : d.W X_V.rep m) =
            x - ⟨x', d.W_mono X_V.rep (by omega) hx'⟩ := rfl
        rw [hsub, map_sub, hx, (hrowV_ker m ⟨x', d.W_mono X_V.rep (by omega) hx'⟩).mpr hx', sub_zero]
      have hy_mem : y ∈ kerPart m (insert i S) := by
        refine ⟨hyI, hyW, fun j hj => ?_⟩
        rw [hy_row]
        dsimp only [v]
        have hne : j.val ≠ i.val := fun he =>
          hj (Finset.mem_insert_self i S |> fun h => (Subtype.ext he) ▸ h)
        rw [Pi.single_eq_of_ne hne]; rfl
      refine ⟨⟨y, hy_mem⟩, ?_⟩
      change rowV m ⟨y, hyW⟩ i.val = f
      rw [hy_row]
      dsimp only [v]
      rw [Pi.single_eq_same]
    · intro x
      constructor
      · intro hpx
        refine ⟨x.property.1, x.property.2.1, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; exact congrArg Subtype.val hpx
        · exact x.property.2.2 j (by simp [hji, hj])
      · intro hxS
        exact Subtype.ext (hxS.2.2 i hiS)
    · intro g x
      apply Subtype.ext
      funext y
      exact hV.action m x.val x.property.2.1 g i.val.val y
  let KerStep (S T : Submodule K B_V) : Prop :=
    S ≤ T ∧ T ≤ I ∧ ∃ ht : ∀ g : G.Point K, ∀ x ∈ T, X_V.act g x ∈ T,
      S = T ∨ ∃ i : d.Λ, i ∉ survivingWeights uV res ∧
        ∃ p : T →ₗ[K] d.nabla i.val, Function.Surjective p ∧
          (∀ x : T, p x = 0 ↔ x.val ∈ S) ∧
          ∀ (g : G.Point K) (x : T),
            p ⟨X_V.act g x.val, ht g _ x.property⟩ = inducedAct d.weights i.val g (p x)
  have hchain_m : ∀ m : ℤ, Chain KerStep (I ⊓ d.W X_V.rep (m - 1)) (I ⊓ d.W X_V.rep m) := by
    intro m
    suffices h : ∀ S : Finset (compRow m), Chain KerStep (kerPart m ∅) (kerPart m S) by
      simpa only [hkerPart_empty, hkerPart_univ] using h Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => exact Chain.refl _
    | @insert i S hi ih =>
      refine ih.snoc ⟨fun x ⟨hxI, hxW, hx0⟩ =>
        ⟨hxI, hxW, fun j hj => hx0 j (fun h => hj (Finset.mem_insert_of_mem h))⟩,
        fun _ hx => hx.1, hkerPart_stable m (insert i S), Or.inr ?_⟩
      obtain ⟨p, hps, hpk, hpa⟩ := hkerStep m S i hi
      exact ⟨i.val.val, (Finset.mem_filter.mp i.property).2, p, hps, hpk, hpa⟩
  have hWV_neg : d.W X_V.rep (-1) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hne
    have hbot : d.W X_V.rep (-1) ≠ ⊥ := fun h => hne ((Submodule.mem_bot K).mp (h ▸ hx))
    let s := d.split X_V.rep
    obtain ⟨j, y, hy, hyne, hj⟩ := s.highest upV (s.level_stable (-1)) (m := -1)
      (fun _ h => s.bound h) hbot
    have hle := d.W_weight X_V.rep hy hj.1 hyne
    let y_up : X_V.upperFixed F := ⟨y, fun u hu => (X_V.act_rep u y).symm.trans (hj.2 u hu)⟩
    have hjΛ := upperFixed_weight_mem_Λ uV (x := y_up) hj.1 hyne
    have hnn : 0 ≤ d.height j := d.height_nonneg ⟨j, hjΛ⟩
    omega
  let L (n : ℕ) : Submodule K B_V := I ⊓ d.W X_V.rep ((n : ℤ) - 1)
  have hL_chain : ∀ n : ℕ, Chain KerStep (L n) (L (n + 1)) := by
    intro n
    dsimp only [L]
    rw [show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega]
    exact hchain_m (n : ℤ)
  obtain ⟨stage, hstage0, hstage_step, hstage_reach⟩ := Chain.join L hL_chain (fun n =>
    ⟨le_rfl, inf_le_left, fun g _ hx => ⟨hI_stable g _ hx.1, d.W_act X_V hx.2 g⟩, Or.inl rfl⟩)
  have hbot0 : stage 0 = ⊥ := by
    rw [hstage0]; simp only [L, Nat.cast_zero, zero_sub, hWV_neg, inf_bot_eq]
  have hstage_mono : Monotone stage := monotone_nat_of_le_succ fun n => (hstage_step n).1
  have hstage_le_I : ∀ n, stage n ≤ I := by
    intro n
    cases n with
    | zero => rw [hbot0]; exact bot_le
    | succ n => exact (hstage_step n).2.1
  have hstage_stable : ∀ n (g : G.Point K), ∀ x ∈ stage n, X_V.act g x ∈ stage n := by
    intro n
    cases n with
    | zero =>
      rw [hbot0]
      exact fun _ _ hx => by rw [(Submodule.mem_bot K).mp hx, map_zero]; exact Submodule.zero_mem _
    | succ n => exact (hstage_step n).2.2.choose
  have hstage_ker : ∀ x, x ∈ RingHom.ker res.toRingHom ↔ ∃ n, x ∈ stage n := by
    intro x
    constructor
    · intro hxI
      obtain ⟨m, hm⟩ := d.W_exhaustive X_V.rep x
      obtain ⟨j, hj⟩ := hstage_reach (m.toNat + 1)
      refine ⟨j, hj ▸ ⟨hxI, d.W_mono X_V.rep (by omega) hm⟩⟩
    · rintro ⟨n, hxn⟩
      exact hstage_le_I n hxn
  refine ⟨hsurj, hstrict, restriction_upperFixed_surjective uV hhab, hgr_proj,
    ⟨stage, hstage_stable, hbot0, hstage_mono, hstage_ker, fun n => (hstage_step n).2.2.choose_spec⟩⟩

omit [Infinite K] in
/-- Functoriality of `Increasing.Gr`: any filtered `K`-algebra hom `φ : B₁ →ₐ[K] B₂` induces
a `K`-algebra hom `mapGr J₁ J₂ φ hφ : J₁.Gr →ₐ[K] J₂.Gr` via the Rees algebra. -/
def mapGr {B₁ B₂ : Type} [CommRing B₁] [Algebra K B₁] [CommRing B₂] [Algebra K B₂]
    (J₁ : Increasing K B₁) (J₂ : Increasing K B₂) (φ : B₁ →ₐ[K] B₂)
    (hφ : ∀ m x, x ∈ J₁.space m → φ x ∈ J₂.space m) : J₁.Gr →ₐ[K] J₂.Gr :=
  let liftRees : J₁.rees →ₐ[K] J₂.rees :=
    ((AddMonoidAlgebra.mapAlgHom ℤ φ).comp J₁.rees.val).codRestrict J₂.rees fun a m => by
      change ((AddMonoidAlgebra.mapAlgHom ℤ φ) a.val).coeff m ∈ J₂.space m
      rw [AddMonoidAlgebra.coeff_mapAlgHom]
      exact hφ m _ (a.property m)
  Ideal.Quotient.liftₐ J₁.shift (J₂.proj.comp liftRees) (fun a ha => by
    change J₂.proj (liftRees a) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro m
    change ((AddMonoidAlgebra.mapAlgHom ℤ φ) a.val).coeff m ∈ J₂.space (m - 1)
    rw [AddMonoidAlgebra.coeff_mapAlgHom]
    exact hφ (m - 1) _ (ha m))

omit [Infinite K] in
theorem mapGr_term {B₁ B₂ : Type} [CommRing B₁] [Algebra K B₁] [CommRing B₂] [Algebra K B₂]
    (J₁ : Increasing K B₁) (J₂ : Increasing K B₂) (φ : B₁ →ₐ[K] B₂)
    (hφ : ∀ m x, x ∈ J₁.space m → φ x ∈ J₂.space m) (m : ℤ) (x : J₁.space m) :
    mapGr J₁ J₂ φ hφ (J₁.term m x) = J₂.term m ⟨φ x.val, hφ m x.val x.property⟩ := by
  change J₂.proj _ = J₂.proj _
  congr 1
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
  change ((AddMonoidAlgebra.mapAlgHom ℤ φ) (AddMonoidAlgebra.single m x.val)).coeff k =
    (AddMonoidAlgebra.single m (φ x.val)).coeff k
  rw [AddMonoidAlgebra.coeff_mapAlgHom, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  by_cases hkm : k = m
  · subst hkm; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hkm, Finsupp.single_eq_of_ne hkm, map_zero]

/-- Induced associated-graded `K`-algebra homomorphism `gr_W(res) : d.GrW X_V →ₐ[K] d.GrW X_Z`. -/
def grRes {res : B_V →ₐ[K] B_Z} (heq : PointEquivariant X_V X_Z res) :
    d.GrW X_V →ₐ[K] d.GrW X_Z :=
  mapGr (d.heightFiltration X_V) (d.heightFiltration X_Z) res (fun _ _ hx => heq.map_W hx)

theorem grRes_leading {res : B_V →ₐ[K] B_Z} (heq : PointEquivariant X_V X_Z res)
    (m : ℤ) (x : B_V) (hx : x ∈ d.W X_V.rep m) :
    grRes heq (d.leading X_V m x hx) = d.leading X_Z m (res x) (heq.map_W hx) :=
  mapGr_term _ _ res (fun _ _ h => heq.map_W h) m ⟨x, hx⟩

theorem grRes_term {res : B_V →ₐ[K] B_Z} (heq : PointEquivariant X_V X_Z res)
    (m : ℤ) (x : (d.heightFiltration X_V).space m) :
    grRes heq ((d.heightFiltration X_V).term m x) =
      (d.heightFiltration X_Z).term m ⟨res x.val, heq.map_W x.property⟩ :=
  mapGr_term _ _ res (fun _ _ h => heq.map_W h) m x

theorem grRes_component {res : B_V →ₐ[K] B_Z} (heq : PointEquivariant X_V X_Z res)
    (m : ℤ) (z : d.GrW X_V) :
    (d.heightFiltration X_Z).component m (grRes heq z) =
      grRes heq ((d.heightFiltration X_V).component m z) := by
  induction z using (d.heightFiltration X_V).induction with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | hom n x =>
    rw [grRes_term]
    by_cases hmn : m = n
    · subst hmn
      rw [Increasing.component_term, Increasing.component_term, grRes_term]
    · rw [Increasing.component_other _ hmn, Increasing.component_other _ hmn, map_zero]

/-- **Height-graded comparison with `cartanFace d J` (`prop:restriction`, L1846–1852)**:
for an irreducible / domain quotient `B_Z` with `survivingWeights uV res = face d J`,
`gr_W(B_Z) ≃ₐ[K] cartanFace d J` as height-graded `K`-algebras, yielding
`Transfer.Height K (d.heightFiltration X_Z) (faceHeightPart d J)`. -/
def restriction_face_transfer [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsReduced B_Z] (red : G.Reductive)
    (uV : d.UpperIso X_V) (hV : d.HeightIso X_V) {res : B_V →ₐ[K] B_Z}
    (heq : PointEquivariant X_V X_Z res) (hhab : HaboushPowerLift d X_V X_Z res)
    {J : Finset F.P} (hJ : OppositionStable d J)
    (hface : ∀ lam : d.Λ, lam ∈ survivingWeights uV res ↔ lam.val ∈ face d J) :
    Transfer.Height K (d.heightFiltration X_Z) (faceHeightPart d J) := by
  have hres := prop_restriction_general red uV hV heq hhab
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let ψ : cartanFace d J →ₐ[K] d.GrW X_Z :=
    (grRes heq).comp (hV.equiv.symm.toAlgHom.comp (faceIncl d J))
  have hψ_grade : ∀ (m : ℤ) (a : cartanFace d J),
      faceHeightPart d J m a → ψ a ∈ (d.heightFiltration X_Z).grade m := by
    intro m a ha
    have ha_cartan : faceIncl d J a ∈ d.cartanPiece d.height m := (faceIncl_height d J m a).mpr ha
    have hz_grade : hV.equiv.symm (faceIncl d J a) ∈ (d.heightFiltration X_V).grade m := by
      rw [← hV.height m]
      simpa only [AlgEquiv.apply_symm_apply] using ha_cartan
    obtain ⟨x, hx⟩ := hz_grade
    refine ⟨⟨res x.val, heq.map_W x.property⟩, ?_⟩
    change (d.heightFiltration X_Z).term m ⟨res x.val, heq.map_W x.property⟩ =
      grRes heq (hV.equiv.symm (faceIncl d J a))
    rw [← hx, grRes_term]
  have hproj_comp : ∀ (m : ℤ) (a : cartanFace d J),
      (d.heightFiltration X_Z).component m (ψ a) = ψ ((faceHeightGrading d J).proj m a) := by
    intro m a
    obtain ⟨S, hS⟩ := (faceHeightGrading d J).decompose a
    conv_lhs => rw [← hS, map_sum, map_sum]
    by_cases hmS : m ∈ S
    · rw [Finset.sum_eq_single m]
      · obtain ⟨y, hy⟩ := hψ_grade m _ ((faceHeightGrading d J).homogeneous m a)
        rw [← hy, Increasing.component_term]
      · intro n _ hnm
        obtain ⟨y, hy⟩ := hψ_grade n _ ((faceHeightGrading d J).homogeneous n a)
        rw [← hy, Increasing.component_other _ hnm.symm]
      · intro h; exact (h hmS).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : (faceHeightGrading d J).proj m a = 0 := by
          have h1 := congrArg ((faceHeightGrading d J).proj m) hS
          rw [map_sum] at h1; rw [← h1]
          exact Finset.sum_eq_zero fun n hn =>
            ((faceHeightGrading d J).on_pure ((faceHeightGrading d J).homogeneous n a) m).trans
              (ite_eq_right (fun (h : m = n) => hmS (h ▸ hn)))
        rw [h0, map_zero]
      · intro n hn
        obtain ⟨y, hy⟩ := hψ_grade n _ ((faceHeightGrading d J).homogeneous n a)
        rw [← hy, Increasing.component_other _ (fun (h : m = n) => hmS (h ▸ hn))]
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hcomp_zero : ∀ m : ℤ, (faceHeightGrading d J).proj m a = 0 := by
      intro m
      let am := (faceHeightGrading d J).proj m a
      have ham_ht : faceHeightPart d J m am := (faceHeightGrading d J).homogeneous m a
      have hψ_am : ψ am = 0 := by
        rw [← hproj_comp m a, ha, map_zero]
      have ham_cartan : faceIncl d J am ∈ d.cartanPiece d.height m :=
        (faceIncl_height d J m am).mpr ham_ht
      have hz_grade : hV.equiv.symm (faceIncl d J am) ∈ (d.heightFiltration X_V).grade m := by
        rw [← hV.height m]; simpa using ham_cartan
      obtain ⟨x, hx⟩ := hz_grade
      have hres_zero : (d.heightFiltration X_Z).term m ⟨res x.val, heq.map_W x.property⟩ = 0 := by
        rw [← grRes_term heq m x, hx]; exact hψ_am
      have hres_prev : res x.val ∈ d.W X_Z.rep (m - 1) :=
        ((d.heightFiltration X_Z).term_zero_iff ⟨res x.val, heq.map_W x.property⟩).mp hres_zero
      have hcoeff0 := (hres.gr_proj m x.val x.property).mp hres_prev
      apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext
      intro i
      change am.val.coeff i = 0
      by_cases hi : d.height i.val = m
      · have hsurv : faceToΛ d J i ∈ survivingWeights uV res :=
          (hface (faceToΛ d J i)).mpr i.property
        have h1 := hcoeff0 (faceToΛ d J i) hi hsurv
        change (hV.equiv ((d.heightFiltration X_V).term m x)).val.coeff (faceToΛ d J i) = 0 at h1
        rw [hx, AlgEquiv.apply_symm_apply, faceIncl_coeff_mem] at h1
        exact h1
      · exact ham_ht i hi
    obtain ⟨S, hS⟩ := (faceHeightGrading d J).decompose a
    rw [← hS]
    exact Finset.sum_eq_zero fun m _ => hcomp_zero m
  have hψ_surj : Function.Surjective ψ := by
    intro y
    induction y using (d.heightFiltration X_Z).induction with
    | zero => exact ⟨0, map_zero _⟩
    | add y₁ y₂ hy₁ hy₂ =>
      obtain ⟨a₁, rfl⟩ := hy₁; obtain ⟨a₂, rfl⟩ := hy₂
      exact ⟨a₁ + a₂, map_add _ _ _⟩
    | hom m z =>
      have hz_mem : z.val ∈ d.W X_Z.rep m := z.property
      rw [← hres.strict_W m] at hz_mem
      obtain ⟨x, hx, hxz⟩ := hz_mem
      let c : d.Cartan := hV.equiv (d.leading X_V m x hx)
      have hc_ht : c ∈ d.cartanPiece d.height m := (hV.height m _).mpr ⟨⟨x, hx⟩, rfl⟩
      let a : cartanFace d J := faceProj d J hJroot c
      have ha_ht : faceHeightPart d J m a := faceProj_height d J hJroot m hc_ht
      have hia_ht : faceIncl d J a ∈ d.cartanPiece d.height m := (faceIncl_height d J m a).mpr ha_ht
      have hz'_grade : hV.equiv.symm (faceIncl d J a) ∈ (d.heightFiltration X_V).grade m := by
        rw [← hV.height m]; simpa using hia_ht
      obtain ⟨x', hx'⟩ := hz'_grade
      have hdiff_prev : res (x - x'.val) ∈ d.W X_Z.rep (m - 1) := by
        apply (hres.gr_proj m (x - x'.val) (Submodule.sub_mem _ hx x'.property)).mpr
        intro i hi hsurv
        have hlead_sub : d.leading X_V m (x - x'.val) (Submodule.sub_mem _ hx x'.property) =
            d.leading X_V m x hx - d.leading X_V m x'.val x'.property :=
          map_sub ((d.heightFiltration X_V).term m) ⟨x, hx⟩ x'
        rw [hlead_sub, map_sub]
        change (c.val - (hV.equiv ((d.heightFiltration X_V).term m x')).val).coeff i = 0
        rw [hx', AlgEquiv.apply_symm_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
        have hiJ : i.val ∈ face d J := (hface i).mp hsurv
        have hfac : (faceIncl d J a).val.coeff i = c.val.coeff i :=
          (faceIncl_coeff_mem d J a ⟨i.val, hiJ⟩).trans (faceProj_coeff d J hJroot c ⟨i.val, hiJ⟩)
        rw [hfac, sub_self]
      refine ⟨a, ?_⟩
      change grRes heq (hV.equiv.symm (faceIncl d J a)) = (d.heightFiltration X_Z).term m z
      rw [← hx', grRes_term]
      apply ((d.heightFiltration X_Z).term_eq_iff _ z).mpr
      change res x'.val - z.val ∈ d.W X_Z.rep (m - 1)
      have heq' : res x'.val - z.val = -(res (x - x'.val)) := by
        rw [map_sub, show res x = z.val from hxz]; abel
      rw [heq']
      exact Submodule.neg_mem _ hdiff_prev
  have hWZ_neg1 : (d.heightFiltration X_Z).space (-1) = ⊥ := by
    change d.W X_Z.rep (-1) = ⊥
    rw [← hres.strict_W (-1)]
    have hWV_neg1 : d.W X_V.rep (-1) = ⊥ := by
      let := red.domain
      obtain ⟨rank, hr⟩ := root_structure K G red F d
      let ord := rank.ordinary red hr
      obtain ⟨upV, _⟩ := (ord.parameters.contracts ord.positive).rational X_V.rep
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      by_contra hne
      have hbot : d.W X_V.rep (-1) ≠ ⊥ := fun h => hne ((Submodule.mem_bot K).mp (h ▸ hx))
      let s := d.split X_V.rep
      obtain ⟨j, y, hy, hyne, hj⟩ := s.highest upV (s.level_stable (-1)) (m := -1)
        (fun _ h => s.bound h) hbot
      have hle := d.W_weight X_V.rep hy hj.1 hyne
      let y_up : X_V.upperFixed F := ⟨y, fun u hu => (X_V.act_rep u y).symm.trans (hj.2 u hu)⟩
      have hjΛ := upperFixed_weight_mem_Λ uV (x := y_up) hj.1 hyne
      have hnn : 0 ≤ d.height j := d.height_nonneg ⟨j, hjΛ⟩
      omega
    rw [hWV_neg1, Submodule.map_bot]
  exact
    { equiv := AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
      bottom := hWZ_neg1
      grade := fun q a => by
        constructor
        · exact hψ_grade q a
        · intro hq
          obtain ⟨y, hy⟩ := hq
          have hcomp : ∀ m ≠ q, (faceHeightGrading d J).proj m a = 0 := by
            intro m hmq
            apply hψ_inj
            rw [map_zero, ← hproj_comp m a]
            have hy' : (d.heightFiltration X_Z).term q y = ψ a := hy
            rw [← hy', Increasing.component_other _ hmq]
          obtain ⟨S, hS⟩ := (faceHeightGrading d J).decompose a
          have ha_eq : a = (faceHeightGrading d J).proj q a := by
            conv_lhs => rw [← hS]
            by_cases hqS : q ∈ S
            · rw [Finset.sum_eq_single q]
              · intro m _ hmq; exact hcomp m hmq
              · intro h; exact (h hqS).elim
            · rw [Finset.sum_eq_zero fun m hm => hcomp m (fun h => hqS (h ▸ hm))]
              symm
              have h1 := congrArg ((faceHeightGrading d J).proj q) hS
              rw [map_sum] at h1
              rw [← h1]
              exact Finset.sum_eq_zero fun m hm =>
                ((faceHeightGrading d J).on_pure ((faceHeightGrading d J).homogeneous m a) q).trans
                  (ite_eq_right (fun (h : q = m) => hqS (h ▸ hm)))
          rw [ha_eq]
          exact (faceHeightGrading d J).homogeneous q a }

/-- **Full `prop:restriction` for irreducible (domain) closed invariant `Z`**
(`cohomology.tex`, L1810–1853):
1. `res : B_V →ₐ[K] B_Z` satisfies `RestrictionResult` (surjective, strict for `W`, good filtration
   on `ker res`, associated graded projection onto `face d J`).
2. `survivingWeights uV res = face d J` for a unique `OppositionStable d J`.
3. `B_Z` is normal (`IsIntegrallyClosed`), Gorenstein (`Gorenstein`), strongly `F`-regular
   (`StronglyFRegular`), finite type, of Krull dimension `D_J d J`. -/
theorem prop_restriction [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsDomain B_Z] (red : G.Reductive)
    (uV : d.UpperIso X_V) (hV : d.HeightIso X_V) {res : B_V →ₐ[K] B_Z}
    (heq : PointEquivariant X_V X_Z res) (hhab : HaboushPowerLift d X_V X_Z res) :
    RestrictionResult d X_V X_Z uV hV res ∧
    ∃! J : Finset F.P, OppositionStable d J ∧
      (∀ lam : d.Λ, lam ∈ survivingWeights uV res ↔ lam.val ∈ face d J) ∧
      Algebra.FiniteType K B_Z ∧
      IsIntegrallyClosed B_Z ∧
      Gorenstein B_Z ∧
      StronglyFRegular B_Z ∧
      ringKrullDim B_Z = ↑(D_J d J) := by
  obtain ⟨hsupp, hnod, hexp, ⟨wrep⟩⟩ := reductive_root_hypotheses d red
  have hopp : d.Opposes := hsupp.opposes hexp
  obtain ⟨J, ⟨hJopp, hJface⟩, hJuniq⟩ :=
    survivingWeights_eq_face_of_domain hsupp hnod hopp wrep uV res
  have hres := prop_restriction_general red uV hV heq hhab
  let E := restriction_face_transfer red uV hV heq hhab hJopp hJface
  have hJroot : J ⊆ d.roots := hJopp.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  refine ⟨hres, J, ⟨hJopp, hJface,
    filtered_face_finiteType d J red hJroot E,
    filtered_face_normal d J red hJopp E,
    filtered_face_gorenstein d J red hJopp E,
    filtered_face_stronglyFRegular d J red hJopp E,
    filtered_face_dim d J red hJopp E⟩,
    fun J' ⟨hJ'opp, hJ'face, _⟩ => hJuniq J' ⟨hJ'opp, hJ'face⟩⟩

end HighestAndRestriction

end Restriction

/-! ## Section 2: `cor:faces` — Closed Invariant Subsets, Unions, Intersections & Boundary Codimension -/

section Faces

variable {K A B_V B₁ B₂ : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B_V] [Algebra K B_V] [CommRing B₁] [Algebra K B₁] [CommRing B₂] [Algebra K B₂]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

section GrIdealGeneral

/-- Associated graded ideal `gr_W(I) ⊆ J.Gr` of an ideal `I` with respect to an increasing
filtration `J : Increasing K B_V`: elements whose every homogeneous component is represented
by a leading term from `I`. -/
def grIdeal (J : Increasing K B_V) (I : Ideal B_V) : Ideal J.Gr where
  carrier := {z | ∀ m : ℤ, ∃ (x : B_V) (hx : x ∈ J.space m), x ∈ I ∧ J.term m ⟨x, hx⟩ = J.component m z}
  zero_mem' m := ⟨0, Submodule.zero_mem _, I.zero_mem, by rw [map_zero]; exact map_zero (J.term m)⟩
  add_mem' {z₁ z₂} hz₁ hz₂ m := by
    obtain ⟨x₁, hx₁, hx₁I, h₁⟩ := hz₁ m
    obtain ⟨x₂, hx₂, hx₂I, h₂⟩ := hz₂ m
    refine ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, I.add_mem hx₁I hx₂I, ?_⟩
    rw [map_add, ← h₁, ← h₂]
    exact map_add (J.term m) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  smul_mem' a {z} hz := by
    have hcomp_mul : ∀ (n m : ℤ) (y : J.space n) (w : J.Gr),
        J.component m (J.term n y * w) = J.term n y * J.component (m - n) w := by
      intro n m y w
      induction w using J.induction with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => rw [mul_add, map_add, map_add, mul_add, hw₁, hw₂]
      | hom k u =>
        rw [J.term_mul]
        by_cases hmk : m = n + k
        · subst hmk
          have hk : n + k - n = k := by omega
          rw [hk, Increasing.component_term, Increasing.component_term, J.term_mul]
        · have hk : m - n ≠ k := by omega
          rw [Increasing.component_other _ hmk, Increasing.component_other _ hk, mul_zero]
    induction a using J.induction with
    | zero =>
      intro m
      rw [smul_eq_mul, zero_mul, map_zero]
      exact ⟨0, Submodule.zero_mem _, I.zero_mem, map_zero (J.term m)⟩
    | add a₁ a₂ ha₁ ha₂ =>
      intro m
      rw [smul_eq_mul, add_mul, map_add]
      obtain ⟨x₁, hx₁, hx₁I, h₁⟩ := ha₁ m
      obtain ⟨x₂, hx₂, hx₂I, h₂⟩ := ha₂ m
      refine ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, I.add_mem hx₁I hx₂I, ?_⟩
      change J.term m (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) = _
      rw [map_add, h₁, h₂]; rfl
    | hom n y =>
      intro m
      obtain ⟨x, hx, hxI, hxm⟩ := hz (m - n)
      have heq : n + (m - n) = m := add_sub_cancel n m
      have hmulW : y.val * x ∈ J.space m := heq ▸ J.mul y.property hx
      refine ⟨y.val * x, hmulW, I.mul_mem_left y.val hxI, ?_⟩
      rw [smul_eq_mul, hcomp_mul n m y z, ← hxm, J.term_mul]
      have hterm_eq : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (v : B_V) (hv₁ : v ∈ J.space k₁) (hv₂ : v ∈ J.space k₂),
          J.term k₁ ⟨v, hv₁⟩ = J.term k₂ ⟨v, hv₂⟩ := by
        rintro k _ rfl v _ _; rfl
      exact hterm_eq heq.symm (y.val * x) hmulW (J.mul y.property hx)

theorem grIdeal_mono (J : Increasing K B_V) {I₁ I₂ : Ideal B_V} (h : I₁ ≤ I₂) :
    grIdeal J I₁ ≤ grIdeal J I₂ := fun _ hz m => by
  obtain ⟨x, hx, hxI, hm⟩ := hz m
  exact ⟨x, hx, h hxI, hm⟩

theorem leading_mem_grIdeal {J : Increasing K B_V} {I : Ideal B_V} {m : ℤ} {x : B_V}
    (hx : x ∈ J.space m) (hxI : x ∈ I) : J.term m ⟨x, hx⟩ ∈ grIdeal J I := by
  intro k
  by_cases hkm : k = m
  · subst hkm
    exact ⟨x, hx, hxI, (Increasing.component_term J k ⟨x, hx⟩).symm⟩
  · exact ⟨0, Submodule.zero_mem _, I.zero_mem, by
      rw [Increasing.component_other J hkm]; exact map_zero (J.term k)⟩

/-- If `I₁ ≤ I₂` and `grIdeal J I₁ = grIdeal J I₂` (with `J.space (-1) = ⊥`), then `I₁ = I₂`. -/
theorem ideal_eq_of_le_of_grIdeal_eq {J : Increasing K B_V} (hbot : J.space (-1) = ⊥)
    {I₁ I₂ : Ideal B_V} (hle : I₁ ≤ I₂) (hgr : grIdeal J I₁ = grIdeal J I₂) : I₁ = I₂ := by
  apply le_antisymm hle
  suffices h : ∀ (n : ℕ) (m : ℤ), m < n → ∀ x ∈ I₂, x ∈ J.space m → x ∈ I₁ by
    intro x hx
    obtain ⟨m, hm⟩ := J.exhaustive x
    rcases lt_or_ge m 0 with hneg | hnn
    · exact h 0 m hneg x hx hm
    · exact h (m.toNat + 1) m (by omega) x hx hm
  intro n
  induction n with
  | zero =>
    intro m hm x _ hxW
    have h0 : x ∈ J.space (-1) := J.mono (by omega) hxW
    rw [hbot] at h0
    rw [(Submodule.mem_bot K).mp h0]
    exact I₁.zero_mem
  | succ n ih =>
    intro m hm x hxI₂ hxW
    have hlead : J.term m ⟨x, hxW⟩ ∈ grIdeal J I₁ := by
      rw [hgr]
      exact leading_mem_grIdeal hxW hxI₂
    obtain ⟨y, hyW, hyI₁, hym⟩ := hlead m
    rw [Increasing.component_term] at hym
    have hdiffW : x - y ∈ J.space (m - 1) := (J.term_eq_iff ⟨x, hxW⟩ ⟨y, hyW⟩).mp hym.symm
    have hdiffI₂ : x - y ∈ I₂ := I₂.sub_mem hxI₂ (hle hyI₁)
    have hdiffI₁ : x - y ∈ I₁ := ih (m - 1) (by omega) (x - y) hdiffI₂ hdiffW
    have heq : x = y + (x - y) := by abel
    rw [heq]
    exact I₁.add_mem hyI₁ hdiffI₁

/-- **Cancellation-lifting theorem (`cor:faces`, L1880–1882)**:
whenever `gr_W(I₁ ⊓ I₂) = gr_W(I₁) ⊓ gr_W(I₂)`, we have `gr_W(I₁ ⊔ I₂) = gr_W(I₁) ⊔ gr_W(I₂)`. -/
theorem grIdeal_sup_of_grIdeal_inf {J : Increasing K B_V} {I₁ I₂ : Ideal B_V}
    (hinf : grIdeal J (I₁ ⊓ I₂) = grIdeal J I₁ ⊓ grIdeal J I₂) :
    grIdeal J (I₁ ⊔ I₂) = grIdeal J I₁ ⊔ grIdeal J I₂ := by
  apply le_antisymm _ (sup_le (grIdeal_mono J le_sup_left) (grIdeal_mono J le_sup_right))
  have hstep : ∀ (n : ℕ) (m : ℤ) (x₁ x₂ : B_V),
      x₁ ∈ I₁ → x₂ ∈ I₂ →
      ∀ (h12 : x₁ + x₂ ∈ J.space m),
      x₁ ∈ J.space (m + n) → x₂ ∈ J.space (m + n) →
      J.term m ⟨x₁ + x₂, h12⟩ ∈ grIdeal J I₁ ⊔ grIdeal J I₂ := by
    intro n
    induction n with
    | zero =>
      intro m x₁ x₂ hx₁ hx₂ h12 h1W h2W
      simp only [Nat.cast_zero, add_zero] at h1W h2W
      have hterm : J.term m ⟨x₁ + x₂, h12⟩ = J.term m ⟨x₁, h1W⟩ + J.term m ⟨x₂, h2W⟩ :=
        map_add (J.term m) ⟨x₁, h1W⟩ ⟨x₂, h2W⟩
      rw [hterm]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (leading_mem_grIdeal h1W hx₁))
        (Ideal.mem_sup_right (leading_mem_grIdeal h2W hx₂))
    | succ n ih =>
      intro m x₁ x₂ hx₁ hx₂ h12 h1W h2W
      let k : ℤ := m + (n + 1 : ℕ)
      have h12_prev : x₁ + x₂ ∈ J.space (k - 1) := J.mono (by omega) h12
      have h12_k : x₁ + x₂ ∈ J.space k := J.mono (by omega) h12
      have hsum0 : J.term k ⟨x₁, h1W⟩ + J.term k ⟨x₂, h2W⟩ = 0 := by
        have h1 : J.term k ⟨x₁, h1W⟩ + J.term k ⟨x₂, h2W⟩ = J.term k ⟨x₁ + x₂, h12_k⟩ :=
          (map_add (J.term k) ⟨x₁, h1W⟩ ⟨x₂, h2W⟩).symm
        rw [h1]
        exact (J.term_zero_iff ⟨x₁ + x₂, h12_k⟩).mpr h12_prev
      have hz_mem : J.term k ⟨x₁, h1W⟩ ∈ grIdeal J (I₁ ⊓ I₂) := by
        rw [hinf]
        refine ⟨leading_mem_grIdeal h1W hx₁, ?_⟩
        have heq : J.term k ⟨x₁, h1W⟩ = -(J.term k ⟨x₂, h2W⟩) := eq_neg_of_add_eq_zero_left hsum0
        rw [heq]
        exact Submodule.neg_mem _ (leading_mem_grIdeal h2W hx₂)
      obtain ⟨y, hyW, hy12, hym⟩ := hz_mem k
      rw [Increasing.component_term] at hym
      have hx1'_prev : x₁ - y ∈ J.space (m + n) := by
        have h1 : x₁ - y ∈ J.space (k - 1) := (J.term_eq_iff ⟨x₁, h1W⟩ ⟨y, hyW⟩).mp hym.symm
        exact J.mono (by omega) h1
      have hx2'_prev : x₂ + y ∈ J.space (m + n) := by
        have h1 : x₂ + y ∈ J.space (k - 1) := by
          apply (J.term_zero_iff ⟨x₂ + y, Submodule.add_mem _ h2W hyW⟩).mp
          have h2 : J.term k ⟨x₂ + y, Submodule.add_mem _ h2W hyW⟩ =
              J.term k ⟨x₂, h2W⟩ + J.term k ⟨y, hyW⟩ :=
            map_add (J.term k) ⟨x₂, h2W⟩ ⟨y, hyW⟩
          rw [h2, hym, add_comm, hsum0]
        exact J.mono (by omega) h1
      have hadd_eq : (x₁ - y) + (x₂ + y) = x₁ + x₂ := by abel
      have h12' : (x₁ - y) + (x₂ + y) ∈ J.space m := hadd_eq.symm ▸ h12
      have hres := ih m (x₁ - y) (x₂ + y) (I₁.sub_mem hx₁ hy12.1) (I₂.add_mem hx₂ hy12.2)
        h12' hx1'_prev hx2'_prev
      simpa only [hadd_eq] using hres
  intro z hz
  obtain ⟨r, rfl⟩ := J.proj_surjective z
  have hcomp_in : ∀ m : ℤ, J.component m (J.proj r) ∈ grIdeal J I₁ ⊔ grIdeal J I₂ := by
    intro m
    obtain ⟨x, hxW, hx12, hxm⟩ := hz m
    rw [← hxm]
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx12
    obtain ⟨m₁, hm₁⟩ := J.exhaustive x₁
    obtain ⟨m₂, hm₂⟩ := J.exhaustive x₂
    let N : ℕ := (max (max m₁ m₂) m - m).toNat
    have hle₁ : m₁ ≤ m + N := by omega
    have hle₂ : m₂ ≤ m + N := by omega
    exact hstep N m x₁ x₂ hx₁ hx₂ hxW (J.mono hle₁ hm₁) (J.mono hle₂ hm₂)
  have hsum : J.proj r = ∑ m ∈ r.val.coeff.support, J.component m (J.proj r) := by
    apply J.component_ext
    intro k
    rw [map_sum]
    have hcomp_idem : ∀ m : ℤ, J.component k (J.component m (J.proj r)) =
        if k = m then J.component k (J.proj r) else 0 := by
      intro m
      change J.component k (J.term m (J.toIndexedAlgebra.component m r)) = _
      by_cases hkm : k = m
      · subst hkm; rw [Increasing.component_term, ite_eq_left rfl]; rfl
      · rw [Increasing.component_other _ hkm, ite_eq_right hkm]
    simp_rw [hcomp_idem]
    by_cases hk : k ∈ r.val.coeff.support
    · rw [Finset.sum_eq_single k]
      · rw [ite_eq_left rfl]
      · intro m _ hmk; rw [ite_eq_right (Ne.symm hmk)]
      · intro hna; exact (hna hk).elim
    · rw [Finset.sum_eq_zero (fun m hm => ite_eq_right (fun (h : k = m) => hk (h ▸ hm)))]
      change J.term k (J.toIndexedAlgebra.component k r) = 0
      have h0 : J.toIndexedAlgebra.component k r = 0 := by
        apply Subtype.ext
        exact Finsupp.notMem_support_iff.mp hk
      rw [h0, map_zero]
  rw [hsum]
  exact Ideal.sum_mem _ fun m _ => hcomp_in m

/-- Quotient height filtration on `B_V ⧸ I` induced by `J : Increasing K B_V`. -/
def quotientHeightFiltration (J : Increasing K B_V) (I : Ideal B_V) :
    Increasing K (B_V ⧸ I) where
  space m := (J.space m).map (Ideal.Quotient.mkₐ K I).toLinearMap
  one := ⟨1, J.one, map_one (Ideal.Quotient.mkₐ K I)⟩
  mul := by
    rintro m n _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, J.mul hx hy, map_mul (Ideal.Quotient.mkₐ K I) x y⟩
  mono := fun _ _ h => Submodule.map_mono (J.mono h)
  exhaustive := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I q
    obtain ⟨m, hm⟩ := J.exhaustive x
    exact ⟨m, x, hm, rfl⟩

/-- Canonical surjective graded algebra map `gr_W(B_V) →ₐ[K] gr_W(B_V ⧸ I)`. -/
def quotientGrMap (J : Increasing K B_V) (I : Ideal B_V) :
    J.Gr →ₐ[K] (quotientHeightFiltration J I).Gr :=
  mapGr J (quotientHeightFiltration J I) (Ideal.Quotient.mkₐ K I) (fun _ x hx => ⟨x, hx, rfl⟩)

theorem quotientGrMap_term (J : Increasing K B_V) (I : Ideal B_V) (m : ℤ) (x : J.space m) :
    quotientGrMap J I (J.term m x) =
      (quotientHeightFiltration J I).term m ⟨Ideal.Quotient.mkₐ K I x.val, ⟨x.val, x.property, rfl⟩⟩ :=
  mapGr_term J (quotientHeightFiltration J I) (Ideal.Quotient.mkₐ K I) (fun _ x hx => ⟨x, hx, rfl⟩) m x

theorem quotientGrMap_component (J : Increasing K B_V) (I : Ideal B_V) (m : ℤ) (z : J.Gr) :
    (quotientHeightFiltration J I).component m (quotientGrMap J I z) =
      quotientGrMap J I (J.component m z) := by
  induction z using J.induction with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | hom n x =>
    rw [quotientGrMap_term]
    by_cases hmn : m = n
    · subst hmn; rw [Increasing.component_term, Increasing.component_term, quotientGrMap_term]
    · rw [Increasing.component_other _ hmn, Increasing.component_other _ hmn, map_zero]

/-- **Kernel and surjectivity of `gr_W(B_V) →ₐ[K] gr_W(B_V ⧸ I)`**:
`quotientGrMap J I` is surjective with exact kernel `grIdeal J I`. -/
theorem quotientGrMap_ker_and_surj (J : Increasing K B_V) (I : Ideal B_V) :
    (∀ z : J.Gr, quotientGrMap J I z = 0 ↔ z ∈ grIdeal J I) ∧
    Function.Surjective (quotientGrMap J I) := by
  let Q := quotientHeightFiltration J I
  let mkI : B_V →ₐ[K] B_V ⧸ I := Ideal.Quotient.mkₐ K I
  constructor
  · intro z
    constructor
    · intro hz m
      obtain ⟨x, hx⟩ := J.component_mem m z
      have h0 : Q.term m ⟨mkI x.val, ⟨x.val, x.property, rfl⟩⟩ = 0 := by
        rw [← quotientGrMap_term, hx, ← quotientGrMap_component, hz, map_zero]
      obtain ⟨y, hyW, hy_eq⟩ := (Q.term_zero_iff _).mp h0
      have hxyI : x.val - y ∈ I := by
        have hq : mkI (x.val - y) = 0 := by
          rw [map_sub, show mkI y = mkI x.val from hy_eq, sub_self]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hq
      refine ⟨x.val - y, Submodule.sub_mem _ x.property (J.mono (by omega) hyW), hxyI, ?_⟩
      rw [← hx]
      apply (J.term_eq_iff _ _).mpr
      change (x.val - y) - x.val ∈ J.space (m - 1)
      have heq : (x.val - y) - x.val = -y := by abel
      rw [heq]; exact Submodule.neg_mem _ hyW
    · intro hz
      apply Q.component_ext
      intro m
      rw [map_zero, quotientGrMap_component]
      obtain ⟨x, hxW, hxI, hxm⟩ := hz m
      rw [← hxm, quotientGrMap_term]
      have hmk0 : mkI x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxI
      have hsub0 : (⟨mkI x, ⟨x, hxW, rfl⟩⟩ : Q.space m) = 0 := Subtype.ext hmk0
      rw [hsub0, map_zero]
  · intro y
    induction y using Q.induction with
    | zero => exact ⟨0, map_zero _⟩
    | add y₁ y₂ hy₁ hy₂ =>
      obtain ⟨a₁, rfl⟩ := hy₁; obtain ⟨a₂, rfl⟩ := hy₂
      exact ⟨a₁ + a₂, map_add _ _ _⟩
    | hom m q =>
      obtain ⟨x, hxW, hxq⟩ := q.property
      refine ⟨J.term m ⟨x, hxW⟩, ?_⟩
      rw [quotientGrMap_term]
      congr 1; exact Subtype.ext hxq

/-- **Finiteness of opposition-stable faces (`cor:faces`, L1873)**:
there are at most `2 ^ (simpleRoots d.roots).card` opposition-stable subsets `J`. -/
theorem finite_oppositionStable_faces (d : F.Data) :
    ({J : Finset F.P | OppositionStable d J}).Finite := by
  refine ((simpleRoots d.roots).powerset.finite_toSet).subset ?_
  intro J hJ
  exact Finset.mem_powerset.mpr hJ.1

/-- **Coordinate-ring inclusion from invariant-ideal inclusion (`cor:faces`, L1872)**:
if `k[V]^2 ⊆ A_V ⊆ k[V]` and `I₁, I₂` are radical ideals of `k[V]` whose contractions to `A_V`
satisfy `I₂ ∩ A_V ≤ I₁ ∩ A_V`, then `I₂ ≤ I₁`. -/
theorem radical_ideal_le_of_squares {A_V R_V : Type} [CommRing A_V] [Algebra K A_V]
    [CommRing R_V] [Algebra K R_V] (ι : A_V →ₐ[K] R_V)
    (hsq : ∀ b : R_V, ∃ a : A_V, ι a = b ^ 2)
    {I₁ I₂ : Ideal R_V} (hI₁ : I₁.IsRadical)
    (hcomap : I₂.comap ι.toRingHom ≤ I₁.comap ι.toRingHom) : I₂ ≤ I₁ := by
  intro b hb
  obtain ⟨a, ha⟩ := hsq b
  have ha₂ : a ∈ I₂.comap ι.toRingHom := by
    change ι a ∈ I₂
    rw [ha, sq]; exact I₂.mul_mem_left b hb
  have ha₁ : ι a ∈ I₁ := hcomap ha₂
  rw [ha] at ha₁
  exact hI₁ ⟨2, ha₁⟩

end GrIdealGeneral

section AlgebraicFaces

variable [Infinite K] {X_V : G.AlgebraAction B_V}
  {X₁ : G.AlgebraAction B₁} {X₂ : G.AlgebraAction B₂}

/-- Exact Cartan characterization of `grIdeal` for `ker res` from `RestrictionResult`
(`prop:restriction` & `cor:faces`). -/
theorem grIdeal_ker_iff (uV : d.UpperIso X_V) (hV : d.HeightIso X_V)
    {B_Z : Type} [CommRing B_Z] [Algebra K B_Z] {X_Z : G.AlgebraAction B_Z}
    {res : B_V →ₐ[K] B_Z} (hres : RestrictionResult d X_V X_Z uV hV res) (z : d.GrW X_V) :
    z ∈ grIdeal (d.heightFiltration X_V) (RingHom.ker res.toRingHom) ↔
      ∀ i ∈ survivingWeights uV res, (hV.equiv z).val.coeff i = 0 := by
  have hcomp_coeff : ∀ (m : ℤ) (w : d.GrW X_V) (i : d.Λ),
      (hV.equiv ((d.heightFiltration X_V).component m w)).val.coeff i =
        if d.height i.val = m then (hV.equiv w).val.coeff i else 0 := by
    intro m w i
    induction w using (d.heightFiltration X_V).induction with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, map_add]
      change ((hV.equiv _).val + (hV.equiv _).val).coeff i = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
      split_ifs <;> simp [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    | hom n x =>
      have hx_ht : hV.equiv ((d.heightFiltration X_V).term n x) ∈ d.cartanPiece d.height n :=
        (hV.height n _).mpr ⟨x, rfl⟩
      by_cases hmn : m = n
      · subst hmn
        rw [Increasing.component_term]
        split_ifs with hi
        · rfl
        · exact hx_ht i hi
      · rw [Increasing.component_other _ hmn, map_zero]
        split_ifs with hi
        · exact (hx_ht i (by omega)).symm
        · rfl
  constructor
  · intro hz i hsurv
    obtain ⟨x, hxW, hxker, hxm⟩ := hz (d.height i.val)
    have hres_prev : res x ∈ d.W X_Z.rep (d.height i.val - 1) := by
      rw [show res x = 0 from hxker]; exact Submodule.zero_mem _
    have h0 := (hres.gr_proj (d.height i.val) x hxW).mp hres_prev i rfl hsurv
    change (hV.equiv ((d.heightFiltration X_V).term (d.height i.val) ⟨x, hxW⟩)).val.coeff i = 0 at h0
    rw [hxm, hcomp_coeff, ite_eq_left rfl] at h0
    exact h0
  · intro hz m
    have hcm : ∀ w : d.GrW X_V,
        (d.heightFiltration X_V).component m w ∈ (d.heightFiltration X_V).grade m := by
      intro w
      induction w using (d.heightFiltration X_V).induction with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | hom n y =>
        by_cases hmn : m = n
        · subst hmn; rw [Increasing.component_term]; exact ⟨y, rfl⟩
        · rw [Increasing.component_other _ hmn]; exact Submodule.zero_mem _
    obtain ⟨x, hx⟩ := hcm z
    have hres_prev : res x.val ∈ d.W X_Z.rep (m - 1) := by
      apply (hres.gr_proj m x.val x.property).mpr
      intro i hi hsurv
      change (hV.equiv ((d.heightFiltration X_V).term m x)).val.coeff i = 0
      rw [hx, hcomp_coeff, ite_eq_left hi]
      exact hz i hsurv
    rw [← hres.strict_W (m - 1)] at hres_prev
    obtain ⟨x', hx', hx'_eq⟩ := hres_prev
    refine ⟨x.val - x', Submodule.sub_mem _ x.property (d.W_mono X_V.rep (by omega) hx'), ?_, ?_⟩
    · change res (x.val - x') = 0
      rw [map_sub, show res x' = res x.val from hx'_eq, sub_self]
    · rw [← hx]
      apply ((d.heightFiltration X_V).term_eq_iff _ _).mpr
      change (x.val - x') - x.val ∈ d.W X_V.rep (m - 1)
      have heq : (x.val - x') - x.val = -x' := by abel
      rw [heq]; exact Submodule.neg_mem _ hx'

/-- **`cor:faces` (inclusion & intersection theorem, L1860–1886)**:
Given two closed invariant subsets `Z₁, Z₂` (with `res₁ : B_V → B₁`, `res₂ : B_V → B₂`,
kernels `I₁, I₂`) and their union `Z₁ ∪ Z₂` (`res₁₂ : B_V → B₁₂` with kernel `I₁ ⊓ I₂` and
surviving set `Λ(Z₁) ∪ Λ(Z₂)`), all satisfying `RestrictionResult`:
1. `I₂ ≤ I₁ ↔ survivingWeights uV res₁ ⊆ survivingWeights uV res₂`.
2. `gr_W(I₁ ⊓ I₂) = gr_W(I₁) ⊓ gr_W(I₂)` and `gr_W(I₁ ⊔ I₂) = gr_W(I₁) ⊔ gr_W(I₂)`. -/
theorem cor_faces_inclusion_and_inter [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive)
    (uV : d.UpperIso X_V) (hV : d.HeightIso X_V)
    {B₁₂ : Type} [CommRing B₁₂] [Algebra K B₁₂] {X₁₂ : G.AlgebraAction B₁₂}
    {res₁ : B_V →ₐ[K] B₁} {res₂ : B_V →ₐ[K] B₂} {res₁₂ : B_V →ₐ[K] B₁₂}
    (hres₁ : RestrictionResult d X_V X₁ uV hV res₁)
    (hres₂ : RestrictionResult d X_V X₂ uV hV res₂)
    (hres₁₂ : RestrictionResult d X_V X₁₂ uV hV res₁₂)
    (hker₁₂ : RingHom.ker res₁₂.toRingHom =
      RingHom.ker res₁.toRingHom ⊓ RingHom.ker res₂.toRingHom)
    (hsurv₁₂ : survivingWeights uV res₁₂ =
      survivingWeights uV res₁ ∪ survivingWeights uV res₂) :
    let I₁ := RingHom.ker res₁.toRingHom
    let I₂ := RingHom.ker res₂.toRingHom
    (I₂ ≤ I₁ ↔ survivingWeights uV res₁ ⊆ survivingWeights uV res₂) ∧
    grIdeal (d.heightFiltration X_V) (I₁ ⊓ I₂) =
      grIdeal (d.heightFiltration X_V) I₁ ⊓ grIdeal (d.heightFiltration X_V) I₂ ∧
    grIdeal (d.heightFiltration X_V) (I₁ ⊔ I₂) =
      grIdeal (d.heightFiltration X_V) I₁ ⊔ grIdeal (d.heightFiltration X_V) I₂ := by
  let I₁ := RingHom.ker res₁.toRingHom
  let I₂ := RingHom.ker res₂.toRingHom
  have hWV_neg1 : (d.heightFiltration X_V).space (-1) = ⊥ := by
    let := red.domain
    obtain ⟨rank, hr⟩ := root_structure K G red F d
    let ord := rank.ordinary red hr
    obtain ⟨upV, _⟩ := (ord.parameters.contracts ord.positive).rational X_V.rep
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hne
    have hbot : d.W X_V.rep (-1) ≠ ⊥ := fun h => hne ((Submodule.mem_bot K).mp (h ▸ hx))
    let s := d.split X_V.rep
    obtain ⟨j, y, hy, hyne, hj⟩ := s.highest upV (s.level_stable (-1)) (m := -1)
      (fun _ h => s.bound h) hbot
    have hle := d.W_weight X_V.rep hy hj.1 hyne
    let y_up : X_V.upperFixed F := ⟨y, fun u hu => (X_V.act_rep u y).symm.trans (hj.2 u hu)⟩
    have hjΛ := upperFixed_weight_mem_Λ uV (x := y_up) hj.1 hyne
    have hnn : 0 ≤ d.height j := d.height_nonneg ⟨j, hjΛ⟩
    omega
  have hgr_inf : grIdeal (d.heightFiltration X_V) (I₁ ⊓ I₂) =
      grIdeal (d.heightFiltration X_V) I₁ ⊓ grIdeal (d.heightFiltration X_V) I₂ := by
    ext z
    rw [← hker₁₂, grIdeal_ker_iff uV hV hres₁₂, Ideal.mem_inf,
      grIdeal_ker_iff uV hV hres₁, grIdeal_ker_iff uV hV hres₂, hsurv₁₂]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨h₁, h₂⟩ i (hi | hi)
      · exact h₁ i hi
      · exact h₂ i hi
  have hgr_sup : grIdeal (d.heightFiltration X_V) (I₁ ⊔ I₂) =
      grIdeal (d.heightFiltration X_V) I₁ ⊔ grIdeal (d.heightFiltration X_V) I₂ :=
    grIdeal_sup_of_grIdeal_inf hgr_inf
  have hincl : I₂ ≤ I₁ ↔ survivingWeights uV res₁ ⊆ survivingWeights uV res₂ := by
    constructor
    · intro hle lam hlam hzero
      exact hlam (hle hzero)
    · intro hsub
      have hgr_eq : grIdeal (d.heightFiltration X_V) (I₁ ⊓ I₂) =
          grIdeal (d.heightFiltration X_V) I₂ := by
        rw [hgr_inf]
        apply inf_eq_right.mpr
        intro z hz
        rw [grIdeal_ker_iff uV hV hres₁]
        rw [grIdeal_ker_iff uV hV hres₂] at hz
        exact fun i hi => hz i (hsub hi)
      have heq := ideal_eq_of_le_of_grIdeal_eq hWV_neg1 inf_le_right hgr_eq
      exact heq ▸ inf_le_left
  exact ⟨hincl, hgr_inf, hgr_sup⟩

/-- **Primality and face-Cartan transfer for `I₁ + I₂` (`cor:faces`, L1882–1886)**:
if `gr_W(I₁ ⊔ I₂) = gr_W(I₁) ⊔ gr_W(I₂)` and `Λ(Z₁) = face d J₁`, `Λ(Z₂) = face d J₂` for
opposition-stable `J₁, J₂`, then `B_V ⧸ (I₁ ⊔ I₂)` admits `Transfer.Height` with
`cartanFace d (J₁ ∪ J₂)`, so `I₁ ⊔ I₂` is **prime** and `B_V ⧸ (I₁ ⊔ I₂)` is a normal,
Gorenstein, strongly `F`-regular finite-type domain of Krull dimension `D_J d (J₁ ∪ J₂)`. -/
theorem cor_faces_sup_prime [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive)
    (uV : d.UpperIso X_V) (hV : d.HeightIso X_V)
    {res₁ : B_V →ₐ[K] B₁} {res₂ : B_V →ₐ[K] B₂}
    (hres₁ : RestrictionResult d X_V X₁ uV hV res₁)
    (hres₂ : RestrictionResult d X_V X₂ uV hV res₂)
    (hgr_sup : grIdeal (d.heightFiltration X_V)
        (RingHom.ker res₁.toRingHom ⊔ RingHom.ker res₂.toRingHom) =
      grIdeal (d.heightFiltration X_V) (RingHom.ker res₁.toRingHom) ⊔
        grIdeal (d.heightFiltration X_V) (RingHom.ker res₂.toRingHom))
    {J₁ J₂ : Finset F.P} (hJ₁ : OppositionStable d J₁) (hJ₂ : OppositionStable d J₂)
    (hface₁ : ∀ lam : d.Λ, lam ∈ survivingWeights uV res₁ ↔ lam.val ∈ face d J₁)
    (hface₂ : ∀ lam : d.Λ, lam ∈ survivingWeights uV res₂ ↔ lam.val ∈ face d J₂) :
    let I₁₂ := RingHom.ker res₁.toRingHom ⊔ RingHom.ker res₂.toRingHom
    OppositionStable d (J₁ ∪ J₂) ∧
    I₁₂.IsPrime ∧
    IsDomain (B_V ⧸ I₁₂) ∧
    Algebra.FiniteType K (B_V ⧸ I₁₂) ∧
    IsIntegrallyClosed (B_V ⧸ I₁₂) ∧
    Gorenstein (B_V ⧸ I₁₂) ∧
    StronglyFRegular (B_V ⧸ I₁₂) ∧
    ringKrullDim (B_V ⧸ I₁₂) = ↑(D_J d (J₁ ∪ J₂)) := by
  let I₁ := RingHom.ker res₁.toRingHom
  let I₂ := RingHom.ker res₂.toRingHom
  let I₁₂ := I₁ ⊔ I₂
  have ⟨hJ₁₂_opp, hface_inter⟩ := face_inter hJ₁ hJ₂
  have hJ₁₂_root : J₁ ∪ J₂ ⊆ d.roots := hJ₁₂_opp.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  have hJ₂_root : J₂ ⊆ d.roots := hJ₂.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  have hgr_ker_proj : ∀ z : d.GrW X_V,
      z ∈ grIdeal (d.heightFiltration X_V) I₁₂ ↔
        faceProj d (J₁ ∪ J₂) hJ₁₂_root (hV.equiv z) = 0 := by
    intro z
    have hkerp : faceProj d (J₁ ∪ J₂) hJ₁₂_root (hV.equiv z) = 0 ↔
        ∀ i : d.Λ, i.val ∈ face d (J₁ ∪ J₂) → (hV.equiv z).val.coeff i = 0 := by
      have h1 := mem_ker_faceProj d (J₁ ∪ J₂) hJ₁₂_root (hV.equiv z)
      rw [RingHom.mem_ker] at h1
      exact h1.trans ⟨fun h i hi => h ⟨i.val, hi⟩, fun h i => h (faceToΛ d (J₁ ∪ J₂) i) i.property⟩
    rw [hgr_sup, hkerp]
    constructor
    · intro hz i hi
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      rw [grIdeal_ker_iff uV hV hres₁] at hz₁
      rw [grIdeal_ker_iff uV hV hres₂] at hz₂
      have hi12 : i.val ∈ face d J₁ ⊓ face d J₂ := hface_inter ▸ hi
      rw [map_add]
      change ((hV.equiv z₁).val + (hV.equiv z₂).val).coeff i = 0
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        hz₁ i ((hface₁ i).mpr hi12.1), hz₂ i ((hface₂ i).mpr hi12.2), add_zero]
    · intro hz
      let c := hV.equiv z
      let c₁ : d.Cartan := faceIncl d J₂ (faceProj d J₂ hJ₂_root c)
      let c₂ : d.Cartan := c - c₁
      have hc₁_mem : hV.equiv.symm c₁ ∈ grIdeal (d.heightFiltration X_V) I₁ := by
        rw [grIdeal_ker_iff uV hV hres₁, AlgEquiv.apply_symm_apply]
        intro i hi
        have hi₁ : i.val ∈ face d J₁ := (hface₁ i).mp hi
        by_cases hi₂ : i.val ∈ face d J₂
        · have hi12 : i.val ∈ face d (J₁ ∪ J₂) := hface_inter.symm ▸ ⟨hi₁, hi₂⟩
          have heq_i : faceToΛ d J₂ ⟨i.val, hi₂⟩ = i := Subtype.ext rfl
          have h1 := faceIncl_coeff_mem d J₂ (faceProj d J₂ hJ₂_root c) ⟨i.val, hi₂⟩
          have h2 := faceProj_coeff d J₂ hJ₂_root c ⟨i.val, hi₂⟩
          rw [heq_i] at h1 h2
          exact (h1.trans h2).trans (hz i hi12)
        · exact (faceIncl_coeff d J₂ (faceProj d J₂ hJ₂_root c) i).trans (dite_eq_right hi₂)
      have hc₂_mem : hV.equiv.symm c₂ ∈ grIdeal (d.heightFiltration X_V) I₂ := by
        rw [grIdeal_ker_iff uV hV hres₂, AlgEquiv.apply_symm_apply]
        intro i hi
        have hi₂ : i.val ∈ face d J₂ := (hface₂ i).mp hi
        have heq_i : faceToΛ d J₂ ⟨i.val, hi₂⟩ = i := Subtype.ext rfl
        change (c.val - c₁.val).coeff i = 0
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
        have h1 := faceIncl_coeff_mem d J₂ (faceProj d J₂ hJ₂_root c) ⟨i.val, hi₂⟩
        have h2 := faceProj_coeff d J₂ hJ₂_root c ⟨i.val, hi₂⟩
        rw [heq_i] at h1 h2
        change c.val.coeff i - (faceIncl d J₂ (faceProj d J₂ hJ₂_root c)).val.coeff i = 0
        rw [h1.trans h2, sub_self]
      have hsum : z = hV.equiv.symm c₁ + hV.equiv.symm c₂ := by
        apply hV.equiv.injective
        rw [map_add, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        change c = c₁ + (c - c₁); abel
      rw [hsum]
      exact Submodule.add_mem_sup hc₁_mem hc₂_mem
  let Q := quotientHeightFiltration (d.heightFiltration X_V) I₁₂
  let qMap := quotientGrMap (d.heightFiltration X_V) I₁₂
  obtain ⟨hqKer, hqSurj⟩ := quotientGrMap_ker_and_surj (d.heightFiltration X_V) I₁₂
  let φ_Q : cartanFace d (J₁ ∪ J₂) →ₐ[K] Q.Gr :=
    qMap.comp (hV.equiv.symm.toAlgHom.comp (faceIncl d (J₁ ∪ J₂)))
  have hφ_inj : Function.Injective φ_Q := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : hV.equiv.symm (faceIncl d (J₁ ∪ J₂) a) ∈ grIdeal (d.heightFiltration X_V) I₁₂ :=
      (hqKer _).mp ha
    rw [hgr_ker_proj, AlgEquiv.apply_symm_apply, faceProj_faceIncl] at hmem
    exact hmem
  have hφ_surj : Function.Surjective φ_Q := by
    intro q
    obtain ⟨z, rfl⟩ := hqSurj q
    let a := faceProj d (J₁ ∪ J₂) hJ₁₂_root (hV.equiv z)
    refine ⟨a, ?_⟩
    apply sub_eq_zero.mp
    change qMap (hV.equiv.symm (faceIncl d (J₁ ∪ J₂) a)) - qMap z = 0
    rw [← map_sub, hqKer, hgr_ker_proj, map_sub, AlgEquiv.apply_symm_apply, map_sub, faceProj_faceIncl, sub_self]
  let equiv_Q : cartanFace d (J₁ ∪ J₂) ≃ₐ[K] Q.Gr :=
    AlgEquiv.ofBijective φ_Q ⟨hφ_inj, hφ_surj⟩
  have hWV_neg1 : d.W X_V.rep (-1) = ⊥ := by
    let := red.domain
    obtain ⟨rank, hr⟩ := root_structure K G red F d
    let ord := rank.ordinary red hr
    obtain ⟨upV, _⟩ := (ord.parameters.contracts ord.positive).rational X_V.rep
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hne
    have hbot : d.W X_V.rep (-1) ≠ ⊥ := fun h => hne ((Submodule.mem_bot K).mp (h ▸ hx))
    let s := d.split X_V.rep
    obtain ⟨j, y, hy, hyne, hj⟩ := s.highest upV (s.level_stable (-1)) (m := -1)
      (fun _ h => s.bound h) hbot
    have hle := d.W_weight X_V.rep hy hj.1 hyne
    let y_up : X_V.upperFixed F := ⟨y, fun u hu => (X_V.act_rep u y).symm.trans (hj.2 u hu)⟩
    have hjΛ := upperFixed_weight_mem_Λ uV (x := y_up) hj.1 hyne
    have hnn : 0 ≤ d.height j := d.height_nonneg ⟨j, hjΛ⟩
    omega
  have hQ_bot : Q.space (-1) = ⊥ := by
    change (d.W X_V.rep (-1)).map _ = ⊥
    rw [hWV_neg1, Submodule.map_bot]
  have hequiv_grade_mp : ∀ (m : ℤ) (a : cartanFace d (J₁ ∪ J₂)),
      faceHeightPart d (J₁ ∪ J₂) m a → equiv_Q a ∈ Q.grade m := by
    intro m a ha
    have ha_c : faceIncl d (J₁ ∪ J₂) a ∈ d.cartanPiece d.height m :=
      (faceIncl_height d (J₁ ∪ J₂) m a).mpr ha
    have hz : hV.equiv.symm (faceIncl d (J₁ ∪ J₂) a) ∈ (d.heightFiltration X_V).grade m := by
      rw [← hV.height m]; simpa using ha_c
    obtain ⟨x, hx⟩ := hz
    refine ⟨⟨Ideal.Quotient.mkₐ K I₁₂ x.val, ⟨x.val, x.property, rfl⟩⟩, ?_⟩
    change Q.term m _ = qMap (hV.equiv.symm (faceIncl d (J₁ ∪ J₂) a))
    rw [← hx, quotientGrMap_term]
  let E : Transfer.Height K Q (faceHeightPart d (J₁ ∪ J₂)) :=
    { equiv := equiv_Q
      bottom := hQ_bot
      grade := fun m a => by
        constructor
        · exact hequiv_grade_mp m a
        · intro hm
          obtain ⟨y, hy⟩ := hm
          have hcomp : ∀ k ≠ m, (faceHeightGrading d (J₁ ∪ J₂)).proj k a = 0 := by
            intro k hkm
            apply equiv_Q.injective
            rw [map_zero]
            obtain ⟨S, hS⟩ := (faceHeightGrading d (J₁ ∪ J₂)).decompose a
            have hc : Q.component k (equiv_Q a) = equiv_Q ((faceHeightGrading d (J₁ ∪ J₂)).proj k a) := by
              conv_lhs => rw [← hS, map_sum, map_sum]
              by_cases hkS : k ∈ S
              · rw [Finset.sum_eq_single k]
                · obtain ⟨w, hw⟩ := hequiv_grade_mp k _ ((faceHeightGrading d (J₁ ∪ J₂)).homogeneous k a)
                  rw [← hw, Increasing.component_term]
                · intro n _ hnk
                  obtain ⟨w, hw⟩ := hequiv_grade_mp n _ ((faceHeightGrading d (J₁ ∪ J₂)).homogeneous n a)
                  rw [← hw, Increasing.component_other _ hnk.symm]
                · intro h; exact (h hkS).elim
              · rw [Finset.sum_eq_zero]
                · have h0 : (faceHeightGrading d (J₁ ∪ J₂)).proj k a = 0 := by
                    have h1 := congrArg ((faceHeightGrading d (J₁ ∪ J₂)).proj k) hS
                    rw [map_sum] at h1; rw [← h1]
                    exact Finset.sum_eq_zero fun n hn =>
                      ((faceHeightGrading d (J₁ ∪ J₂)).on_pure
                        ((faceHeightGrading d (J₁ ∪ J₂)).homogeneous n a) k).trans
                        (ite_eq_right (fun (h : k = n) => hkS (h ▸ hn)))
                  rw [h0, map_zero]
                · intro n hn
                  obtain ⟨w, hw⟩ := hequiv_grade_mp n _ ((faceHeightGrading d (J₁ ∪ J₂)).homogeneous n a)
                  rw [← hw, Increasing.component_other _ (fun (h : k = n) => hkS (h ▸ hn))]
            rw [← hc, ← hy, Increasing.component_other _ hkm]
          obtain ⟨S, hS⟩ := (faceHeightGrading d (J₁ ∪ J₂)).decompose a
          have ha_eq : a = (faceHeightGrading d (J₁ ∪ J₂)).proj m a := by
            conv_lhs => rw [← hS]
            by_cases hmS : m ∈ S
            · rw [Finset.sum_eq_single m]
              · intro k _ hkm; exact hcomp k hkm
              · intro h; exact (h hmS).elim
            · rw [Finset.sum_eq_zero fun k hk => hcomp k (fun h => hmS (h ▸ hk))]
              symm
              have h1 := congrArg ((faceHeightGrading d (J₁ ∪ J₂)).proj m) hS
              rw [map_sum] at h1; rw [← h1]
              exact Finset.sum_eq_zero fun k hk =>
                ((faceHeightGrading d (J₁ ∪ J₂)).on_pure
                  ((faceHeightGrading d (J₁ ∪ J₂)).homogeneous k a) m).trans
                  (ite_eq_right (fun (h : m = k) => hmS (h ▸ hk)))
          rw [ha_eq]
          exact (faceHeightGrading d (J₁ ∪ J₂)).homogeneous m a }
  have hdom : IsDomain (B_V ⧸ I₁₂) := filtered_face_domain d (J₁ ∪ J₂) red E
  have hprime : I₁₂.IsPrime := (Ideal.Quotient.isDomain_iff_prime I₁₂).mp hdom
  exact ⟨hJ₁₂_opp, hprime, hdom,
    filtered_face_finiteType d (J₁ ∪ J₂) red hJ₁₂_root E,
    filtered_face_normal d (J₁ ∪ J₂) red hJ₁₂_opp E,
    filtered_face_gorenstein d (J₁ ∪ J₂) red hJ₁₂_opp E,
    filtered_face_stronglyFRegular d (J₁ ∪ J₂) red hJ₁₂_opp E,
    filtered_face_dim d (J₁ ∪ J₂) red hJ₁₂_opp E⟩

/-- **Boundary codimension `≥ 2` (`cor:faces`, L1874–1876)**:
any strict inclusion of opposition-stable faces `face d J₂ < face d J₁` drops `D_J` by at least `2`. -/
theorem boundary_codim_ge_two [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) {J₁ J₂ : Finset F.P}
    (h₁ : OppositionStable d J₁) (h₂ : OppositionStable d J₂)
    (hstrict : face d J₂ < face d J₁) :
    D_J d J₂ + 2 ≤ D_J d J₁ := by
  obtain ⟨hsupp, hnod, hexp, _⟩ := reductive_root_hypotheses d red
  have hopp : d.Opposes := hsupp.opposes hexp
  have hsub : J₁ ⊆ J₂ := by
    intro α hα₁
    by_contra hα₂
    have hδ₂ := deltaFace_mem_face hsupp hnod hopp h₂
    have hδ₁ : deltaFace d J₂ ∈ face d J₁ := hstrict.le hδ₂.1
    have h0 := (mem_face.mp hδ₁).2 α hα₁
    have hge2 := hδ₂.2 α (Finset.mem_sdiff.mpr ⟨h₁.1 hα₁, hα₂⟩)
    omega
  have hne : J₁ ≠ J₂ := fun h => hstrict.ne (by rw [h])
  exact (reductive_face_codim_two_drop d red h₁ h₂ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)).2.2

end AlgebraicFaces

end Faces

/-! ## Section 3: `prop:representatives` & `eq:orbit` — Open Representatives, `T_J`, and Orbit Saturation -/

section Representatives

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

section WeylFaceInvolution

variable [Infinite K] {J : Finset F.P}

/-- The Weyl involution `w = w₀ w_J` attached to an opposition-stable subset `J`
(`prop:representatives`, L1953). -/
def wOppFace (h : d.RootSupport) (hJ : OppositionStable d J) : F.P ≃ₗ[ℤ] F.P :=
  (FaceData.w_J h hJ.1).trans d.w₀

theorem wOppFace_apply (h : d.RootSupport) (hJ : OppositionStable d J) (x : F.P) :
    wOppFace h hJ x = d.w₀ (FaceData.w_J h hJ.1 x) := rfl

theorem wOppFace_comm (h : d.RootSupport) (o : d.Opposes) (wrep : d.Representative)
    (hJ : OppositionStable d J) (x : F.P) :
    wOppFace h hJ x = FaceData.w_J h hJ.1 (d.w₀ x) :=
  (FaceData.w_J_comm_w₀ h o wrep hJ x).symm

theorem wOppFace_involutive (h : d.RootSupport) (o : d.Opposes) (wrep : d.Representative)
    (hJ : OppositionStable d J) : Function.Involutive (wOppFace h hJ) := by
  intro x
  rw [wOppFace_apply, wOppFace_comm h o wrep hJ, FaceData.w_J_involutive, wrep.involutive]

theorem wOppFace_mem_reflections (h : d.RootSupport) (hex : d.Expansion)
    (hJ : OppositionStable d J) :
    (wOppFace h hJ).toLinearMap ∈ d.reflections := by
  have hw₀_eq : d.w₀.toLinearMap = d.cascadeAction := by
    apply LinearMap.ext; intro x
    have h1 := hex x; have h2 := d.cascadeAction_apply x
    change d.w₀ x = d.cascadeAction x
    have : x - d.w₀ x = x - d.cascadeAction x := by rw [h1, h2, sub_sub_cancel]
    exact sub_right_inj.mp this
  have hw₀_mem : d.w₀.toLinearMap ∈ d.reflections := by
    rw [hw₀_eq]; unfold Data.cascadeAction Data.actionList
    refine Submonoid.list_prod_mem _ fun f hf => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact d.reflection_mem _ (d.recursion.subset a.property)
  have hcomp : (wOppFace h hJ).toLinearMap = d.w₀.toLinearMap * (FaceData.w_J h hJ.1).toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [hcomp]
  exact d.reflections.mul_mem hw₀_mem (FaceData.w_J_mem_reflections h hJ.1)

/-- `w = w₀ w_J` is a `WeylInvolution` for every opposition-stable `J`. -/
theorem wOppFace_weylInvolution (h : d.RootSupport) (o : d.Opposes) (hex : d.Expansion)
    (wrep : d.Representative) (hJ : OppositionStable d J) :
    WeylInvolution d (wOppFace h hJ) :=
  WeylInvolution.of_reflections h.signed (wOppFace_involutive h o wrep hJ)
    (wOppFace_mem_reflections h hex hJ)

/-- When `w = w₀ w_J` fixes `J` pointwise, it fixes `subsystem d J` pointwise. -/
theorem wOppFace_fix_subsystem (h : d.RootSupport) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) {α : F.P} (hα : α ∈ subsystem d J) :
    wOppFace h hJ α = α := by
  suffices ∀ x, x ∈ AddSubmonoid.closure (J : Set F.P) → wOppFace h hJ x = x from
    this α (mem_subsystem.mp hα).2
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem a ha => exact hwJ a ha
  | zero => exact map_zero _
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy]

/-- For any opposition-stable `J`, `w = w₀ w_J` sends every root in `d.roots \ subsystem d J`
to the negative of a root in `d.roots \ subsystem d J`. -/
theorem wOppFace_neg_outside (h : d.RootSupport) (o : d.Opposes) (wrep : d.Representative)
    (hJ : OppositionStable d J)
    {α : F.P} (hα : α ∈ d.roots \ subsystem d J) :
    -(wOppFace h hJ α) ∈ d.roots \ subsystem d J := by
  have hperm := FaceData.w_J_perm_outside h hJ.1 hα
  have hpos : -(wOppFace h hJ α) ∈ d.roots := by
    rw [wOppFace_apply]
    exact o _ (Finset.mem_sdiff.mp hperm).1
  refine Finset.mem_sdiff.mpr ⟨hpos, fun hsub => ?_⟩
  have hback := subsystem_opp_stable o hJ hsub
  rw [wOppFace_apply, map_neg, wrep.involutive, neg_neg] at hback
  exact (Finset.mem_sdiff.mp hperm).2 hback

/-- Under `hwJ`, the positive roots fixed by `w = w₀ w_J` are precisely `subsystem d J`. -/
theorem wOppFace_pos_fixedRoots (h : d.RootSupport) (o : d.Opposes) (wrep : d.Representative)
    (hJ : OppositionStable d J) (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    d.roots.filter (fun α => wOppFace h hJ α = α) = subsystem d J := by
  ext α
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hαr, hfix⟩
    by_contra hnot
    have hneg := wOppFace_neg_outside h o wrep hJ (Finset.mem_sdiff.mpr ⟨hαr, hnot⟩)
    rw [hfix] at hneg
    exact h.signed.asymmetric hαr (Finset.mem_sdiff.mp hneg).1
  · intro hsub
    exact ⟨subsystem_subset d J hsub, wOppFace_fix_subsystem h hJ hwJ hsub⟩

/-- Under `hwJ`, the fixed root system `Ψ = fixedRoots d (w₀ w_J)` is `± subsystem d J`. -/
theorem wOppFace_fixedRoots (h : d.RootSupport) (o : d.Opposes) (wrep : d.Representative)
    (hJ : OppositionStable d J) (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    fixedRoots d (wOppFace h hJ) = subsystem d J ∪ (subsystem d J).image (fun α => -α) := by
  ext α
  simp only [fixedRoots, Finset.mem_filter, Finset.mem_union, Finset.mem_image, d.mem_signedRoots]
  constructor
  · rintro ⟨hα | hα, hfix⟩
    · left
      rw [← wOppFace_pos_fixedRoots h o wrep hJ hwJ]
      exact Finset.mem_filter.mpr ⟨hα, hfix⟩
    · right
      refine ⟨-α, ?_, neg_neg α⟩
      rw [← wOppFace_pos_fixedRoots h o wrep hJ hwJ]
      exact Finset.mem_filter.mpr ⟨hα, by rw [map_neg, hfix]⟩
  · rintro (hsub | ⟨β, hβ, rfl⟩)
    · exact ⟨Or.inl (subsystem_subset d J hsub), wOppFace_fix_subsystem h hJ hwJ hsub⟩
    · exact ⟨Or.inr (by rw [neg_neg]; exact subsystem_subset d J hβ),
        by rw [map_neg, wOppFace_fix_subsystem h hJ hwJ hβ]⟩

/-- **`prop:representatives` / `cor:pairs` root-orbit count**:
`p(w₀ w_J) = N - N_J` whenever `w₀ w_J` fixes `J` pointwise. -/
theorem p_w_wOppFace (h : d.RootSupport) (o : d.Opposes) (hex : d.Expansion)
    (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    p_w d (wOppFace h hJ) = d.N - N_J d J := by
  have hw := wOppFace_weylInvolution h o hex wrep hJ
  have h1 := two_mul_p_w_add_fixedRoots_card d hw.involutive hw.signed_mem
  have h2 := signedRoots_card_eq_two_mul_N h.signed
  have h3 := fixedRoots_card_eq_two_mul_pos h.signed (wOppFace h hJ)
  rw [wOppFace_pos_fixedRoots h o wrep hJ hwJ] at h3
  change (fixedRoots d (wOppFace h hJ)).card = 2 * N_J d J at h3
  have hle : N_J d J ≤ d.N := Finset.card_le_card (subsystem_subset d J)
  omega

/-- **`prop:representatives` (`P_w = Γ_J`)**:
for opposition-stable `J` with `w = w₀ w_J` fixing `J` pointwise, `antiFixed w = faceLattice d J`. -/
theorem antiFixed_wOppFace (h : d.RootSupport) (o : d.Opposes) (hex : d.Expansion)
    (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    antiFixed (wOppFace h hJ) = faceLattice d J := by
  have hw := wOppFace_weylInvolution h o hex wrep hJ
  ext x
  rw [mem_antiFixed, mem_faceLattice, d.mem_Γ]
  constructor
  · intro hwx
    have hpair0 : ∀ α ∈ J, Lattice.pair x (d.coroot α) = 0 := by
      intro α hαJ
      have hαr : α ∈ d.roots := (mem_simpleRoots.mp (hJ.1 hαJ)).1
      have hαfix : α ∈ fixedRoots d (wOppFace h hJ) :=
        Finset.mem_filter.mpr ⟨(d.mem_signedRoots _).mpr (.inl hαr), hwJ α hαJ⟩
      have hp := hw.pair_coroot_fixed h.signed hαfix x
      rw [WeylInvolutions.signedCoroot_of_mem_roots d hαr, hwx, neg_pair] at hp
      omega
    have hwJx : FaceData.w_J h hJ.1 x = x := by
      rw [FaceData.w_J_apply, reflectSum]
      have hz : ∑ c ∈ faceCascade h hJ.1, Lattice.pair x (d.coroot c) • c = 0 :=
        Finset.sum_eq_zero fun c hc => by
          have h0 := pair_eq_zero_of_mem_subsystem
            (hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1) hpair0
            (faceCascade_subset h hJ.1 hc)
          rw [h0, zero_smul]
      rw [hz, sub_zero]
    have hw₀x : d.w₀ x = -x := by
      calc d.w₀ x = d.w₀ (FaceData.w_J h hJ.1 x) := by rw [hwJx]
        _ = -x := hwx
    exact ⟨by rw [hw₀x, neg_neg], hpair0⟩
  · rintro ⟨hxΓ, hpair0⟩
    have hxFL : x ∈ faceLattice d J := ⟨(d.mem_Γ x).mpr hxΓ, hpair0⟩
    rw [wOppFace_apply, FaceData.w_J_fix_faceLattice h hJ.1 hxFL]
    exact neg_eq_iff_eq_neg.mp hxΓ.symm

/-- `r(w₀ w_J) = r_J` whenever `w₀ w_J` fixes `J` pointwise. -/
theorem r_w_wOppFace (h : d.RootSupport) (o : d.Opposes) (hex : d.Expansion)
    (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    r_w (wOppFace h hJ) = r_J d J := by
  unfold r_w
  rw [antiFixed_wOppFace h o hex wrep hJ hwJ]
  exact finrank_faceLattice h hex wrep hJ

/-- `D_J = p(w₀ w_J) + r(w₀ w_J)` whenever `w₀ w_J` fixes `J` pointwise. -/
theorem D_J_eq_p_w_add_r_w (h : d.RootSupport) (o : d.Opposes) (hex : d.Expansion)
    (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    D_J d J = p_w d (wOppFace h hJ) + r_w (wOppFace h hJ) := by
  rw [p_w_wOppFace h o hex wrep hJ hwJ, r_w_wOppFace h o hex wrep hJ hwJ, D_J]

/-- **Extremal weight criterion (`prop:representatives`, L1986–1987)**:
for `lam ∈ d.Λ`, `w lam = d.w₀ lam ↔ lam ∈ face d J`. -/
theorem wOppFace_extremal_iff (h : d.RootSupport) (o : d.Opposes) (hex : d.Expansion)
    (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) {lam : F.P} (hlam : lam ∈ d.Λ) :
    wOppFace h hJ lam = d.w₀ lam ↔ lam ∈ face d J := by
  have hlamΓ : d.w₀ lam = -lam := neg_eq_iff_eq_neg.mp ((d.mem_Γ lam).mp hlam.1).symm
  rw [hlamΓ, ← mem_antiFixed, antiFixed_wOppFace h o hex wrep hJ hwJ,
    mem_face_iff_faceLattice_dominant]
  exact ⟨fun hx => ⟨hx, hlam.2⟩, fun hx => hx.1⟩

/-- **Maximal-length Bruhat cell converse (`prop:representatives`, L1964–1973)**:
for any Weyl involution `w` in `F.normalizerMaps` sending every simple root `α` either to `α`
or to a negative root, the fixed simple set `J = {α ∈ Δ | w α = α}` is opposition-stable,
`w = w₀ w_J`, and `P_w = Γ_J`. -/
theorem maximal_cell_face_of_involution [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    (hnorm : w.toLinearMap ∈ F.normalizerMaps)
    (hmax : ∀ α ∈ simpleRoots d.roots, w α = α ∨ -w α ∈ d.roots) :
    let J := (simpleRoots d.roots).filter (fun α => w α = α)
    ∃ (hsupp : d.RootSupport) (hJ : OppositionStable d J),
      (∀ α ∈ J, w α = α) ∧
      w = wOppFace hsupp hJ ∧
      antiFixed w = faceLattice d J := by
  obtain ⟨hsupp, _, hexp, ⟨wrep⟩⟩ := reductive_root_hypotheses d red
  have hopp : d.Opposes := hsupp.opposes hexp
  set J : Finset F.P := (simpleRoots d.roots).filter (fun α => w α = α)
  have hJsub : J ⊆ simpleRoots d.roots := Finset.filter_subset _ _
  have hw_fixJ : ∀ α ∈ J, w α = α := fun α hα => (Finset.mem_filter.mp hα).2
  have hw_fixSub : ∀ α ∈ subsystem d J, w α = α := by
    suffices ∀ x, x ∈ AddSubmonoid.closure (J : Set F.P) → w x = x from
      fun α hα => this α (mem_subsystem.mp hα).2
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem a ha => exact hw_fixJ a ha
    | zero => exact map_zero _
    | add x y _ _ ihx ihy => rw [map_add, ihx, ihy]
  -- Every positive root outside `subsystem d J` is sent by `w` into `-d.roots`.
  have hw_neg_out : ∀ β ∈ d.roots \ subsystem d J, -w β ∈ d.roots := by
    intro β hβ
    have hβr := (Finset.mem_sdiff.mp hβ).1
    have hwβ_sig : w β ∈ d.signedRoots := hw.signed_mem ((d.mem_signedRoots _).mpr (.inl hβr))
    rcases (d.mem_signedRoots _).mp hwβ_sig with hpos | hneg
    · exfalso
      have hβcl : β ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
        rw [← hsupp.positive.simple_closure (Finset.Subset.refl _)]
        exact AddSubmonoid.subset_closure hβr
      obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_closure hβcl
      obtain ⟨α₀, hα₀, hα₀pos⟩ := exists_pos_coeff_outside hJsub hc hβ
      -- Write each `w α` in simple coordinates: for `α ∈ J`, `w α = α`; for `α ∉ J`, `-w α ∈ d.roots`.
      have hnotJ_neg : ∀ α ∈ simpleRoots d.roots \ J,
          ∃ d_α : F.P → ℕ, ∑ γ ∈ simpleRoots d.roots, d_α γ • γ = -w α ∧
            ∃ γ₀ ∈ simpleRoots d.roots \ J, 0 < d_α γ₀ := by
        intro α hα
        obtain ⟨hαs, hαnJ⟩ := Finset.mem_sdiff.mp hα
        have hnegα : -w α ∈ d.roots :=
          (hmax α hαs).resolve_left fun hfix => hαnJ (Finset.mem_filter.mpr ⟨hαs, hfix⟩)
        have hnotSub : -w α ∉ subsystem d J := by
          intro hsub
          have h1 := hw_fixSub (-w α) hsub
          rw [map_neg, hw.involutive] at h1
          have hαneg : -α ∈ d.roots := h1 ▸ hnegα
          exact hsupp.signed.asymmetric (mem_simpleRoots.mp hαs).1 hαneg
        have hcl' : -w α ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
          rw [← hsupp.positive.simple_closure (Finset.Subset.refl _)]
          exact AddSubmonoid.subset_closure hnegα
        obtain ⟨d_α, hd_α⟩ := exists_nat_combo_of_mem_closure hcl'
        exact ⟨d_α, hd_α, exists_pos_coeff_outside hJsub hd_α (Finset.mem_sdiff.mpr ⟨hnegα, hnotSub⟩)⟩
      choose d_out hd_out using hnotJ_neg
      have hwpos_cl : w β ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
        rw [← hsupp.positive.simple_closure (Finset.Subset.refl _)]
        exact AddSubmonoid.subset_closure hpos
      obtain ⟨e, he⟩ := exists_nat_combo_of_mem_closure hwpos_cl
      -- Compare coordinates of `w β + ∑_{α ∉ J} c α • (-w α) = ∑_{α ∈ J} c α • α`.
      have heq : w β + ∑ α ∈ simpleRoots d.roots \ J, c α • (-w α) =
          ∑ α ∈ J, c α • α := by
        have hsplit : β = (∑ α ∈ J, c α • α) + ∑ α ∈ simpleRoots d.roots \ J, c α • α := by
          rw [← hc, ← Finset.sum_sdiff hJsub, add_comm]
        have hwβ : w β = (∑ α ∈ J, c α • α) + ∑ α ∈ simpleRoots d.roots \ J, c α • w α := by
          conv_lhs => rw [hsplit]
          rw [map_add, map_sum, map_sum]
          congr 1
          · exact Finset.sum_congr rfl fun α hα => by rw [map_nsmul, hw_fixJ α hα]
          · exact Finset.sum_congr rfl fun α _ => map_nsmul _ _ _
        rw [hwβ, add_assoc]
        have hzero : (∑ α ∈ simpleRoots d.roots \ J, c α • w α) +
            (∑ α ∈ simpleRoots d.roots \ J, c α • (-w α)) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun α _ => ?_
          rw [smul_neg, add_neg_cancel]
        rw [hzero, add_zero]
      -- Expand LHS in simple coordinates and look at `γ₀ ∉ J` appearing in `-w α₀`.
      obtain ⟨γ₀, hγ₀, hγ₀pos⟩ := (hd_out α₀ hα₀).2
      have hLHS : ∑ γ ∈ simpleRoots d.roots,
          ((e γ + ∑ α ∈ (simpleRoots d.roots \ J).attach, c α.val * d_out α.val α.property γ : ℕ) : ℤ) • γ =
          ∑ γ ∈ simpleRoots d.roots, (if γ ∈ J then (c γ : ℤ) else 0) • γ := by
        have h1 : ∑ γ ∈ simpleRoots d.roots,
            ((e γ + ∑ α ∈ (simpleRoots d.roots \ J).attach, c α.val * d_out α.val α.property γ : ℕ) : ℤ) • γ =
            w β + ∑ α ∈ simpleRoots d.roots \ J, c α • (-w α) := by
          simp only [Nat.cast_add, add_smul, Finset.sum_add_distrib, natCast_zsmul, he]
          congr 1
          have h2 : ∑ γ ∈ simpleRoots d.roots,
              (∑ α ∈ (simpleRoots d.roots \ J).attach, c α.val * d_out α.val α.property γ) • γ =
              ∑ α ∈ (simpleRoots d.roots \ J).attach,
                ∑ γ ∈ simpleRoots d.roots, (c α.val * d_out α.val α.property γ) • γ := by
            simp_rw [Finset.sum_smul]
            exact Finset.sum_comm
          rw [show (∑ γ ∈ simpleRoots d.roots,
              (∑ α ∈ (simpleRoots d.roots \ J).attach, c α.val * d_out α.val α.property γ) • γ) =
              ∑ α ∈ (simpleRoots d.roots \ J).attach,
                ∑ γ ∈ simpleRoots d.roots, (c α.val * d_out α.val α.property γ) • γ from h2]
          rw [← Finset.sum_attach (simpleRoots d.roots \ J)]
          refine Finset.sum_congr rfl fun α _ => ?_
          simp_rw [mul_smul, ← Finset.smul_sum, (hd_out α.val α.property).1]
        rw [h1, heq, ← Finset.sum_subset hJsub (fun γ _ hγ => by simp [hγ])]
        exact (Finset.sum_congr rfl fun γ hγ => by rw [ite_eq_left hγ, natCast_zsmul]).symm
      have huniq := simpleRoots_coords_unique hsupp hLHS γ₀ (Finset.mem_sdiff.mp hγ₀).1
      rw [ite_eq_right (Finset.mem_sdiff.mp hγ₀).2] at huniq
      have hterm : 0 < c α₀ * d_out α₀ hα₀ γ₀ := Nat.mul_pos hα₀pos hγ₀pos
      have hsum_pos : 0 < ∑ α ∈ (simpleRoots d.roots \ J).attach, c α.val * d_out α.val α.property γ₀ :=
        lt_of_lt_of_le hterm
          (Finset.single_le_sum (f := fun α : ↥(simpleRoots d.roots \ J) => c α.val * d_out α.val α.property γ₀)
            (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨α₀, hα₀⟩))
      omega
    · exact hneg
  -- Now `u := (w_J hsupp hJsub).trans w` sends every `α ∈ d.roots` into `-d.roots`.
  let u : F.P ≃ₗ[ℤ] F.P := (FaceData.w_J hsupp hJsub).trans w
  have hu_norm : u.toLinearMap ∈ F.normalizerMaps := by
    have hcomp : u.toLinearMap = w.toLinearMap * (FaceData.w_J hsupp hJsub).toLinearMap :=
      LinearMap.ext fun _ => rfl
    rw [hcomp]
    exact F.normalizerMaps.mul_mem hnorm (FaceData.w_J_normalizes hsupp hJsub)
  have hu_neg : ∀ α ∈ d.roots, -u α ∈ d.roots := by
    intro α hα
    by_cases hsub : α ∈ subsystem d J
    · have h1 := FaceData.w_J_neg_subsystem hsupp hJsub hsub
      have h2 := hw_fixSub _ h1
      change -w (FaceData.w_J hsupp hJsub α) ∈ d.roots
      rw [← map_neg, h2]
      exact subsystem_subset d J h1
    · have h1 := FaceData.w_J_perm_outside hsupp hJsub (Finset.mem_sdiff.mpr ⟨hα, hsub⟩)
      exact hw_neg_out _ h1
  have hu_long : F.Longest u := (d.longest_iff_signs red u).mpr ⟨hu_norm, hu_neg⟩
  have hu_eq : u = d.w₀ := Longest.unique red hu_long d.longest
  have hw_eq_apply : ∀ x : F.P, w x = d.w₀ (FaceData.w_J hsupp hJsub x) := fun x => by
    have h1 := congrArg (fun (e : F.P ≃ₗ[ℤ] F.P) => e (FaceData.w_J hsupp hJsub x)) hu_eq
    change w (FaceData.w_J hsupp hJsub (FaceData.w_J hsupp hJsub x)) = _ at h1
    rwa [FaceData.w_J_involutive] at h1
  -- Deduce `OppositionStable d J`: for `α ∈ J`, `-d.w₀ α = -w_J α ∈ simpleRoots (subsystem d J) = J`.
  have hJopp : OppositionStable d J := by
    refine ⟨hJsub, fun α hαJ => ?_⟩
    have h1 : -d.w₀ α = -FaceData.w_J hsupp hJsub α := by
      have h2 := congrArg (fun (e : F.P ≃ₗ[ℤ] F.P) => -(e α)) hu_eq.symm
      change -d.w₀ α = -w (FaceData.w_J hsupp hJsub α) at h2
      have hneg := FaceData.w_J_neg_subsystem hsupp hJsub
        (mem_subsystem.mpr ⟨(mem_simpleRoots.mp (hJsub hαJ)).1, AddSubmonoid.subset_closure hαJ⟩)
      rw [← map_neg w, hw_fixSub _ hneg] at h2
      exact h2
    rw [h1]
    have hsys := subsystem_is_subsystem hsupp hJsub
    have hmem_s : -FaceData.w_J hsupp hJsub α ∈ simpleRoots (subsystem d J) := by
      refine mem_simpleRoots.mpr ⟨FaceData.w_J_neg_subsystem hsupp hJsub
        (mem_subsystem.mpr ⟨(mem_simpleRoots.mp (hJsub hαJ)).1, AddSubmonoid.subset_closure hαJ⟩), ?_⟩
      intro x hx y hy hxy
      have hxw := FaceData.w_J_neg_subsystem hsupp hJsub hx
      have hyw := FaceData.w_J_neg_subsystem hsupp hJsub hy
      have hsum : (-FaceData.w_J hsupp hJsub x) + (-FaceData.w_J hsupp hJsub y) = α := by
        rw [← neg_add, ← map_add, hxy, map_neg, FaceData.w_J_involutive, neg_neg]
      exact (mem_simpleRoots.mp (hJsub hαJ)).2 _ (subsystem_subset d J hxw) _ (subsystem_subset d J hyw) hsum
    exact (Finset.ext_iff.mp hsys.2 _).mp hmem_s
  have hw_eq : w = wOppFace hsupp hJopp := LinearEquiv.ext hw_eq_apply
  refine ⟨hsupp, hJopp, hw_fixJ, hw_eq, ?_⟩
  rw [hw_eq]
  exact antiFixed_wOppFace hsupp hopp hexp wrep hJopp (fun α hα => hw_eq ▸ hw_fixJ α hα)

end WeylFaceInvolution

/-! ### Torus action of `w`, `T_J` (points and schemes), and `T^w / T_J` -/

section TorusAndFaceKernel

variable {J : Finset F.P}

/-- Character evaluation on an arbitrary commutative `K`-algebra `S`. -/
def ringCharacter {S : Type} [CommRing S] {r : ℕ} (a : Lattice r) (t : Fin r → Sˣ) : Sˣ :=
  ∏ i, t i ^ a i

@[simp] theorem ringCharacter_zero {S : Type} [CommRing S] {r : ℕ} (t : Fin r → Sˣ) :
    ringCharacter (0 : Lattice r) t = 1 := by
  simp [ringCharacter]

@[simp] theorem ringCharacter_one {S : Type} [CommRing S] {r : ℕ} (a : Lattice r) :
    ringCharacter a (1 : Fin r → Sˣ) = 1 := by
  simp [ringCharacter]

theorem ringCharacter_add {S : Type} [CommRing S] {r : ℕ} (a b : Lattice r) (t : Fin r → Sˣ) :
    ringCharacter (a + b) t = ringCharacter a t * ringCharacter b t := by
  simp only [ringCharacter, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem ringCharacter_mul {S : Type} [CommRing S] {r : ℕ} (a : Lattice r) (x y : Fin r → Sˣ) :
    ringCharacter a (x * y) = ringCharacter a x * ringCharacter a y := by
  simp only [ringCharacter, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

theorem ringCharacter_neg {S : Type} [CommRing S] {r : ℕ} (a : Lattice r) (t : Fin r → Sˣ) :
    ringCharacter (-a) t = (ringCharacter a t)⁻¹ := by
  simp [ringCharacter, zpow_neg]

theorem ringCharacter_inv {S : Type} [CommRing S] {r : ℕ} (a : Lattice r) (t : Fin r → Sˣ) :
    ringCharacter a t⁻¹ = (ringCharacter a t)⁻¹ := by
  simp [ringCharacter]

theorem ringCharacter_sub {S : Type} [CommRing S] {r : ℕ} (a b : Lattice r) (t : Fin r → Sˣ) :
    ringCharacter (a - b) t = ringCharacter a t * (ringCharacter b t)⁻¹ := by
  rw [sub_eq_add_neg, ringCharacter_add, ringCharacter_neg]

theorem ringCharacter_zsmul {S : Type} [CommRing S] {r : ℕ} (m : ℤ) (a : Lattice r)
    (t : Fin r → Sˣ) : ringCharacter (m • a) t = (ringCharacter a t) ^ m := by
  simp only [ringCharacter, Pi.smul_apply, smul_eq_mul, mul_comm m, zpow_mul, Finset.prod_zpow]

theorem ringCharacter_map {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂] {r : ℕ}
    (u : S₁ →+* S₂) (a : Lattice r) (t : Fin r → S₁ˣ) :
    ringCharacter a (fun i => Units.map u.toMonoidHom (t i)) =
      Units.map u.toMonoidHom (ringCharacter a t) := by
  simp only [ringCharacter, map_prod, map_zpow]

theorem ringCharacter_eq_character {r : ℕ} (a : Lattice r) (t : TorusPoints K r) :
    ringCharacter a t = character a t := rfl

/-- Action of a lattice endomorphism `w : F.P →ₗ[ℤ] F.P` on `S`-points of the torus `T(S)`:
`character a (torusActRing w t) = character (w a) t`. -/
def torusActRing {S : Type} [CommRing S] {r : ℕ} (w : Module.End ℤ (Lattice r)) :
    (Fin r → Sˣ) →* (Fin r → Sˣ) where
  toFun t i := ringCharacter (w (unitVector i)) t
  map_one' := funext fun _ => ringCharacter_one _
  map_mul' x y := funext fun _ => ringCharacter_mul _ x y

theorem ringCharacter_torusActRing {S : Type} [CommRing S] {r : ℕ}
    (w : Module.End ℤ (Lattice r)) (a : Lattice r) (t : Fin r → Sˣ) :
    ringCharacter a (torusActRing w t) = ringCharacter (w a) t := by
  have ha : a = ∑ i : Fin r, a i • unitVector i := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [unitVector]
    · intro i _ hij; simp [unitVector, Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact (h (Finset.mem_univ j)).elim
  conv_rhs => rw [ha, map_sum]
  have hprod : ∀ (I : Finset (Fin r)),
      ringCharacter (∑ i ∈ I, w (a i • unitVector i)) t =
        ∏ i ∈ I, (torusActRing w t i) ^ a i := by
    intro I
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ringCharacter_add, ih,
        map_zsmul, ringCharacter_zsmul]
      rfl
  exact (hprod Finset.univ).symm

/-- Specialization of `torusActRing` to `K`-points `TorusPoints K F.rank`. -/
def torusAct {r : ℕ} (w : Module.End ℤ (Lattice r)) :
    TorusPoints K r →* TorusPoints K r :=
  torusActRing w

theorem character_torusAct {r : ℕ} (w : Module.End ℤ (Lattice r)) (a : Lattice r)
    (t : TorusPoints K r) : character a (torusAct w t) = character (w a) t :=
  ringCharacter_torusActRing w a t

theorem torusAct_mul {r : ℕ} (w₁ w₂ : Module.End ℤ (Lattice r)) (t : TorusPoints K r) :
    torusAct (w₁ * w₂) t = torusAct w₂ (torusAct w₁ t) := by
  funext i
  change ringCharacter (w₁ (w₂ (unitVector i))) t =
    ringCharacter (w₂ (unitVector i)) (torusActRing w₁ t)
  exact (ringCharacter_torusActRing w₁ (w₂ (unitVector i)) t).symm

theorem torusAct_one {r : ℕ} (t : TorusPoints K r) :
    torusAct (1 : Module.End ℤ (Lattice r)) t = t := by
  funext i
  change character (unitVector i) t = t i
  exact character_unit t i

/-- If `n : G.Point K` implements `w`, then `n⁻¹ * F.T.τ t * n = F.T.τ (torusAct w t)` for all `t`. -/
theorem implements_torusAct [Infinite K] {n : G.Point K} {w : Module.End ℤ F.P}
    (himp : F.Implements n w) (t : TorusPoints K F.rank) :
    n⁻¹ * F.T.τ t * n = F.T.τ (torusAct w t) := by
  obtain ⟨u, hu, hchar⟩ := himp t
  have hut : u = torusAct w t := by
    funext i
    rw [← character_unit u i, ← hchar, ← character_torusAct w (unitVector i) t, character_unit]
  rw [← hut]; exact hu

/-- The scheme-theoretic face kernel `T_J(S) = {t ∈ T(S) | ∀ a ∈ Γ_J, a(t) = 1}`. -/
def torusFaceKernelScheme (d : F.Data) (J : Finset F.P) (S : Type) [CommRing S] :
    Subgroup (Fin F.rank → Sˣ) where
  carrier := {t | ∀ a ∈ faceLattice d J, ringCharacter a t = 1}
  one_mem' _ _ := ringCharacter_one _
  mul_mem' hx hy a ha := by rw [ringCharacter_mul, hx a ha, hy a ha, mul_one]
  inv_mem' hx a ha := by rw [ringCharacter_inv, hx a ha, inv_one]

/-- The `K`-points `T_J(K)` of the face kernel torus `T_J = ker(Γ_J)`. -/
def torusFaceKernel (d : F.Data) (J : Finset F.P) : Subgroup (TorusPoints K F.rank) :=
  torusFaceKernelScheme d J K

/-- Every `a ∈ faceLattice d J` is a difference `u - v` with `u, v ∈ face d J`. -/
theorem span_face_eq_faceLattice [Infinite K] (h : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hJ : OppositionStable d J) {a : F.P} (ha : a ∈ faceLattice d J) :
    ∃ u v : F.P, u ∈ face d J ∧ v ∈ face d J ∧ a = u - v := by
  have hδ := deltaFace_mem_face h hd o hJ
  -- Choose `m : ℕ` large enough that `a + m • deltaFace d J` is dominant on all simple roots.
  let m : ℕ := (simpleRoots d.roots \ J).sup (fun α => (-Lattice.pair a (d.coroot α)).toNat)
  let v : F.P := m • deltaFace d J
  let u : F.P := a + v
  have hv : v ∈ face d J := (face d J).nsmul_mem hδ.1 m
  have hu : u ∈ face d J := by
    rw [mem_face_iff_faceLattice_dominant]
    refine ⟨(faceLattice d J).add_mem ha (face_subset_faceLattice d J hv),
      dominant_of_simple_nonneg h fun α hαs => ?_⟩
    change 0 ≤ Lattice.pair (a + m • deltaFace d J) (d.coroot α)
    rw [add_pair, ← natCast_zsmul, smul_pair]
    by_cases hαJ : α ∈ J
    · rw [ha.2 α hαJ, hδ.1.2 α hαJ, mul_zero, add_zero]
    · have hαout : α ∈ simpleRoots d.roots \ J := Finset.mem_sdiff.mpr ⟨hαs, hαJ⟩
      have hm_ge : (-Lattice.pair a (d.coroot α)).toNat ≤ m :=
        Finset.le_sup (f := fun β => (-Lattice.pair a (d.coroot β)).toNat) hαout
      have hδ2 : 2 ≤ Lattice.pair (deltaFace d J) (d.coroot α) := hδ.2 α hαout
      have h1 : -Lattice.pair a (d.coroot α) ≤ (m : ℤ) := by omega
      nlinarith
  exact ⟨u, v, hu, hv, (add_sub_cancel_right a v).symm⟩

/-- `T_J(S)` is cut out by the surviving weights `face d J` (`prop:representatives`, L1992–1993). -/
theorem torusFaceKernelScheme_of_face [Infinite K] (h : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hJ : OppositionStable d J) {S : Type} [CommRing S]
    {t : Fin F.rank → Sˣ} (ht : ∀ lam ∈ face d J, ringCharacter lam t = 1) :
    t ∈ torusFaceKernelScheme d J S := by
  intro a ha
  obtain ⟨u, v, hu, hv, rfl⟩ := span_face_eq_faceLattice h hd o hJ ha
  rw [ringCharacter_sub, ht u hu, ht v hv, inv_one, mul_one]

/-- **`T_J` separation**: `faceLattice d J` is saturated in `F.P`, so a character `x ∈ F.P`
vanishes on `T_J(K)` iff `x ∈ faceLattice d J`. -/
theorem character_eq_one_on_torusFaceKernel_iff [Infinite K] (J : Finset F.P) (x : F.P) :
    (∀ t ∈ torusFaceKernel d J, character x t = 1) ↔ x ∈ faceLattice d J := by
  constructor
  · intro hx
    -- `faceLattice d J` is saturated, so `F.P ⧸ faceLattice d J` is torsion-free, hence free over `ℤ`.
    have hsat : ∀ (n : ℤ) (y : F.P), n ≠ 0 → n • y ∈ faceLattice d J → y ∈ faceLattice d J := by
      intro n y hn hny
      refine ⟨?_, fun α hα => ?_⟩
      · have h1 := (d.mem_Γ _).mp hny.1
        rw [map_zsmul, ← smul_neg] at h1
        exact (d.mem_Γ y).mpr (smul_right_injective F.P hn h1)
      · have h2 := hny.2 α hα
        rw [smul_pair] at h2
        exact (mul_eq_zero.mp h2).resolve_left hn
    have htf : Module.IsTorsionFree ℤ (F.P ⧸ faceLattice d J) := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro n q hnq
      induction q using Submodule.Quotient.induction_on with
      | H y =>
        by_cases hn : n = 0
        · exact Or.inl hn
        · right
          rw [Submodule.Quotient.mk_eq_zero]
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hnq
          exact hsat n y hn hnq
    have hfree : Module.Free ℤ (F.P ⧸ faceLattice d J) := Module.free_of_finite_type_torsion_free'
    by_contra hxnot
    let b := Module.Free.chooseBasis ℤ (F.P ⧸ faceLattice d J)
    have hqne : Submodule.Quotient.mk (p := faceLattice d J) x ≠ 0 := by
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    have hex : ∃ i, b.repr (Submodule.Quotient.mk (p := faceLattice d J) x) i ≠ 0 := by
      by_contra! hall
      exact hqne (b.repr.injective (Finsupp.ext fun i => by simpa using hall i))
    obtain ⟨i, hi⟩ := hex
    let φ : F.P →ₗ[ℤ] ℤ :=
      (Finsupp.lapply i).comp (b.repr.toLinearMap.comp (faceLattice d J).mkQ)
    let y : F.Y := fun j => φ (unitVector j)
    have hpair_φ : ∀ z : F.P, Lattice.pair z y = φ z := by
      intro z
      have hz : z = ∑ j : Fin F.rank, z j • unitVector j := by
        funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp [unitVector]
        · intro j _ hjk; simp [unitVector, Pi.single_eq_of_ne (Ne.symm hjk)]
        · intro h; exact (h (Finset.mem_univ k)).elim
      conv_rhs => rw [hz, map_sum]
      unfold Lattice.pair
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, smul_eq_mul]
    have hφx : φ x ≠ 0 := hi
    -- Over an infinite field `K`, pick `s : Kˣ` with `s ^ (φ x) ≠ 1`.
    have hex_s : ∃ s : Kˣ, s ^ φ x ≠ 1 := by
      let m : ℕ := (φ x).natAbs
      have hm : 0 < m := Int.natAbs_pos.mpr hφx
      let P : Polynomial K := Polynomial.X ^ m - 1
      have hPne : P ≠ 0 := by
        intro h0
        have hc := congrArg (fun q : Polynomial K => q.coeff m) h0
        simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, hm.ne'] at hc
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (P.roots.toFinset ∪ {0})
      have hc0 : c ≠ 0 := fun h0 => hc (Finset.mem_union_right _ (Finset.mem_singleton.mpr h0))
      have hcr : c ∉ P.roots := fun hr => hc (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hr))
      let s : Kˣ := Units.mk0 c hc0
      refine ⟨s, fun heq => hcr ?_⟩
      rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
      have hpow : s ^ m = 1 := by
        rcases Int.natAbs_eq (φ x) with hpos | hneg
        · rw [hpos, zpow_natCast] at heq; exact heq
        · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at heq; exact heq
      have := congrArg Units.val hpow
      simpa [s] using this
    obtain ⟨s, hs⟩ := hex_s
    have ht_mem : cocharacter y s ∈ torusFaceKernel d J := by
      intro a ha
      change character a (cocharacter y s) = 1
      rw [character_pair, hpair_φ a]
      have h0 : φ a = 0 := by
        change b.repr (Submodule.Quotient.mk (p := faceLattice d J) a) i = 0
        rw [(Submodule.Quotient.mk_eq_zero (faceLattice d J)).mpr ha, map_zero, Finsupp.zero_apply]
      rw [h0, zpow_zero]
    have h1 := hx (cocharacter y s) ht_mem
    rw [character_pair, hpair_φ x] at h1
    exact hs h1
  · intro hx t ht
    exact ht x hx

/-- `T_J(S)` is fixed pointwise by `w = w₀ w_J` (as a scheme: `torusActRing w t = t`),
hence `T_J(K)` centralizes any lift `n` implementing `w` (`prop:representatives`, L1994). -/
theorem torusFaceKernelScheme_fixed_by_w [Infinite K] (h : d.RootSupport) (o : d.Opposes)
    (hex : d.Expansion) (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) {S : Type} [CommRing S]
    {t : Fin F.rank → Sˣ} (ht : t ∈ torusFaceKernelScheme d J S) :
    torusActRing (wOppFace h hJ).toLinearMap t = t := by
  have hw := wOppFace_weylInvolution h o hex wrep hJ
  have hanti := antiFixed_wOppFace h o hex wrep hJ hwJ
  funext i
  have hsub : unitVector i - wOppFace h hJ (unitVector i) ∈ faceLattice d J := by
    rw [← hanti]
    exact sub_apply_mem_antiFixed (wOppFace h hJ) hw.involutive (unitVector i)
  have h1 := ht _ hsub
  rw [ringCharacter_sub, mul_inv_eq_one] at h1
  have hunit : ringCharacter (unitVector i) t = t i := by
    unfold ringCharacter unitVector
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  change ringCharacter (wOppFace h hJ (unitVector i)) t = t i
  rw [← h1, hunit]

theorem torusFaceKernel_centralizes_n [Infinite K] (h : d.RootSupport) (o : d.Opposes)
    (hex : d.Expansion) (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) {n : G.Point K}
    (himp : F.Implements n (wOppFace h hJ).toLinearMap)
    {t : TorusPoints K F.rank} (ht : t ∈ torusFaceKernel d J) :
    n⁻¹ * F.T.τ t * n = F.T.τ t := by
  rw [implements_torusAct himp t]
  exact congrArg F.T.τ (torusFaceKernelScheme_fixed_by_w h o hex wrep hJ hwJ ht)

/-- **`prop:representatives` / `prop:degrees` character-group duality for `T^w / T_J`**:
the kernel of `X*(T^w) → X*(T_J)` is `Γ_J / (1 - w) P`, of exact order `2 ^ (r_J - a(w))`. -/
theorem torus_fixed_quotient_card [Infinite K] (h : d.RootSupport) (o : d.Opposes)
    (hex : d.Expansion) (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    Nat.card (↥(antiFixed (wOppFace h hJ)) ⧸ imageInAntiFixed (wOppFace h hJ)) =
      2 ^ (r_J d J - a_w (wOppFace h hJ)) := by
  rw [defect_card (wOppFace h hJ) (wOppFace_involutive h o wrep hJ),
    r_w_wOppFace h o hex wrep hJ hwJ]

end TorusAndFaceKernel

/-! ### Face-level orbit saturation (`eq:orbit`: `A_Z = R_y²` and `OrbitRow` on any face `Λ_J`) -/

section FaceOrbitSaturation

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Orbit data on a face `face d J`: Borel density on `G.rightInvariants J_stab` together with
containment of the face kernel torus `T_J ⊆ J_stab` (`prop:representatives`, `eq:orbit`). -/
structure FaceOrbitData (d : F.Data) (J : Finset F.P) (J_stab : Subgroup (G.Point K)) : Prop where
  expansion : d.Expansion
  roots : Nonempty d.RootGroups
  positive : d.PositiveHeights
  dense : BorelDense d.weights (G.rightInvariants J_stab).toSubmodule
  contains_T_J : ∀ t ∈ torusFaceKernel d J, F.T.τ t ∈ J_stab

namespace FaceOrbitData

variable {J : Finset F.P} {J_stab : Subgroup (G.Point K)} (h : FaceOrbitData d J J_stab)
include h

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem contracts : d.ContractsBoth := h.roots.some.contracts h.positive

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem test {a : A} (ha : a ∈ G.rightInvariants J_stab) (hn : a ≠ 0) {i : F.P}
    (hi : d.weights.Highest G.regularL i a) : G.ε a ≠ 0 ∧ i ∈ face d J := by
  have hv := h.dense.nonzero ha hn hi
  have htriv := highest_trivial (show a ∈ (G.rightInvariants J_stab).toSubmodule from ha) hi hv
  have hiFL : i ∈ faceLattice d J :=
    (character_eq_one_on_torusFaceKernel_iff J i).mp fun t ht => by
      have hbase := rightInvariants_base d.weights J_stab (F.T.τ t) ⟨t, rfl⟩ (h.contains_T_J t ht)
      have he := htriv _ hbase
      change F.T.χ i (F.T.τ t) = 1 at he
      rw [Torus.χ_apply] at he
      exact Units.ext he
  exact ⟨hv, (mem_face_iff_faceLattice_dominant).mpr ⟨hiFL, h.roots.some.dominant_regular hi hn⟩⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem negative {m : ℤ} (hm : m < 0) {a : A} (ha : a ∈ G.rightInvariants J_stab)
    (hx : a ∈ d.regular_split.level m) : a = 0 := by
  let s := d.regular_split
  let Y := (G.rightInvariants J_stab).toSubmodule ⊓ s.level m
  have hs : Weights.Stable G.regularL Y := fun g x h' =>
    ⟨rightInvariants_stable J_stab g x h'.1, s.level_stable m g x h'.2⟩
  by_contra hn
  have hy : Y ≠ ⊥ := fun e => hn ((Y.eq_bot_iff.mp e) a ⟨ha, hx⟩)
  obtain ⟨i, x, hx', ne, hi⟩ := s.highest (h.contracts.raises s (regular_coefficients G))
    hs (m := m) (fun _ ha' => s.bound ha'.2) hy
  have he := d.height_nonneg ⟨i, (h.test hx'.1 ne hi).2.1⟩
  exact hm.not_ge (he.trans (s.height_le (s.bound hx'.2) hi.1 ne))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem lower {m : ℤ} {a : A} (ha : a ∈ G.rightInvariants J_stab)
    (hx : a ∈ d.regular_split.level m)
    (hz : ∀ i : face d J, d.height i.val = m → d.regular_split.matrix G.ε.toLinearMap i.val a = 0) :
    a ∈ d.regular_split.level (m - 1) := by
  intro g i hi
  change m - 1 < d.height i at hi
  by_cases hi' : m < d.height i
  · exact hx g i hi'
  have he : d.height i = m := by omega
  by_contra hn
  let s := d.regular_split
  have hhighest := s.proj_highest (h.contracts.raises s (regular_coefficients G))
    (s.level_stable _ g _ hx) (i := i) he
  have hm := s.proj_mem (fun t _ => rightInvariants_stable J_stab t)
    (rightInvariants_stable J_stab g a ha) i
  obtain ⟨hne, hmem⟩ := h.test hm hn hhighest
  have hzero := congrFun (hz ⟨i, hmem⟩ he) g⁻¹
  rw [Weights.Split.matrix_apply, inv_inv] at hzero
  exact hne hzero

end FaceOrbitData

/-- The finite set of weights in `face d J` of exact height `m`. -/
def faceHeightRow (hex : d.Expansion) (J : Finset F.P) (m : ℤ) : Finset (face d J) :=
  ((hex.row m).filter (fun j : d.Λ => j.val ∈ face d J)).attach.image
    (fun i => (⟨i.val.val,
      ((Finset.mem_filter (p := fun j : d.Λ => j.val ∈ face d J)).mp i.property).2⟩ :
        face d J))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem mem_faceHeightRow {hex : d.Expansion} {J : Finset F.P} {m : ℤ} {i : face d J} :
    i ∈ faceHeightRow hex J m ↔ d.height i.val = m := by
  unfold faceHeightRow
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, -, ha⟩
    have hm : d.height a.val.val = m :=
      hex.mem_row.mp
        (((Finset.mem_filter (p := fun j : d.Λ => j.val ∈ face d J)).mp a.property).1)
    have hval : a.val.val = i.val := congrArg Subtype.val ha
    rwa [← hval]
  · intro hm
    let a : d.Λ := ⟨i.val, i.property.1⟩
    have ha_mem : a ∈ (hex.row m).filter (fun j : d.Λ => j.val ∈ face d J) :=
      Finset.mem_filter.mpr ⟨hex.mem_row.mpr hm, i.property⟩
    exact ⟨⟨a, ha_mem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

/-- **`eq:orbit` on ANY opposition-stable face `face d J`**:
If an irreducible closed invariant subvariety `Z` (with coordinate ring `B_Z`, invariant subalgebra
`f : C →ₐ[K] X_Z.firstInvariants` whose untwisted action `Y_Z.untwist` has height transfer to
`cartanFace d J` from `prop:restriction`, and `f` surjective onto squares of `B_Z`) has a point `y`
whose Borel orbit is dense in `Z` (`X_Z.BorelOrbit y F`) and whose stabilizer contains `T_J`, then:
1. `(X_Z.orbitRoot y f red.smooth).range = G.rightInvariants (X_Z.stabilizer y)` (`M_Z ≃ R_y`),
2. `X_Z.OrbitBounds y f` holds,
3. `X_Z.OrbitRow y f F (D_J d J)` holds, and in particular
   `↑(X_Z.pullOrbit y f).range = squareSet (X_Z.reducedRight y)` (`A_Z = R_y²`). -/
theorem face_orbit_saturation {B_Z C : Type} [CommRing B_Z] [Algebra K B_Z]
    [CommRing C] [Algebra K C]
    (red : G.Reductive) {J : Finset F.P} (hJ : OppositionStable d J)
    {X_Z : G.AlgebraAction B_Z} {y : B_Z →ₐ[K] K}
    {f : C →ₐ[K] X_Z.firstInvariants}
    (Y_Z : G.AlgebraAction C) (hf : Representation.FactorsFrobenius Y_Z.rep)
    (heq : Y_Z.Equivariant X_Z (X_Z.firstInvariants.val.comp f))
    (hZ : Transfer.Height K (d.heightFiltration (Y_Z.untwist red.smooth hf)) (faceHeightPart d J))
    (hBorel : X_Z.BorelOrbit y F)
    (hT_J : ∀ t ∈ torusFaceKernel d J, F.T.τ t ∈ X_Z.stabilizer y)
    (hf_inj : Function.Injective f)
    (hf_sq : ∀ b : B_Z, ∃ x : C, (f x).val = b ^ 2) :
    (X_Z.orbitRoot y f red.smooth).range = G.rightInvariants (X_Z.stabilizer y) ∧
    X_Z.OrbitBounds y f ∧
    X_Z.OrbitRow y f F (D_J d J) := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let ord := rank.ordinary red hr
  have hex : d.Expansion := ord.expansion
  have hfin : d.FiniteSections := (d.both red).2.cohomological.finite_sections
  have hFOD : FaceOrbitData d J (X_Z.stabilizer y) :=
    ⟨hex, ⟨ord.parameters⟩, ord.positive, hBorel.invariants d, hT_J⟩
  have horb_inj : Function.Injective (X_Z.orbitAt y) := hBorel.detects.injective
  have hpull_inj : Function.Injective (X_Z.pullOrbit y f) := fun c₁ c₂ hc =>
    hf_inj (Subtype.ext (horb_inj hc))
  let U := Y_Z.untwist red.smooth hf
  let φ : Untwist K C →ₐ[K] A := X_Z.orbitRoot y f red.smooth
  have hφ_inj : Function.Injective φ := X_Z.orbitRoot_injective y f red.smooth hpull_inj
  have hφ_inv : ∀ x, φ x ∈ G.rightInvariants (X_Z.stabilizer y) := X_Z.orbitRoot_invariant y f red.smooth
  have hφ_act : ∀ g x, φ (U.act g x) = G.regularL g (φ x) :=
    X_Z.orbitRoot_act y f red.smooth Y_Z hf heq
  have hdown : (d.split U.rep).Lowers := (hFOD.contracts.rational U.rep).2
  -- For each height `m`, construct `rowMap m : d.W U.rep m →ₗ[K] ∀ i : faceHeightRow hex J m, d.nabla i.val.val`.
  let rowMap (m : ℤ) : d.W U.rep m →ₗ[K] (∀ i : faceHeightRow hex J m, d.nabla i.val.val) :=
    { toFun := fun x i =>
        ⟨d.matrix U (G.ε.comp φ) i.val.val x.val, by
          have hx' : x.val ∈ d.W U.rep (d.height i.val.val) := by
            rw [mem_faceHeightRow.mp i.property]; exact x.property
          exact ⟨d.matrix_regular U (G.ε.comp φ) i.val.val x.val,
            fun g _ hu => (d.split U.rep).matrix_lower hdown _ hx' g hu,
            fun g _ ht => (d.split U.rep).matrix_torus _ _ x.val g ht⟩⟩
      map_add' := fun x y => funext fun i => Subtype.ext (map_add _ _ _)
      map_smul' := fun c x => funext fun i => Subtype.ext (map_smul _ _ _) }
  -- Step 1: `ker (rowMap m)` equals `d.W U.rep (m - 1)` inside `d.W U.rep m`.
  have hker_rowMap : ∀ (m : ℤ) (x : d.W U.rep m),
      rowMap m x = 0 ↔ x.val ∈ d.W U.rep (m - 1) := by
    intro m x
    constructor
    · intro hx
      rw [d.mem_W_iff_regular hφ_inj hφ_act]
      apply hFOD.lower (hφ_inv x.val) ((d.mem_W_iff_regular hφ_inj hφ_act).mp x.property)
      intro i hi
      rw [regular_matrix_map hφ_act]
      exact congrArg Subtype.val (congrFun hx ⟨i, mem_faceHeightRow.mpr hi⟩)
    · intro hx
      funext i
      exact Subtype.ext (d.matrix_prev U (G.ε.comp φ) hx (mem_faceHeightRow.mp i.property))
  -- Step 2: `rowMap m` is surjective by comparing `finrank` with `cartanFacePiece d J d.height m` via `hZ`.
  have hrowMap_surj : ∀ m : ℤ, Function.Surjective (rowMap m) := by
    intro m
    let := (fun i : faceHeightRow hex J m => hfin ⟨i.val.val, i.val.property.1⟩)
    have hpi_fin : Module.Finite K (∀ i : faceHeightRow hex J m, d.nabla i.val.val) :=
      Module.Finite.pi
    -- `pieceEquiv : cartanFacePiece d J d.height m ≃ₗ[K] ∀ i : faceHeightRow hex J m, d.nabla i.val.val`
    let pieceEquiv : cartanFacePiece d J d.height m ≃ₗ[K]
        (∀ i : faceHeightRow hex J m, d.nabla i.val.val) :=
      { toFun := fun a i => ⟨a.val.val.coeff i.val, a.val.property i.val⟩
        invFun := fun v =>
          ⟨∑ i : faceHeightRow hex J m, (cartanFaceFamily d J).incl i.val (v i), by
            intro j hj
            have hcoe : (∑ i : faceHeightRow hex J m, (cartanFaceFamily d J).incl i.val (v i)).val =
                ∑ i : faceHeightRow hex J m, ((cartanFaceFamily d J).incl i.val (v i)).val :=
              map_sum (cartanFaceFamily d J).sums.val _ _
            rw [hcoe, AddMonoidAlgebra.coeff_sum]
            change Finsupp.applyAddHom j
              (∑ i : faceHeightRow hex J m, ((cartanFaceFamily d J).incl i.val (v i)).val.coeff) = 0
            rw [map_sum]
            refine Finset.sum_eq_zero fun i _ => ?_
            change (AddMonoidAlgebra.single i.val (v i).val).coeff j = 0
            rw [AddMonoidAlgebra.coeff_single,
              Finsupp.single_eq_of_ne (fun (he : j = i.val) => hj (he ▸ mem_faceHeightRow.mp i.property))]⟩
        map_add' := fun _ _ => funext fun _ => Subtype.ext rfl
        map_smul' := fun _ _ => funext fun _ => Subtype.ext rfl
        left_inv := fun a => by
          apply Subtype.ext; apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext
          intro j
          have hcoe : (∑ i : faceHeightRow hex J m,
              (cartanFaceFamily d J).incl i.val ⟨a.val.val.coeff i.val, a.val.property i.val⟩).val =
              ∑ i : faceHeightRow hex J m,
                ((cartanFaceFamily d J).incl i.val ⟨a.val.val.coeff i.val, a.val.property i.val⟩).val :=
            map_sum (cartanFaceFamily d J).sums.val _ _
          change (∑ i : faceHeightRow hex J m,
              (cartanFaceFamily d J).incl i.val ⟨a.val.val.coeff i.val, a.val.property i.val⟩).val.coeff j = _
          rw [hcoe, AddMonoidAlgebra.coeff_sum]
          change Finsupp.applyAddHom j _ = _
          rw [map_sum]
          by_cases hj : d.height j.val = m
          · rw [Finset.sum_eq_single ⟨j, mem_faceHeightRow.mpr hj⟩]
            · change (AddMonoidAlgebra.single j (a.val.val.coeff j)).coeff j = a.val.val.coeff j
              rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
            · intro i _ hij
              change (AddMonoidAlgebra.single i.val (a.val.val.coeff i.val)).coeff j = 0
              rw [AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_of_ne (fun (he : j = i.val) => hij (Subtype.ext he.symm))]
            · intro hna; exact (hna (Finset.mem_univ _)).elim
          · rw [a.property j hj]
            refine Finset.sum_eq_zero fun i _ => ?_
            change (AddMonoidAlgebra.single i.val _).coeff j = 0
            rw [AddMonoidAlgebra.coeff_single,
              Finsupp.single_eq_of_ne (fun (he : j = i.val) => hj (he ▸ mem_faceHeightRow.mp i.property))]
        right_inv := fun v => funext fun i => Subtype.ext (by
          have hcoe : (∑ j : faceHeightRow hex J m, (cartanFaceFamily d J).incl j.val (v j)).val =
              ∑ j : faceHeightRow hex J m, ((cartanFaceFamily d J).incl j.val (v j)).val :=
            map_sum (cartanFaceFamily d J).sums.val _ _
          change (∑ j : faceHeightRow hex J m, (cartanFaceFamily d J).incl j.val (v j)).val.coeff i.val = (v i).val
          rw [hcoe, AddMonoidAlgebra.coeff_sum]
          change Finsupp.applyAddHom i.val _ = (v i).val
          rw [map_sum, Finset.sum_eq_single i]
          · change (AddMonoidAlgebra.single i.val (v i).val).coeff i.val = (v i).val
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          · intro j _ hji
            change (AddMonoidAlgebra.single j.val (v j).val).coeff i.val = 0
            rw [AddMonoidAlgebra.coeff_single,
              Finsupp.single_eq_of_ne (fun (he : i.val = j.val) => hji (Subtype.ext he.symm))]
          · intro hna; exact (hna (Finset.mem_univ i)).elim) }
    -- Transport `cartanFacePiece d J d.height m ≃ₗ[K] (d.heightFiltration U).grade m` via `hZ`.
    let gradeEquiv : cartanFacePiece d J d.height m ≃ₗ[K] ((d.heightFiltration U).grade m) :=
      { toFun := fun a => ⟨hZ.equiv a.val, (hZ.grade m a.val).mp a.property⟩
        invFun := fun b => ⟨hZ.equiv.symm b.val, (hZ.grade m _).mpr (by
          rw [AlgEquiv.apply_symm_apply]; exact b.property)⟩
        map_add' := fun _ _ => Subtype.ext (map_add hZ.equiv _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul hZ.equiv _ _)
        left_inv := fun a => Subtype.ext (hZ.equiv.symm_apply_apply a.val)
        right_inv := fun b => Subtype.ext (hZ.equiv.apply_symm_apply b.val) }
    -- Factor `rowMap m` through `(d.heightFiltration U).term m : d.W U.rep m →ₗ[K] (d.heightFiltration U).grade m`!
    -- Both `term m` and `rowMap m` have exact kernel `d.W U.rep (m - 1)` inside `d.W U.rep m`.
    let termToGrade : d.W U.rep m →ₗ[K] ((d.heightFiltration U).grade m) :=
      (d.heightFiltration U).term m |>.codRestrict ((d.heightFiltration U).grade m)
        fun x => ⟨x, rfl⟩
    have hterm_surj : Function.Surjective termToGrade := by
      rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
    have hker_eq : LinearMap.ker termToGrade = LinearMap.ker (rowMap m) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff, hker_rowMap m x]
      exact (d.heightFiltration U).term_zero_iff x
    let quotIso : (d.W U.rep m ⧸ LinearMap.ker (rowMap m)) ≃ₗ[K]
        ((d.heightFiltration U).grade m) :=
      (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans
        (termToGrade.quotKerEquivOfSurjective hterm_surj)
    let rangeIso : (d.W U.rep m ⧸ LinearMap.ker (rowMap m)) ≃ₗ[K] LinearMap.range (rowMap m) :=
      (rowMap m).quotKerEquivRange
    have hfin_range : Module.finrank K (LinearMap.range (rowMap m)) =
        Module.finrank K (∀ i : faceHeightRow hex J m, d.nabla i.val.val) := by
      rw [← LinearEquiv.finrank_eq rangeIso, LinearEquiv.finrank_eq quotIso,
        ← LinearEquiv.finrank_eq gradeEquiv, LinearEquiv.finrank_eq pieceEquiv]
    apply LinearMap.range_eq_top.mp
    exact Submodule.eq_top_of_finrank_eq hfin_range
  -- Step 3: Saturation induction on height `m` (exact analogue of `OrbitData.saturated`).
  have hsat : φ.range = G.rightInvariants (X_Z.stabilizer y) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact hφ_inv x
    suffices step : ∀ n : ℕ, ∀ m : ℤ, m < n → ∀ a ∈ G.rightInvariants (X_Z.stabilizer y),
        a ∈ d.regular_split.level m → a ∈ φ.range by
      intro a ha
      obtain ⟨n, hn⟩ := regularL_exhaust d.regular_split a
      exact step ((heightCut n).toNat + 1) _ (by omega) a ha hn
    intro n
    induction n with
    | zero =>
      intro m hm a ha hx
      rw [hFOD.negative (by omega : m < 0) ha hx]
      exact φ.range.zero_mem
    | succ n ih =>
      intro m hm a ha hx
      let v : ∀ i : faceHeightRow hex J m, d.nabla i.val.val := fun i =>
        ⟨d.regular_split.matrix G.ε.toLinearMap i.val.val a,
          matrix_induced (hFOD.contracts.lowers d.regular_split (regular_coefficients G)) _ (by
            change a ∈ d.regular_split.level (d.height i.val.val)
            rw [mem_faceHeightRow.mp i.property]
            exact hx)⟩
      obtain ⟨x, hxv⟩ := hrowMap_surj m v
      have hφx : φ x.val ∈ d.regular_split.level m :=
        (d.mem_W_iff_regular hφ_inj hφ_act).mp x.property
      have hz := (G.rightInvariants (X_Z.stabilizer y)).sub_mem ha (hφ_inv x.val)
      have hy : a - φ x.val ∈ d.regular_split.level (m - 1) := by
        apply hFOD.lower hz ((d.regular_split.level m).sub_mem hx hφx)
        intro i hi
        rw [map_sub, sub_eq_zero, regular_matrix_map hφ_act]
        exact (congrArg Subtype.val (congrFun hxv ⟨i, mem_faceHeightRow.mpr hi⟩)).symm
      have hs := ih (m - 1) (by omega) _ hz hy
      exact (sub_add_cancel a (φ x.val)) ▸ φ.range.add_mem hs (AlgHom.mem_range_self φ x.val)
  have hbounds : X_Z.OrbitBounds y f := by
    refine ⟨hpull_inj, fun a ha => ?_⟩
    rw [← hsat] at ha
    obtain ⟨x, rfl⟩ := ha
    exact ⟨Untwist.val x, (X_Z.orbitRoot_sq y f red.smooth x).symm⟩
  have hdimC : ringKrullDim C = ↑(D_J d J) := by
    have hdimU : ringKrullDim (Untwist K C) = ↑(D_J d J) :=
      filtered_face_dim d J red hJ hZ
    exact (ringKrullDim_eq_of_ringEquiv (Untwist.of K C)).symm.trans hdimU
  exact ⟨hsat, hbounds, hbounds.row red hBorel.detects hf_sq hdimC⟩

end FaceOrbitSaturation

end Representatives

/-! ## Section 4: `prop:degrees` & `cor:squares` — Orbit Cover, Field Degrees, and Integral Closure -/

section DegreesAndSquares

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The mod-2 lattice defect `f(w) = r(w) - a(w)` of an arbitrary Weyl involution `w` (`eq:defect`). -/
def f_w (w : F.P ≃ₗ[ℤ] F.P) : ℕ := r_w w - a_w w

theorem defect_card_eq (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    Nat.card (↥(antiFixed w) ⧸ imageInAntiFixed w) = 2 ^ f_w w :=
  defect_card w hw

theorem f_w_add_a_w (w : F.P ≃ₗ[ℤ] F.P) (hw : Function.Involutive w) :
    a_w w + f_w w = r_w w :=
  Nat.add_sub_of_le (a_w_le_r_w w hw)

theorem f_w_eq_r_J_sub_a_w [Infinite K] {J : Finset F.P} (h : d.RootSupport) (o : d.Opposes)
    (hex : d.Expansion) (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    f_w (wOppFace h hJ) = r_J d J - a_w (wOppFace h hJ) := by
  rw [f_w, r_w_wOppFace h o hex wrep hJ hwJ]

theorem f_w_add_diffRank_eq_D_J [Infinite K] {J : Finset F.P} (h : d.RootSupport) (o : d.Opposes)
    (hex : d.Expansion) (wrep : d.Representative) (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    (p_w d (wOppFace h hJ) + a_w (wOppFace h hJ)) + f_w (wOppFace h hJ) = D_J d J := by
  have h1 := f_w_add_a_w (wOppFace h hJ) (wOppFace_involutive h o wrep hJ)
  rw [D_J_eq_p_w_add_r_w h o hex wrep hJ hwJ]
  omega

/-- On the dense face `J = ∅` (`w = d.w₀`), `f_w d.w₀ = d.f`. -/
theorem f_w_w₀_eq_f : f_w d.w₀ = d.f := by
  have hanti : antiFixed d.w₀ = d.Γ := by
    ext x
    rw [mem_antiFixed, d.mem_Γ]
    exact ⟨fun h => by rw [h, neg_neg], fun h => neg_eq_iff_eq_neg.mp h.symm⟩
  have hr : r_w d.w₀ = d.r := by
    unfold r_w Data.r; rw [hanti]
  have ha : a_w d.w₀ = d.t₀ := rfl
  rw [f_w, Data.f, hr, ha]

section DifferentialRanks

variable [CharP K 2] [Infinite K] [Algebra.FiniteType K A]

/-- **Group-side orbit differential rank (`prop:degrees`, `prop:pairs`)**:
for any `w² = 1` preserving `d.signedRoots` and any lift `n` implementing `w` with `n^2 = 1`,
`dim_K im(D_n) = p(w) + a(w)` on `G.Involutions`. -/
theorem involution_orbitDifferential_rank (s : G.Smooth) (r : d.RootRank)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : Function.Involutive w)
    (hsig : ∀ {α : F.P}, α ∈ d.signedRoots → w α ∈ d.signedRoots)
    {n : G.Point K} (himp : F.Implements n w.toLinearMap) (hn : n ^ 2 = 1) :
    Module.finrank K
      (LinearMap.range ((G.involutionAction s).orbitDifferential (involutionEval n hn))) =
      p_w d w + a_w w := by
  let := G.finite_lie
  have hker := involutionDifferential_ker s n hn
  have heq_op : (LinearMap.id + localAd n : G.lie →ₗ[K] G.lie) = LinearMap.id - localAd n := by
    apply LinearMap.ext; intro v
    change v + localAd n v = v - localAd n v
    rw [sub_eq_add_neg]
    congr 1
    have hneg : -(localAd n v) = (-1 : K) • localAd n v := (neg_one_smul K _).symm
    rw [hneg, CharTwo.neg_eq (1 : K), one_smul]
  rw [heq_op] at hker
  have h1 := ((G.involutionAction s).orbitDifferential (involutionEval n hn)).finrank_range_add_finrank_ker
  have h2 := (LinearMap.id - localAd n : G.lie →ₗ[K] G.lie).finrank_range_add_finrank_ker
  rw [hker] at h1
  have h3 := group_differential_rank r hw hsig himp hn
  omega

/-- **Lie-side orbit differential rank (`prop:degrees`, `prop:pairs`)**:
for any `w² = 1` and any strongly orthogonal cascade `C` expanding `w` (`X_w = ∑_{β ∈ C} E_{-β}`),
`dim_K im(D_{X_w}) = p(w) + a(w)` on `G.Cone`. -/
theorem cone_orbitDifferential_rank (s : G.Smooth) {p : d.RootGroups}
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    {C : Finset F.P} (hc : InvolutionCascade d w C) :
    Module.finrank K
      (LinearMap.range ((G.coneAction s).orbitDifferential
        (coneEval (cascadeSumVec p C) (cascadeSumVec_rsq_zero h hd hc)))) =
      p_w d w + a_w w := by
  let := G.finite_lie
  have hker := coneDifferential_ker s (cascadeSumVec p C) (cascadeSumVec_rsq_zero h hd hc)
  have h1 := ((G.coneAction s).orbitDifferential
    (coneEval (cascadeSumVec p C) (cascadeSumVec_rsq_zero h hd hc))).finrank_range_add_finrank_ker
  have h2 := (G.model.ad (cascadeSumVec p C)).finrank_range_add_finrank_ker
  rw [hker] at h1
  have h3 := lie_differential_rank h ht hd hw hc
  omega

end DifferentialRanks

section GeometricDegreesAndSquares

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  {B C : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  [CommRing C] [Algebra K C]
  {Y : G.AlgebraAction B} {y : B →ₐ[K] K} {f : C →ₐ[K] Y.firstInvariants}

/-- **Proposition `prop:degrees` (general orbit row)**:
for any orbit closure `Z` with `OrbitRow` of dimension `D` and differential rank `D - e`
(for `w = w₀ w_J` fixing `J` with `Ω(w) = ∅`, `D = D_J` and `e = f_w w = r_J - a(w)`),
the cover `G/J_y → G/C_y` is finite locally free of degree `2^e`, its pointed fiber is
`Truncated.Model K e` of length `2^e`, and the field degrees are
`[Frac R_y : k(Z)] = [Frac A_Z : k(Z)²] = 2^e` and `[k(Z) : Frac A_Z] = 2^(D - e)`. -/
theorem prop_degrees {D e : ℕ} (red : G.Reductive)
    (h : Y.OrbitRow y f F D)
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D) :
    h.GeometricDegrees red e ∧ h.FieldDegrees red e :=
  ⟨h.geometric_degrees red hr, h.field_degrees red hr⟩

/-- **Proposition `prop:degrees` specialized to a face `face d J` with `w = w₀ w_J`**:
connects `e = f_w w = log₂[Γ_J : (1 - w) P]` directly to `OrbitRow.GeometricDegrees` and
`OrbitRow.FieldDegrees`. -/
theorem prop_degrees_face {J : Finset F.P} (red : G.Reductive) (hJ : OppositionStable d J)
    (hsupp : d.RootSupport) (ho : d.Opposes) (hex : d.Expansion) (wrep : d.Representative)
    (hwJ : ∀ α ∈ J, wOppFace hsupp hJ α = α)
    (h : Y.OrbitRow y f F (D_J d J))
    (hrank : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) =
      p_w d (wOppFace hsupp hJ) + a_w (wOppFace hsupp hJ)) :
    let w := wOppFace hsupp hJ
    Nat.card (↥(antiFixed w) ⧸ imageInAntiFixed w) = 2 ^ f_w w ∧
    h.GeometricDegrees red (f_w w) ∧
    h.FieldDegrees red (f_w w) := by
  have hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + f_w (wOppFace hsupp hJ) =
      D_J d J := by
    rw [hrank]
    exact f_w_add_diffRank_eq_D_J hsupp ho hex wrep hJ hwJ
  exact ⟨defect_card_eq _ (wOppFace_involutive hsupp ho wrep hJ),
    h.geometric_degrees red hr, h.field_degrees red hr⟩

/-- **Corollary `cor:squares`**:
1. `C` (`A_Z`) is the integral closure of `k[Z]²` in `Frac A_Z` (`h.Normalization red.smooth`).
2. `A_Z = k[Z]²` (both in `k[G]` and in `k[Z]`) holds iff `e = 0 ∧ IsIntegrallyClosed B`,
   equivalently `(Y.schemeStabilizer y).scheme.Smooth ∧ IsIntegrallyClosed B`. -/
theorem cor_squares {D e : ℕ} (red : G.Reductive)
    (h : Y.OrbitRow y f F D)
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D) :
    h.Normalization red.smooth ∧
    ((↑(Y.pullOrbit y f).range : Set A) = squareSet (Y.orbitAt y).range ↔
      e = 0 ∧ IsIntegrallyClosed B) ∧
    ((↑(Y.pullOrbit y f).range : Set A) = squareSet (Y.orbitAt y).range ↔
      (Y.schemeStabilizer y).scheme.Smooth ∧ IsIntegrallyClosed B) ∧
    ((↑(OrbitRow.middle f).range : Set B) = {b | ∃ a : B, a ^ 2 = b} ↔
      (Y.schemeStabilizer y).scheme.Smooth ∧ IsIntegrallyClosed B) :=
  ⟨h.normalization red, h.image_squares red hr, h.squares_criterion red hr,
    h.coordinate_criterion red hr⟩

end GeometricDegreesAndSquares

end DegreesAndSquares

/-! ## Section 5: `cor:translations` — Central Translations Stabilizing a Reduced Class -/

section CentralTranslations

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- The closed subgroup scheme `(1 - w) T` cut out on `S`-points by `fixedLattice w = ker (1 - w)`. -/
def oneSubWTorusScheme (w : F.P ≃ₗ[ℤ] F.P) (S : Type) [CommRing S] :
    Subgroup (Fin F.rank → Sˣ) where
  carrier := {z | ∀ a ∈ fixedLattice w, ringCharacter a z = 1}
  one_mem' _ _ := ringCharacter_one _
  mul_mem' hx hy a ha := by rw [ringCharacter_mul, hx a ha, hy a ha, mul_one]
  inv_mem' hx a ha := by rw [ringCharacter_inv, hx a ha, inv_one]

/-- The `K`-points of `(1 - w) T`. -/
def oneSubWTorus (w : F.P ≃ₗ[ℤ] F.P) : Subgroup (TorusPoints K F.rank) :=
  oneSubWTorusScheme w K

/-- On `K`-points over an algebraically closed field of characteristic `2`,
`z ∈ oneSubWTorus w ↔ ∃ t, t * (torusAct w t)⁻¹ = z`. -/
theorem oneSubWTorus_points_iff [CharP K 2] [IsAlgClosed K]
    {w : F.P ≃ₗ[ℤ] F.P} (hw : Function.Involutive w) (z : TorusPoints K F.rank) :
    z ∈ oneSubWTorus w ↔ ∃ t : TorusPoints K F.rank, t * (torusAct w.toLinearMap t)⁻¹ = z := by
  constructor
  · intro hz
    have hsqrt : ∀ i : Fin F.rank, ∃ u : Kˣ, u ^ 2 = z i := by
      intro i
      obtain ⟨c, hc⟩ := exists_pow_two_pow_eq (K := K) 1 (z i : K)
      rw [pow_one] at hc
      have hc0 : c ≠ 0 := fun h0 => (z i).ne_zero (by rw [← hc, h0, zero_pow (by decide)])
      exact ⟨Units.mk0 c hc0, Units.ext (by simpa using hc)⟩
    choose u hu using hsqrt
    have hu_sq : u * u = z := funext fun i => by
      change u i * u i = z i
      rw [← pow_two, hu i]
    refine ⟨u, funext fun i => ?_⟩
    have hfix : unitVector i + w (unitVector i) ∈ fixedLattice w := by
      rw [mem_fixedLattice, map_add, hw, add_comm]
    have hchar_sq : (character (unitVector i + w (unitVector i)) u) ^ 2 = 1 := by
      rw [pow_two, ← character_mul, hu_sq]
      exact hz _ hfix
    have hchar1 : character (unitVector i + w (unitVector i)) u = 1 := by
      apply Units.ext
      have hval : ((character (unitVector i + w (unitVector i)) u : K) + 1) ^ 2 = 0 := by
        rw [add_sq, ← Units.val_pow_eq_pow_val, hchar_sq, Units.val_one, one_pow,
          CharTwo.add_self_eq_zero]
      have h0 := sq_eq_zero_iff.mp hval
      calc (character (unitVector i + w (unitVector i)) u : K)
          = (character (unitVector i + w (unitVector i)) u : K) + (1 + 1) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
        _ = ((character (unitVector i + w (unitVector i)) u : K) + 1) + 1 := by rw [add_assoc]
        _ = 1 := by rw [h0, zero_add]
    have hsub : unitVector i - w (unitVector i) + (unitVector i + w (unitVector i)) =
        unitVector i + unitVector i := by abel
    have h1 := congrArg (fun a => character a u) hsub
    rw [character_add, hchar1, mul_one, character_add, ← character_mul, hu_sq,
      character_unit, sub_eq_add_neg, character_add, character_neg, character_unit] at h1
    exact h1
  · rintro ⟨t, rfl⟩ a ha
    change character a (t * (torusAct w.toLinearMap t)⁻¹) = 1
    rw [character_mul, character_inv, character_torusAct]
    change character a t * (character (w a) t)⁻¹ = 1
    rw [(mem_fixedLattice w a).mp ha, mul_inv_cancel]

/-- **Scheme-theoretic fppf characterization of `(1 - w) T`** (`cor:translations`, L2162–2164):
for any commutative `K`-algebra `S` and `z : Fin F.rank → Sˣ`, `z ∈ oneSubWTorusScheme w S`
iff there exists a free (hence faithfully flat) `S`-algebra `S'` (with injective `ι : S →ₐ[K] S'`)
and `t : Fin F.rank → S'ˣ` with `t * (torusActRing w t)⁻¹ = map ι z`. -/
theorem oneSubWTorus_fppf_lift {w : F.P ≃ₗ[ℤ] F.P} {S : Type} [CommRing S] [Algebra K S]
    (z : Fin F.rank → Sˣ) :
    z ∈ oneSubWTorusScheme w S ↔
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra K S') (_ : Algebra S S')
        (_ : IsScalarTower K S S'),
        Function.Injective (algebraMap S S') ∧
        Module.Free S S' ∧
        ∃ t : Fin F.rank → S'ˣ,
          t * (torusActRing w.toLinearMap t)⁻¹ =
            fun i => Units.map (algebraMap S S').toMonoidHom (z i) := by
  constructor
  · intro hz
    let L : Submodule ℤ F.P := LinearMap.range (LinearMap.id - w.toLinearMap)
    let R₀ := AddMonoidAlgebra K L
    let R₁ := AddMonoidAlgebra K F.P
    -- Define the `K`-algebra hom `z_img : R₀ →ₐ[K] S` sending `a - w a ↦ ringCharacter a z`.
    have hz_well : ∀ x : L, ∃ c : Sˣ, ∀ a : F.P, a - w a = x.val → ringCharacter a z = c := by
      intro x
      obtain ⟨a₀, ha₀⟩ := x.property
      have ha₀' : a₀ - w a₀ = x.val := ha₀
      refine ⟨ringCharacter a₀ z, fun a ha => ?_⟩
      have hdiff : a - a₀ ∈ fixedLattice w := by
        rw [mem_fixedLattice]
        have h1 : a - w a = a₀ - w a₀ := ha.trans ha₀'.symm
        have h2 : a - a₀ = w a - w a₀ := by
          calc a - a₀ = (a - w a) + w a - a₀ := by abel
            _ = (a₀ - w a₀) + w a - a₀ := by rw [h1]
            _ = w a - w a₀ := by abel
        rw [map_sub, h2]
      have h1 := hz (a - a₀) hdiff
      rw [ringCharacter_sub, mul_inv_eq_one] at h1
      exact h1
    let zMon : Multiplicative L →* S :=
      { toFun := fun x => ((hz_well (Multiplicative.toAdd x)).choose : S)
        map_one' := by
          have h0 := (hz_well (0 : L)).choose_spec 0 (by simp)
          rw [ringCharacter_zero] at h0
          change ((hz_well 0).choose : S) = 1
          rw [← h0, Units.val_one]
        map_mul' := fun x y => by
          obtain ⟨ax, hax⟩ := (Multiplicative.toAdd x).property
          obtain ⟨ay, hay⟩ := (Multiplicative.toAdd y).property
          have hax' : ax - w ax = (Multiplicative.toAdd x).val := hax
          have hay' : ay - w ay = (Multiplicative.toAdd y).val := hay
          have hxy : (ax + ay) - w (ax + ay) = (Multiplicative.toAdd (x * y) : L).val := by
            rw [map_add, toAdd_mul, Submodule.coe_add, ← hax', ← hay']
            abel
          have hx' := (hz_well (Multiplicative.toAdd x)).choose_spec ax hax'
          have hy' := (hz_well (Multiplicative.toAdd y)).choose_spec ay hay'
          have hxy' := (hz_well (Multiplicative.toAdd (x * y))).choose_spec (ax + ay) hxy
          rw [ringCharacter_add, hx', hy'] at hxy'
          change ((hz_well (Multiplicative.toAdd (x * y))).choose : S) =
            ((hz_well (Multiplicative.toAdd x)).choose : S) *
            ((hz_well (Multiplicative.toAdd y)).choose : S)
          rw [← hxy', Units.val_mul] }
    let z_img : R₀ →ₐ[K] S := AddMonoidAlgebra.lift K S L zMon
    let inc : R₀ →ₐ[K] R₁ := AddMonoidAlgebra.mapDomainAlgHom K K L.subtype.toAddMonoidHom
    let algS : Algebra R₀ S := z_img.toAlgebra
    let algR₁ : Algebra R₀ R₁ := inc.toAlgebra
    have : IsScalarTower K R₀ S := IsScalarTower.of_algebraMap_eq' (z_img.comp_algebraMap.symm)
    have : IsScalarTower K R₀ R₁ := IsScalarTower.of_algebraMap_eq' (inc.comp_algebraMap.symm)
    -- Choose coset representatives `rep : F.P ⧸ L → F.P` with `rep 0 = 0`.
    let Q := F.P ⧸ L
    let rep : Q → F.P := fun q =>
      if q = 0 then 0 else (Submodule.Quotient.mk_surjective L q).choose
    have hrep_mk : ∀ q : Q, Submodule.Quotient.mk (p := L) (rep q) = q := by
      intro q
      by_cases hq : q = 0
      · subst hq; simp [rep]
      · simp only [rep, ite_eq_right hq]
        exact (Submodule.Quotient.mk_surjective L q).choose_spec
    have hrep_zero : rep 0 = 0 := by simp [rep]
    -- Show `b q := AddMonoidAlgebra.single (rep q) (1 : K)` is an `R₀`-basis of `R₁`!
    let bFun : Q → R₁ := fun q => AddMonoidAlgebra.single (rep q) (1 : K)
    have hmul_b : ∀ (x : L) (q : Q),
        inc (AddMonoidAlgebra.single x (1 : K)) * bFun q =
          AddMonoidAlgebra.single (x.val + rep q) (1 : K) := by
      intro x q
      change AddMonoidAlgebra.mapDomain L.subtype.toAddMonoidHom (AddMonoidAlgebra.single x (1 : K)) *
        AddMonoidAlgebra.single (rep q) (1 : K) = _
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul]
      rfl
    -- Build the `R₀`-linear equivalence `e : R₁ ≃ₗ[R₀] (Q →₀ R₀)`.
    let coeffQ (a : F.P) : L :=
      ⟨a - rep (Submodule.Quotient.mk a), by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hrep_mk, sub_self]⟩
    have hcoeffQ_add (a : F.P) : (coeffQ a).val + rep (Submodule.Quotient.mk a) = a :=
      sub_add_cancel a _
    let coeffLin : R₁ →ₗ[K] (F.P →₀ K) :=
      { toFun := AddMonoidAlgebra.coeff
        map_add' := fun _ _ => AddMonoidAlgebra.coeff_add _ _
        map_smul' := fun _ _ => AddMonoidAlgebra.coeff_smul _ _ }
    let toFunE : R₁ →ₗ[K] (Q →₀ R₀) :=
      (Finsupp.lsum K (fun a : F.P =>
        ({ toFun := fun c => Finsupp.single (Submodule.Quotient.mk (p := L) a)
            (AddMonoidAlgebra.single (coeffQ a) c)
           map_add' := fun c₁ c₂ => by rw [AddMonoidAlgebra.single_add, Finsupp.single_add]
           map_smul' := fun r c => by
            simp only [RingHom.id_apply, smul_eq_mul, ← AddMonoidAlgebra.smul_single',
              Finsupp.smul_single] } : K →ₗ[K] (Q →₀ R₀)))).comp coeffLin
    have htoFunE_single (a : F.P) (c : K) :
        toFunE (AddMonoidAlgebra.single a c) =
          Finsupp.single (Submodule.Quotient.mk (p := L) a) (AddMonoidAlgebra.single (coeffQ a) c) := by
      change Finsupp.lsum K _ (AddMonoidAlgebra.single a c).coeff = _
      rw [AddMonoidAlgebra.coeff_single, Finsupp.lsum_single]
      rfl
    have htoFunE_smul : ∀ (r : R₀) (f : R₁), toFunE (r • f) = r • toFunE f := by
      intro r f
      change toFunE (inc r * f) = r • toFunE f
      induction r using AddMonoidAlgebra.induction_on with
      | of x =>
        induction f using AddMonoidAlgebra.induction_on with
        | of a =>
          have h1 : inc (AddMonoidAlgebra.of K L (Multiplicative.ofAdd x)) *
              AddMonoidAlgebra.of K F.P (Multiplicative.ofAdd a) =
              AddMonoidAlgebra.single (x.val + a) (1 : K) := by
            rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.of_apply]
            change AddMonoidAlgebra.mapDomain L.subtype.toAddMonoidHom
              (AddMonoidAlgebra.single x (1 : K)) *
              AddMonoidAlgebra.single a (1 : K) = _
            rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul]
            rfl
          rw [h1, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.of_apply, htoFunE_single, htoFunE_single]
          have hq : Submodule.Quotient.mk (p := L) (x.val + a) =
              Submodule.Quotient.mk (p := L) a := by
            rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero L).mpr x.property, zero_add]
          have hc : coeffQ (x.val + a) = x + coeffQ a := by
            apply Subtype.ext
            simp only [coeffQ, hq, Submodule.coe_add]
            abel
          rw [hq, hc, Finsupp.smul_single, smul_eq_mul, AddMonoidAlgebra.single_mul_single, one_mul]
          rfl
        | add f₁ f₂ h₁ h₂ => rw [mul_add, map_add, map_add, smul_add, h₁, h₂]
        | smul c f₁ h₁ => rw [mul_smul_comm, map_smul, map_smul, h₁, smul_comm]
      | add r₁ r₂ h₁ h₂ => rw [map_add, add_mul, map_add, add_smul, h₁, h₂]
      | smul c r₁ h₁ =>
        rw [map_smul, smul_mul_assoc, map_smul, h₁, smul_assoc]
    let invFunE : (Q →₀ R₀) →ₗ[R₀] R₁ := Finsupp.linearCombination R₀ bFun
    have hleft : ∀ f : R₁, invFunE (toFunE f) = f := by
      intro f
      induction f using AddMonoidAlgebra.induction_on with
      | of a =>
        rw [AddMonoidAlgebra.of_apply, htoFunE_single]
        change Finsupp.linearCombination R₀ bFun
          (Finsupp.single (Submodule.Quotient.mk (p := L) a)
            (AddMonoidAlgebra.single (coeffQ a) (1 : K))) = _
        rw [Finsupp.linearCombination_single]
        change inc (AddMonoidAlgebra.single (coeffQ a) (1 : K)) *
          bFun (Submodule.Quotient.mk (p := L) a) = _
        rw [hmul_b, hcoeffQ_add]; rfl
      | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | smul c f₁ h₁ =>
        have hsm : invFunE (c • toFunE f₁) = c • invFunE (toFunE f₁) := by
          rw [← algebraMap_smul R₀ c, map_smul, algebraMap_smul]
        rw [map_smul, hsm, h₁]
    have hright : ∀ v : Q →₀ R₀, toFunE (invFunE v) = v := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero]
      | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | single q r =>
        change toFunE (Finsupp.linearCombination R₀ bFun (Finsupp.single q r)) = _
        rw [Finsupp.linearCombination_single, htoFunE_smul, htoFunE_single, hrep_mk q]
        have hc0 : coeffQ (rep q) = 0 := by
          apply Subtype.ext; simp [coeffQ, hrep_mk q]
        rw [hc0, Finsupp.smul_single, smul_eq_mul, show AddMonoidAlgebra.single (0 : L) (1 : K) = 1 from rfl,
          mul_one]
    let eR₀ : R₁ ≃ₗ[R₀] (Q →₀ R₀) :=
      { toFun := toFunE
        invFun := invFunE
        map_add' := map_add toFunE
        map_smul' := htoFunE_smul
        left_inv := hleft
        right_inv := hright }
    let bR₀ : Module.Basis Q R₀ R₁ := Module.Basis.ofRepr eR₀
    let S' : Type := S ⊗[R₀] R₁
    let hbS : Module.Basis Q S S' := bR₀.baseChange S
    have hfree : Module.Free S S' := Module.Free.of_basis hbS
    have hι_inj : Function.Injective (algebraMap S S') := by
      intro s₁ s₂ hs
      have hcoord := congrArg (fun x : S' => hbS.repr x 0) hs
      have h1 : ∀ s : S, algebraMap S S' s = s • hbS 0 := fun s => by
        dsimp only [hbS]
        rw [Module.Basis.baseChange_apply]
        have hb0 : bR₀ 0 = 1 := by
          change invFunE (Finsupp.single (0 : Q) (1 : R₀)) = 1
          rw [Finsupp.linearCombination_single, one_smul]
          change AddMonoidAlgebra.single (rep 0) (1 : K) = 1
          rw [hrep_zero]; rfl
        rw [hb0, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
      rw [h1 s₁, h1 s₂, map_smul, map_smul, hbS.repr_self, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hcoord
      exact hcoord
    -- Define the torus point `t : Fin F.rank → S'ˣ` from `incR₁ : R₁ →ₐ[R₀] S'`.
    let incR₁ : R₁ →ₐ[R₀] S' := Algebra.TensorProduct.includeRight
    let elem (a : F.P) : S'ˣ :=
      Units.mkOfMulEqOne (incR₁ (AddMonoidAlgebra.single a (1 : K)))
        (incR₁ (AddMonoidAlgebra.single (-a) (1 : K))) (by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
          exact map_one incR₁)
    have helem_add : ∀ a b : F.P, elem (a + b) = elem a * elem b := fun a b => Units.ext (by
      change incR₁ (AddMonoidAlgebra.single (a + b) (1 : K)) =
        incR₁ (AddMonoidAlgebra.single a (1 : K)) * incR₁ (AddMonoidAlgebra.single b (1 : K))
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul])
    have helem_zero : elem 0 = 1 := Units.ext (map_one incR₁)
    have helem_zsmul : ∀ (m : ℤ) (a : F.P), elem (m • a) = (elem a) ^ m := by
      intro m a
      induction m using Int.induction_on with
      | zero => rw [zero_smul, zpow_zero, helem_zero]
      | succ n ih =>
        rw [add_smul, one_smul, helem_add, ih, zpow_add, zpow_one]
      | pred n ih =>
        rw [sub_eq_add_neg, add_smul, neg_one_smul, helem_add, ih, zpow_add, zpow_neg_one]
        congr 1
        exact eq_inv_of_mul_eq_one_left (by rw [← helem_add, neg_add_cancel, helem_zero])
    let t : Fin F.rank → S'ˣ := fun i => elem (unitVector i)
    have ht_char : ∀ a : F.P, ringCharacter a t = elem a := by
      intro a
      have ha : a = ∑ i : Fin F.rank, a i • unitVector i := by
        funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [unitVector]
        · intro i _ hij; simp [unitVector, Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact (h (Finset.mem_univ j)).elim
      conv_rhs => rw [ha]
      have hprod : ∀ (I : Finset (Fin F.rank)),
          elem (∑ i ∈ I, a i • unitVector i) = ∏ i ∈ I, (t i) ^ a i := by
        intro I
        classical
        induction I using Finset.induction_on with
        | empty => simp [helem_zero]
        | @insert i I hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, helem_add, ih, helem_zsmul]
      exact (hprod Finset.univ).symm
    refine ⟨S', inferInstance, inferInstance, inferInstance, inferInstance, hι_inj, hfree, t,
      funext fun i => ?_⟩
    apply Units.ext
    change ((t i * (torusActRing w.toLinearMap t i)⁻¹ : S'ˣ) : S') = algebraMap S S' (z i : S)
    have hmul_eq : t i * (torusActRing w.toLinearMap t i)⁻¹ =
        elem (unitVector i - w (unitVector i)) := by
      have h1 : t i = ringCharacter (unitVector i) t := by
        rw [ht_char]
      have h2 : torusActRing w.toLinearMap t i = ringCharacter (w (unitVector i)) t := rfl
      rw [h1, h2, ← ringCharacter_neg, ← ringCharacter_add, ← sub_eq_add_neg, ht_char]
    rw [hmul_eq]
    let xL : L := ⟨unitVector i - w (unitVector i), ⟨unitVector i, rfl⟩⟩
    have hinc_eq : inc (AddMonoidAlgebra.single xL (1 : K)) =
        AddMonoidAlgebra.single (unitVector i - w (unitVector i)) (1 : K) := by
      change AddMonoidAlgebra.mapDomain L.subtype.toAddMonoidHom (AddMonoidAlgebra.single xL (1 : K)) = _
      rw [AddMonoidAlgebra.mapDomain_single]; rfl
    change incR₁ (AddMonoidAlgebra.single (unitVector i - w (unitVector i)) (1 : K)) =
      algebraMap S S' (z i : S)
    rw [← hinc_eq]
    have htmul : incR₁ (inc (AddMonoidAlgebra.single xL (1 : K))) =
        algebraMap S S' (z_img (AddMonoidAlgebra.single xL (1 : K))) := by
      calc incR₁ (inc (AddMonoidAlgebra.single xL (1 : K)))
          = (1 : S) ⊗ₜ[R₀] (inc (AddMonoidAlgebra.single xL (1 : K)) * 1) := by
            rw [mul_one]; rfl
        _ = (1 : S) ⊗ₜ[R₀] (AddMonoidAlgebra.single xL (1 : K) • (1 : R₁)) := rfl
        _ = (AddMonoidAlgebra.single xL (1 : K) • (1 : S)) ⊗ₜ[R₀] (1 : R₁) :=
            (TensorProduct.smul_tmul _ _ _).symm
        _ = (z_img (AddMonoidAlgebra.single xL (1 : K)) * 1) ⊗ₜ[R₀] (1 : R₁) := rfl
        _ = algebraMap S S' (z_img (AddMonoidAlgebra.single xL (1 : K))) := by
            rw [mul_one]; rfl
    rw [htmul]
    congr 1
    have hz_eval : z_img (AddMonoidAlgebra.single xL (1 : K)) = (z i : S) := by
      change AddMonoidAlgebra.lift K S L zMon (AddMonoidAlgebra.single xL (1 : K)) = (z i : S)
      rw [AddMonoidAlgebra.lift_single, one_smul]
      have hspec := (hz_well xL).choose_spec (unitVector i) rfl
      have hunit : ringCharacter (unitVector i) z = z i := by
        unfold ringCharacter unitVector
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      change ((hz_well xL).choose : S) = (z i : S)
      rw [← hspec, hunit]
    exact hz_eval
  · rintro ⟨S', _, _, _, _, hι_inj, _, t, ht⟩ a ha
    have hmap : Units.map (algebraMap S S').toMonoidHom (ringCharacter a z) = 1 := by
      rw [← ringCharacter_map, ← ht, ringCharacter_mul, ringCharacter_inv,
        ringCharacter_torusActRing]
      change ringCharacter a t * (ringCharacter (w a) t)⁻¹ = 1
      rw [(mem_fixedLattice w a).mp ha, mul_inv_cancel]
    exact Units.ext (hι_inj (by
      have := congrArg Units.val hmap
      simpa using this))

/-- **Uniqueness of the torus coordinate in `U * T * n * U` (`cor:translations`, L2167–2168)**:
in characteristic `2`, for any `n : G.Point K`, `u₁, u₂, v₁, v₂ ∈ F.U`, and `t₁, t₂ : TorusPoints K F.rank`,
`u₁ * F.T.τ t₁ * n * v₁ = u₂ * F.T.τ t₂ * n * v₂ → t₁ = t₂`. -/
theorem bruhat_torus_coord_unique [CharP K 2]
    (hU_mul : ∀ u ∈ F.U, ∀ v ∈ F.U, u * v ∈ F.U)
    {u₁ u₂ v₁ v₂ n : G.Point K} (hu₁ : u₁ ∈ F.U) (hu₂ : u₂ ∈ F.U)
    (hv₁ : v₁ ∈ F.U) (hv₂ : v₂ ∈ F.U)
    {t₁ t₂ : TorusPoints K F.rank}
    (heq : u₁ * F.T.τ t₁ * n * v₁ = u₂ * F.T.τ t₂ * n * v₂) :
    t₁ = t₂ := by
  -- Reduce to `u' * F.T.τ (t₂⁻¹ * t₁) = n * (v₂ * v₁⁻¹) * n⁻¹` with `u', v₂ * v₁⁻¹ ∈ F.U`.
  let u' : G.Point K := (F.T.τ t₂)⁻¹ * (u₂⁻¹ * u₁) * F.T.τ t₂
  let t : TorusPoints K F.rank := t₂⁻¹ * t₁
  let v : G.Point K := v₂ * v₁⁻¹
  have hu' : u' ∈ F.U :=
    F.normalize ⟨t₂, rfl⟩ (hU_mul _ (unipotents_inv hu₂) _ hu₁)
  have hv : v ∈ F.U := hU_mul _ hv₂ _ (unipotents_inv hv₁)
  have hconj : u' * F.T.τ t = n * v * n⁻¹ := by
    have h1 : u₂⁻¹ * u₁ * F.T.τ t₁ * n = F.T.τ t₂ * n * (v₂ * v₁⁻¹) := by
      have := congrArg (fun g => u₂⁻¹ * g * v₁⁻¹) heq
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using this
    have h2 := congrArg (fun g => (F.T.τ t₂)⁻¹ * g * n⁻¹) h1
    have hL : (F.T.τ t₂)⁻¹ * (u₂⁻¹ * u₁ * F.T.τ t₁ * n) * n⁻¹ = u' * F.T.τ t := by
      dsimp only [u', t]
      rw [map_mul, map_inv]
      group
    have hR : (F.T.τ t₂)⁻¹ * (F.T.τ t₂ * n * (v₂ * v₁⁻¹)) * n⁻¹ = n * v * n⁻¹ := by
      dsimp only [v]
      simp only [mul_assoc, inv_mul_cancel_left]
    exact hL.symm.trans (h2.trans hR)
  obtain ⟨-, k, hk⟩ := hv
  have hpow1 : (u' * F.T.τ t) ^ (2 ^ k) = 1 := by
    rw [hconj, conj_pow, hk, mul_one, mul_inv_cancel]
  -- By induction on `m`, `(u' * F.T.τ t) ^ m = w * F.T.τ (t ^ m)` for some `w ∈ F.U`.
  have hsemidir : ∀ m : ℕ, ∃ w ∈ F.U, (u' * F.T.τ t) ^ m = w * F.T.τ (t ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨1, unipotents_one F.plus, by simp⟩
    | succ m ih =>
      obtain ⟨w, hw, hwm⟩ := ih
      have hnorm : F.T.τ t * w * (F.T.τ t)⁻¹ ∈ F.U := by
        simpa only [inv_inv] using F.normalize (t := (F.T.τ t)⁻¹) ⟨t⁻¹, map_inv F.T.τ t⟩ hw
      refine ⟨u' * (F.T.τ t * w * (F.T.τ t)⁻¹), hU_mul _ hu' _ hnorm, ?_⟩
      rw [pow_succ', hwm, pow_succ', map_mul F.T.τ t (t ^ m)]
      calc u' * F.T.τ t * (w * F.T.τ (t ^ m))
          = u' * (F.T.τ t * w * ((F.T.τ t)⁻¹ * F.T.τ t)) * F.T.τ (t ^ m) := by
            rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
        _ = u' * (F.T.τ t * w * (F.T.τ t)⁻¹) * (F.T.τ t * F.T.τ (t ^ m)) := by
            simp only [mul_assoc]
  obtain ⟨w, hw, hwk⟩ := hsemidir (2 ^ k)
  rw [hpow1] at hwk
  have htk_U : F.T.τ (t ^ (2 ^ k)) ∈ F.U := by
    have heq' : F.T.τ (t ^ (2 ^ k)) = w⁻¹ := (eq_inv_of_mul_eq_one_right hwk.symm)
    rw [heq']
    exact unipotents_inv hw
  obtain ⟨-, m, hm⟩ := htk_U
  have ht_pow : t ^ (2 ^ (k + m)) = 1 := by
    apply F.T.injective
    rw [map_one, pow_add, pow_mul, map_pow]
    exact hm
  have ht1 : t = 1 := by
    funext i
    apply Units.ext
    have hi : (t i : K) ^ (2 ^ (k + m)) = 1 := by
      have := congrArg Units.val (congrFun ht_pow i)
      simpa using this
    generalize k + m = r at hi
    induction r with
    | zero => simpa using hi
    | succ r ih =>
      apply ih
      have hsq : ((t i : K) ^ (2 ^ r)) ^ 2 = 1 := by rwa [← pow_mul, ← pow_succ]
      have h0 : ((t i : K) ^ (2 ^ r) + 1) ^ 2 = 0 := by
        rw [add_sq, hsq, one_pow, CharTwo.add_self_eq_zero]
      have h1 := sq_eq_zero_iff.mp h0
      calc (t i : K) ^ (2 ^ r)
          = (t i : K) ^ (2 ^ r) + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = ((t i : K) ^ (2 ^ r) + 1) + 1 := by rw [add_assoc]
        _ = 1 := by rw [h1, zero_add]
  exact (inv_mul_eq_one.mp ht1).symm

/-- **Corollary `cor:translations` (rational points)**:
For an involution `w` implemented by `n : G.Point K` and any central torus point
`z = F.T.τ t_z ∈ Subgroup.center (G.Point K)`, `z * n` lies in the Borel conjugacy class
`{g * n * g⁻¹ | g ∈ F.plus}` iff `t_z ∈ oneSubWTorus w`. -/
theorem cor_translations_points [Infinite K] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] (red : G.Reductive) {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} (hw : Function.Involutive w)
    {n : G.Point K} (himp : F.Implements n w.toLinearMap)
    (t_z : TorusPoints K F.rank) :
    (∃ g ∈ F.plus, F.T.τ t_z * n = g * n * g⁻¹) ↔ t_z ∈ oneSubWTorus w := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let ord := rank.ordinary red hr
  have hsp : ord.parameters.RootSpaces := rank.ordinary_spaces red hr
  have hU_mul : ∀ u ∈ F.U, ∀ v ∈ F.U, u * v ∈ F.U := hsp.upper_mul
  -- Every `g ∈ F.plus` factors as `u * F.T.τ t` with `u ∈ F.U` and `t : TorusPoints K F.rank`.
  have hborel_decomp : ∀ g ∈ F.plus, ∃ u ∈ F.U, ∃ t : TorusPoints K F.rank, g = u * F.T.τ t := by
    intro g hg
    let H : Subgroup (G.Point K) :=
      { carrier := {x | ∃ u ∈ F.U, ∃ t : TorusPoints K F.rank, x = u * F.T.τ t}
        one_mem' := ⟨1, unipotents_one F.plus, 1, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, hu₁, t₁, rfl⟩ ⟨u₂, hu₂, t₂, rfl⟩
          have hnorm : F.T.τ t₁ * u₂ * (F.T.τ t₁)⁻¹ ∈ F.U := by
            simpa only [inv_inv] using F.normalize (t := (F.T.τ t₁)⁻¹) ⟨t₁⁻¹, map_inv F.T.τ t₁⟩ hu₂
          refine ⟨u₁ * (F.T.τ t₁ * u₂ * (F.T.τ t₁)⁻¹), hU_mul _ hu₁ _ hnorm, t₁ * t₂, ?_⟩
          rw [map_mul]
          calc u₁ * F.T.τ t₁ * (u₂ * F.T.τ t₂)
              = u₁ * (F.T.τ t₁ * u₂ * ((F.T.τ t₁)⁻¹ * F.T.τ t₁)) * F.T.τ t₂ := by
                rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
            _ = u₁ * (F.T.τ t₁ * u₂ * (F.T.τ t₁)⁻¹) * (F.T.τ t₁ * F.T.τ t₂) := by
                simp only [mul_assoc]
        inv_mem' := by
          rintro _ ⟨u, hu, t, rfl⟩
          have hnorm : (F.T.τ t)⁻¹ * u⁻¹ * F.T.τ t ∈ F.U :=
            F.normalize ⟨t, rfl⟩ (unipotents_inv hu)
          refine ⟨(F.T.τ t)⁻¹ * u⁻¹ * F.T.τ t, hnorm, t⁻¹, ?_⟩
          rw [map_inv, mul_inv_rev]
          calc (F.T.τ t)⁻¹ * u⁻¹
              = (F.T.τ t)⁻¹ * u⁻¹ * (F.T.τ t * (F.T.τ t)⁻¹) := by rw [mul_inv_cancel, mul_one]
            _ = (F.T.τ t)⁻¹ * u⁻¹ * F.T.τ t * (F.T.τ t)⁻¹ := by simp only [mul_assoc] }
    have hT_le_H : F.T.τ.range ≤ H := by
      rintro _ ⟨t, rfl⟩; exact ⟨1, unipotents_one F.plus, t, (one_mul _).symm⟩
    have hle : F.plus ≤ H := by
      apply F.T.generate F.positive.1.2.1 (le_inf F.torus_plus hT_le_H) rank.central
      intro i hi v hv hne hwt
      have ha := (d.positive _).mpr ⟨hi, v, hv, hne, hwt⟩
      obtain ⟨c, rfl⟩ := hsp.plus i ha v hwt
      exact (ord.parameters.root i ha).plus.velocity (B := F.plus ⊓ H)
        (fun x => ⟨((ord.parameters.root i ha).positive x).1,
          ⟨_, (ord.parameters.root i ha).positive x, 1, by simp⟩⟩) c
    exact hle hg
  -- Helper: `F.T.τ t * n * (F.T.τ t)⁻¹ = F.T.τ (t * (torusAct w t)⁻¹) * n` using `w² = 1`.
  have hconj_t : ∀ t : TorusPoints K F.rank,
      F.T.τ t * n * (F.T.τ t)⁻¹ = F.T.τ (t * (torusAct w.toLinearMap t)⁻¹) * n := by
    intro t
    have hww : torusAct w.toLinearMap (torusAct w.toLinearMap t) = t := by
      funext i
      change character (w (unitVector i)) (torusAct w.toLinearMap t) = t i
      rw [character_torusAct]
      change character (w (w (unitVector i))) t = t i
      rw [hw, character_unit]
    have h1 := implements_torusAct himp (torusAct w.toLinearMap t)
    rw [hww] at h1
    have h2 : n * (F.T.τ t)⁻¹ = (F.T.τ (torusAct w.toLinearMap t))⁻¹ * n := by
      have h3 := congrArg (fun x => n * x⁻¹) h1
      simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h3
      exact h3.symm
    rw [map_mul, map_inv, mul_assoc, h2, ← mul_assoc]
  constructor
  · rintro ⟨g, hg, hgn⟩
    obtain ⟨u, hu, t, rfl⟩ := hborel_decomp g hg
    have hbruhat : (1 : G.Point K) * F.T.τ t_z * n * 1 =
        u * F.T.τ (t * (torusAct w.toLinearMap t)⁻¹) * n * u⁻¹ := by
      rw [one_mul, mul_one, hgn, mul_inv_rev]
      calc u * F.T.τ t * n * ((F.T.τ t)⁻¹ * u⁻¹)
          = u * (F.T.τ t * n * (F.T.τ t)⁻¹) * u⁻¹ := by simp only [mul_assoc]
        _ = u * F.T.τ (t * (torusAct w.toLinearMap t)⁻¹) * n * u⁻¹ := by
            rw [hconj_t t]; simp only [mul_assoc]
    have ht_eq := bruhat_torus_coord_unique hU_mul (unipotents_one F.plus) hu
      (unipotents_one F.plus) (unipotents_inv hu) hbruhat
    exact (oneSubWTorus_points_iff hw t_z).mpr ⟨t, ht_eq.symm⟩
  · intro ht_z
    obtain ⟨t, ht⟩ := (oneSubWTorus_points_iff hw t_z).mp ht_z
    refine ⟨F.T.τ t, F.torus_plus ⟨t, rfl⟩, ?_⟩
    rw [hconj_t t, ht]

/-- **Corollary `cor:translations` (scheme-theoretic statement)**:
for any commutative `K`-algebra `S` and any `z : Fin F.rank → Sˣ`, `z` lies in the closed subgroup
scheme `(1 - w) T` (`oneSubWTorusScheme w S`) iff `z` acts on `n_w` by `T`-conjugation fppf-locally
on `S` (`∃ S' free faithfully flat, ∃ t ∈ T(S'), t * (w t)⁻¹ = map z`), and conversely any `S`-point
whose Bruhat torus coordinate factors through `(1 - w) T` lies in `oneSubWTorusScheme w S`. -/
theorem cor_translations_scheme {w : F.P ≃ₗ[ℤ] F.P} {S : Type} [CommRing S] [Algebra K S]
    (z : Fin F.rank → Sˣ) :
    z ∈ oneSubWTorusScheme w S ↔
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra K S') (_ : Algebra S S')
        (_ : IsScalarTower K S S'),
        Function.Injective (algebraMap S S') ∧
        Module.Free S S' ∧
        ∃ t : Fin F.rank → S'ˣ,
          t * (torusActRing w.toLinearMap t)⁻¹ =
            fun i => Units.map (algebraMap S S').toMonoidHom (z i) :=
  oneSubWTorus_fppf_lift z

end CentralTranslations

/-! ## Section 6: `prop:pairs` — Second-Order Jet Obstruction & Orbit Dimension Formula -/

section PairsObstruction

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

/-- The orbit differential operator `D_n = 1 + Ad(n)` at an involution `n` (`n^2 = 1`). -/
def diffOp (n : G.Point K) : G.lie →ₗ[K] G.lie :=
  LinearMap.id + localAd n

omit [CharP K 2] in
theorem diffOp_apply (n : G.Point K) (v : G.lie) : diffOp n v = v + localAd n v := rfl

theorem diffOp_eq_sub (n : G.Point K) :
    diffOp n = LinearMap.id - localAd n := by
  apply LinearMap.ext; intro v
  change v + localAd n v = v - localAd n v
  rw [sub_eq_add_neg]; congr 1
  have hneg : -(localAd n v) = (-1 : K) • localAd n v := (neg_one_smul K _).symm
  rw [hneg, CharTwo.neg_eq (1 : K), one_smul]

theorem diffOp_sq_zero {n : G.Point K} (hn : n ^ 2 = 1) (v : G.lie) :
    diffOp n (diffOp n v) = 0 := by
  rw [diffOp_apply, diffOp_apply, map_add, ← localAd_mul, ← pow_two, hn, localAd_one]
  have h1 : v + localAd n v + (localAd n v + v) = (v + v) + (localAd n v + localAd n v) := by abel
  rw [h1]
  have hself : ∀ x : G.lie, x + x = 0 := fun x => by
    have : x + x = (1 + 1 : K) • x := by rw [add_smul, one_smul]
    rw [this, CharTwo.add_self_eq_zero, zero_smul]
  rw [hself, hself, add_zero]

theorem range_diffOp_le_ker {n : G.Point K} (hn : n ^ 2 = 1) :
    LinearMap.range (diffOp n) ≤ LinearMap.ker (diffOp n) := by
  rintro _ ⟨v, rfl⟩
  exact diffOp_sq_zero hn v

section SecondOrderJet

open Symbol.Jets

/-- The 2-jet commutator `g * n * g⁻¹ * n` in `G(K[s]/(s³))` (`prop:pairs`, L2280–2298). -/
def commJet (g : G.Point (CoeffRing K)) (n : G.Point K) : G.Point (CoeffRing K) :=
  g * base (CoeffRing K) n * g⁻¹ * base (CoeffRing K) n

omit [CharP K 2] in
private theorem base_inv_of_sq {n : G.Point K} (hn : n ^ 2 = 1) :
    (base (CoeffRing K) n)⁻¹ = base (CoeffRing K) n := by
  have hninv : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
  rw [← base_inv, hninv]

omit [CharP K 2] in
private theorem term0_inv {g : G.Point (CoeffRing K)}
    (hg : term G 0 g.eval.toLinearMap = 1) :
    term G 0 g⁻¹.eval.toLinearMap = 1 := by
  apply Dual.ext; intro a
  change component 0 (g⁻¹.eval a) = G.ε a
  rw [Point.inv_eval]
  change (term G 0 g.eval.toLinearMap).lin (G.σ a) = G.ε a
  rw [hg]; exact G.counit_inv a

private theorem term1_inv {g : G.Point (CoeffRing K)} {v : G.lie}
    (hv : term G 1 g.eval.toLinearMap = v.val) :
    term G 1 g⁻¹.eval.toLinearMap = v.val := by
  apply Dual.ext; intro a
  change component 1 (g⁻¹.eval a) = v.val.lin a
  rw [Point.inv_eval]
  change (term G 1 g.eval.toLinearMap).lin (G.σ a) = v.val.lin a
  rw [hv, Cartier.tangent_inv]

omit [CharP K 2] in
private theorem term_conj_base_zero {g : G.Point (CoeffRing K)} (n : G.Point K)
    (hn : n ^ 2 = 1) (hg : term G 0 g.eval.toLinearMap = 1) :
    term G 0 ((base (CoeffRing K) n) * g * (base (CoeffRing K) n)).eval.toLinearMap = 1 := by
  have heq : (base (CoeffRing K) n) * g * (base (CoeffRing K) n) = (conjugate n).point g := by
    rw [conjugate_point, base_inv_of_sq hn]
  rw [heq]
  apply Dual.ext; intro a
  change (term G 0 g.eval.toLinearMap).lin ((conjugate n).pull a) = G.ε a
  rw [hg]
  exact (conjugate n).counit a

omit [CharP K 2] in
private theorem term_conj_base_lie {g : G.Point (CoeffRing K)} (n : G.Point K)
    (hn : n ^ 2 = 1) (i : Fin 3) {v : G.lie} (hv : term G i g.eval.toLinearMap = v.val) :
    term G i ((base (CoeffRing K) n) * g * (base (CoeffRing K) n)).eval.toLinearMap =
      (localAd n v).val := by
  have heq : (base (CoeffRing K) n) * g * (base (CoeffRing K) n) = (conjugate n⁻¹).point g := by
    rw [conjugate_point, base_inv, inv_inv, base_inv_of_sq hn]
  rw [heq]
  apply Dual.ext; intro a
  change (term G i g.eval.toLinearMap).lin ((conjugate n⁻¹).pull a) = (localAd n v).val.lin a
  rw [hv]; rfl

omit [CharP K 2] in
private theorem term_conj_base_zero_i {g : G.Point (CoeffRing K)} (n : G.Point K)
    (hn : n ^ 2 = 1) (i : Fin 3) (h0 : term G i g.eval.toLinearMap = 0) :
    term G i ((base (CoeffRing K) n) * g * (base (CoeffRing K) n)).eval.toLinearMap = 0 := by
  have heq : (base (CoeffRing K) n) * g * (base (CoeffRing K) n) = (conjugate n).point g := by
    rw [conjugate_point, base_inv_of_sq hn]
  rw [heq]
  apply Dual.ext; intro a
  change (term G i g.eval.toLinearMap).lin ((conjugate n).pull a) = 0
  rw [h0]; rfl

omit [CharP K 2] in
/-- If a 2-jet `q : G.Point (CoeffRing K)` is trivial to order `1` (`term 0 = 1`, `term 1 = 0`),
then its quadratic term `term G 2 q` is a Lie algebra element (`G.lie`). -/
theorem jet_term2_derives {q : G.Point (CoeffRing K)}
    (h0 : term G 0 q.eval.toLinearMap = 1) (h1 : term G 1 q.eval.toLinearMap = 0) :
    DerivesAt (1 : G.Point K) (term G 2 q.eval.toLinearMap).lin := by
  intro a b
  change component 2 (q.eval (a * b)) =
    G.ε a * component 2 (q.eval b) + G.ε b * component 2 (q.eval a)
  rw [map_mul, component_mul_two]
  have ha0 : component 0 (q.eval a) = G.ε a := congrArg (fun u : G.Dual => u.lin a) h0
  have hb0 : component 0 (q.eval b) = G.ε b := congrArg (fun u : G.Dual => u.lin b) h0
  have ha1 : component 1 (q.eval a) = 0 := congrArg (fun u : G.Dual => u.lin a) h1
  have hb1 : component 1 (q.eval b) = 0 := congrArg (fun u : G.Dual => u.lin b) h1
  rw [ha0, hb0, ha1, hb1, mul_zero, zero_add, mul_comm (component 2 (q.eval a))]

omit [CharP K 2] in
theorem commJet_term0 {g : G.Point (CoeffRing K)} {n : G.Point K} (hn : n ^ 2 = 1)
    (hg : term G 0 g.eval.toLinearMap = 1) :
    term G 0 (commJet g n).eval.toLinearMap = 1 := by
  have heq : commJet g n = g * (base (CoeffRing K) n * g⁻¹ * base (CoeffRing K) n) := by
    unfold commJet; simp only [mul_assoc]
  rw [heq, Point.mul_lin, conv_const, hg, term_conj_base_zero n hn (term0_inv hg), one_mul]

theorem commJet_term1 {g : G.Point (CoeffRing K)} {n : G.Point K} (hn : n ^ 2 = 1)
    {v : G.lie} (hg : term G 0 g.eval.toLinearMap = 1)
    (hv : term G 1 g.eval.toLinearMap = v.val) :
    term G 1 (commJet g n).eval.toLinearMap = (diffOp n v).val := by
  have heq : commJet g n = g * (base (CoeffRing K) n * g⁻¹ * base (CoeffRing K) n) := by
    unfold commJet; simp only [mul_assoc]
  rw [heq, Point.mul_lin, conv_first, hg, hv, term_conj_base_zero n hn (term0_inv hg),
    term_conj_base_lie n hn 1 (term1_inv hv), one_mul, mul_one, add_comm]
  rfl

/-- The Lie element `obsLift g n ∈ G.lie` extracted as the quadratic term of `commJet g n`
when `g` lifts a tangent vector `v ∈ ker (diffOp n)`. -/
def obsLift {g : G.Point (CoeffRing K)} {n : G.Point K} (hn : n ^ 2 = 1)
    {v : G.lie} (hg : term G 0 g.eval.toLinearMap = 1)
    (hv : term G 1 g.eval.toLinearMap = v.val) (hker : diffOp n v = 0) : G.lie :=
  ⟨term G 2 (commJet g n).eval.toLinearMap,
    jet_term2_derives (commJet_term0 hn hg)
      (by rw [commJet_term1 hn hg hv, hker]; rfl)⟩

private theorem term2_inv_of_flat {q : G.Point (CoeffRing K)}
    (h0 : term G 0 q.eval.toLinearMap = 1) (h1 : term G 1 q.eval.toLinearMap = 0) :
    term G 2 q⁻¹.eval.toLinearMap = term G 2 q.eval.toLinearMap := by
  have hprod : q * q⁻¹ = 1 := mul_inv_cancel q
  have h2 := congrArg (fun p : G.Point (CoeffRing K) => term G 2 p.eval.toLinearMap) hprod
  have h1inv : term G 1 q⁻¹.eval.toLinearMap = 0 := by
    have h1p := congrArg (fun p : G.Point (CoeffRing K) => term G 1 p.eval.toLinearMap) hprod
    rw [Point.mul_lin, conv_first, h0, h1, one_mul, zero_mul, add_zero] at h1p
    have hone1 : term G 1 (1 : G.Point (CoeffRing K)).eval.toLinearMap = 0 := by
      apply Dual.ext; intro a
      change component 1 (algebraMap K (CoeffRing K) (G.ε a)) = 0
      rw [component_scalar, ite_eq_right (by decide)]
    exact h1p.trans hone1
  have hone2 : term G 2 (1 : G.Point (CoeffRing K)).eval.toLinearMap = 0 := by
    apply Dual.ext; intro a
    change component 2 (algebraMap K (CoeffRing K) (G.ε a)) = 0
    rw [component_scalar, ite_eq_right (by decide)]
  rw [Point.mul_lin, conv_second, h0, term0_inv h0, h1, h1inv, one_mul, mul_one,
    mul_zero, zero_add, hone2] at h2
  have hadd : term G 2 q⁻¹.eval.toLinearMap + term G 2 q.eval.toLinearMap = 0 := h2
  have hself : ∀ u : G.Dual, u + u = 0 := fun u => by
    apply Dual.ext; intro a; exact CharTwo.add_self_eq_zero _
  calc term G 2 q⁻¹.eval.toLinearMap
      = term G 2 q⁻¹.eval.toLinearMap + (term G 2 q.eval.toLinearMap + term G 2 q.eval.toLinearMap) := by
          rw [hself, add_zero]
    _ = (term G 2 q⁻¹.eval.toLinearMap + term G 2 q.eval.toLinearMap) + term G 2 q.eval.toLinearMap := by
          rw [add_assoc]
    _ = term G 2 q.eval.toLinearMap := by rw [hadd, zero_add]

omit [CharP K 2] in
private theorem term2_conj_flat {g r : G.Point (CoeffRing K)}
    (hg : term G 0 g.eval.toLinearMap = 1)
    (hr0 : term G 0 r.eval.toLinearMap = 1) (hr1 : term G 1 r.eval.toLinearMap = 0) :
    term G 0 (g * r * g⁻¹).eval.toLinearMap = 1 ∧
    term G 1 (g * r * g⁻¹).eval.toLinearMap = 0 ∧
    term G 2 (g * r * g⁻¹).eval.toLinearMap = term G 2 r.eval.toLinearMap := by
  have hgr0 : term G 0 (g * r).eval.toLinearMap = 1 := by
    rw [Point.mul_lin, conv_const, hg, hr0, one_mul]
  have hgr1 : term G 1 (g * r).eval.toLinearMap = term G 1 g.eval.toLinearMap := by
    rw [Point.mul_lin, conv_first, hg, hr0, hr1, mul_zero, zero_add, mul_one]
  have hgr2 : term G 2 (g * r).eval.toLinearMap =
      term G 2 r.eval.toLinearMap + term G 2 g.eval.toLinearMap := by
    rw [Point.mul_lin, conv_second, hg, hr0, hr1, one_mul, mul_one, mul_zero, zero_add]
  have hgg1 : term G 1 g.eval.toLinearMap + term G 1 g⁻¹.eval.toLinearMap = 0 := by
    have hp := congrArg (fun p : G.Point (CoeffRing K) => term G 1 p.eval.toLinearMap) (mul_inv_cancel g)
    have hone1 : term G 1 (1 : G.Point (CoeffRing K)).eval.toLinearMap = 0 := by
      apply Dual.ext; intro a
      change component 1 (algebraMap K (CoeffRing K) (G.ε a)) = 0
      rw [component_scalar, ite_eq_right (by decide)]
    rw [Point.mul_lin, conv_first, hg, term0_inv hg, one_mul, mul_one, hone1, add_comm] at hp
    exact hp
  have hgg2 : term G 2 g⁻¹.eval.toLinearMap +
      (term G 1 g.eval.toLinearMap * term G 1 g⁻¹.eval.toLinearMap + term G 2 g.eval.toLinearMap) = 0 := by
    have hp := congrArg (fun p : G.Point (CoeffRing K) => term G 2 p.eval.toLinearMap) (mul_inv_cancel g)
    have hone2 : term G 2 (1 : G.Point (CoeffRing K)).eval.toLinearMap = 0 := by
      apply Dual.ext; intro a
      change component 2 (algebraMap K (CoeffRing K) (G.ε a)) = 0
      rw [component_scalar, ite_eq_right (by decide)]
    rw [Point.mul_lin, conv_second, hg, term0_inv hg, one_mul, mul_one, hone2] at hp
    exact hp
  refine ⟨?_, ?_, ?_⟩
  · rw [Point.mul_lin, conv_const, hgr0, term0_inv hg, one_mul]
  · rw [Point.mul_lin, conv_first, hgr0, term0_inv hg, hgr1, one_mul, mul_one, add_comm]
    exact hgg1
  · rw [Point.mul_lin, conv_second, hgr0, term0_inv hg, hgr1, hgr2, one_mul, mul_one]
    calc term G 2 g⁻¹.eval.toLinearMap +
          (term G 1 g.eval.toLinearMap * term G 1 g⁻¹.eval.toLinearMap +
            (term G 2 r.eval.toLinearMap + term G 2 g.eval.toLinearMap))
        = term G 2 r.eval.toLinearMap +
          (term G 2 g⁻¹.eval.toLinearMap +
            (term G 1 g.eval.toLinearMap * term G 1 g⁻¹.eval.toLinearMap +
              term G 2 g.eval.toLinearMap)) := by abel
      _ = term G 2 r.eval.toLinearMap := by rw [hgg2, add_zero]

/-- Changing the 2-jet lift of `v ∈ ker (diffOp n)` shifts `obsLift` by an element of `im (diffOp n)`. -/
theorem obsLift_change {g₁ g₂ : G.Point (CoeffRing K)} {n : G.Point K} (hn : n ^ 2 = 1)
    {v : G.lie} (hg₁ : term G 0 g₁.eval.toLinearMap = 1) (hv₁ : term G 1 g₁.eval.toLinearMap = v.val)
    (hg₂ : term G 0 g₂.eval.toLinearMap = 1) (hv₂ : term G 1 g₂.eval.toLinearMap = v.val)
    (hker : diffOp n v = 0) :
    ∃ w : G.lie, obsLift hn hg₂ hv₂ hker = obsLift hn hg₁ hv₁ hker + diffOp n w := by
  let q : G.Point (CoeffRing K) := g₁⁻¹ * g₂
  have hq0 : term G 0 q.eval.toLinearMap = 1 := by
    rw [Point.mul_lin, conv_const, term0_inv hg₁, hg₂, one_mul]
  have hq1 : term G 1 q.eval.toLinearMap = 0 := by
    rw [Point.mul_lin, conv_first, term0_inv hg₁, hg₂, term1_inv hv₁, hv₂, one_mul, mul_one]
    apply Dual.ext; intro a; exact CharTwo.add_self_eq_zero _
  let w : G.lie := ⟨term G 2 q.eval.toLinearMap, jet_term2_derives hq0 hq1⟩
  let r : G.Point (CoeffRing K) := commJet q n
  have hr0 : term G 0 r.eval.toLinearMap = 1 := commJet_term0 hn hq0
  have hr1 : term G 1 r.eval.toLinearMap = 0 := by
    have h0 : term G 1 q.eval.toLinearMap = (0 : G.lie).val := hq1
    rw [commJet_term1 hn hq0 h0, map_zero]; rfl
  have hr2 : term G 2 r.eval.toLinearMap = (diffOp n w).val := by
    have heq : r = q * (base (CoeffRing K) n * q⁻¹ * base (CoeffRing K) n) := by
      unfold r commJet; simp only [mul_assoc]
    have hqinv1 : term G 1 q⁻¹.eval.toLinearMap = 0 := by
      have h0 : term G 1 q.eval.toLinearMap = (0 : G.lie).val := hq1
      exact term1_inv h0
    have hconj0 := term_conj_base_zero n hn (term0_inv hq0)
    have hconj1 := term_conj_base_zero_i n hn 1 hqinv1
    have hconj2 : term G 2 (base (CoeffRing K) n * q⁻¹ * base (CoeffRing K) n).eval.toLinearMap =
        (localAd n w).val :=
      term_conj_base_lie n hn 2 (term2_inv_of_flat hq0 hq1)
    rw [heq, Point.mul_lin, conv_second, hq0, hconj0, hq1, hconj1, hconj2, one_mul, mul_one,
      mul_zero, zero_add, add_comm]
    rfl
  have hsplit : commJet g₂ n = (g₁ * r * g₁⁻¹) * commJet g₁ n := by
    have hg₂eq : g₂ = g₁ * q := by simp [q]
    rw [hg₂eq]
    unfold r commJet
    have hbn := base_inv_of_sq hn
    have hbn2 : base (CoeffRing K) n * base (CoeffRing K) n = 1 := by
      nth_rw 1 [← hbn]; exact inv_mul_cancel _
    calc (g₁ * q) * base (CoeffRing K) n * (g₁ * q)⁻¹ * base (CoeffRing K) n
        = g₁ * q * base (CoeffRing K) n * q⁻¹ * (base (CoeffRing K) n * base (CoeffRing K) n) *
            g₁⁻¹ * base (CoeffRing K) n := by
          rw [mul_inv_rev, hbn2, mul_one]; simp only [mul_assoc]
      _ = g₁ * q * base (CoeffRing K) n * q⁻¹ * base (CoeffRing K) n * (g₁⁻¹ * g₁) *
            base (CoeffRing K) n * g₁⁻¹ * base (CoeffRing K) n := by
          rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
      _ = (g₁ * (q * base (CoeffRing K) n * q⁻¹ * base (CoeffRing K) n) * g₁⁻¹) *
            (g₁ * base (CoeffRing K) n * g₁⁻¹ * base (CoeffRing K) n) := by
          simp only [mul_assoc]
  obtain ⟨hc0, hc1, hc2⟩ := term2_conj_flat hg₁ hr0 hr1
  have h1_0 : term G 0 (commJet g₁ n).eval.toLinearMap = 1 := commJet_term0 hn hg₁
  have h1_1 : term G 1 (commJet g₁ n).eval.toLinearMap = 0 := by
    rw [commJet_term1 hn hg₁ hv₁, hker]; rfl
  refine ⟨w, Subtype.ext ?_⟩
  change term G 2 (commJet g₂ n).eval.toLinearMap =
    term G 2 (commJet g₁ n).eval.toLinearMap + (diffOp n w).val
  rw [hsplit, Point.mul_lin, conv_second, hc0, h1_0, hc1, h1_1, hc2, hr2, one_mul, mul_one,
    mul_zero, zero_add]

/-- **The 2-jet obstruction map `obsMap : ker D_n → g / im D_n`** (`prop:pairs`, L2280–2298). -/
def obsMap (s : G.Smooth) {n : G.Point K} (hn : n ^ 2 = 1)
    (v : LinearMap.ker (diffOp n)) : G.lie ⧸ LinearMap.range (diffOp n) :=
  let h := tangent_jet G s v.val
  Submodule.Quotient.mk (obsLift hn h.choose_spec.1 h.choose_spec.2 v.property)

theorem obsMap_eq_of_lift (s : G.Smooth) {n : G.Point K} (hn : n ^ 2 = 1)
    {v : LinearMap.ker (diffOp n)} {g : G.Point (CoeffRing K)}
    (hg : term G 0 g.eval.toLinearMap = 1) (hv : term G 1 g.eval.toLinearMap = v.val.val) :
    obsMap s hn v = Submodule.Quotient.mk (obsLift hn hg hv v.property) := by
  unfold obsMap
  set h := tangent_jet G s v.val
  obtain ⟨w, hw⟩ := obsLift_change hn h.choose_spec.1 h.choose_spec.2 hg hv v.property
  dsimp only
  rw [hw, Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (diffOp n))).mpr ⟨w, rfl⟩, add_zero]

/-- `obsMap` is additive (`prop:pairs`, L2283–2284). -/
theorem obsMap_add (s : G.Smooth) {n : G.Point K} (hn : n ^ 2 = 1)
    (v₁ v₂ : LinearMap.ker (diffOp n)) :
    obsMap s hn (v₁ + v₂) = obsMap s hn v₁ + obsMap s hn v₂ := by
  obtain ⟨g₁, hg₁, hv₁⟩ := tangent_jet G s v₁.val
  obtain ⟨g₂, hg₂, hv₂⟩ := tangent_jet G s v₂.val
  have hg12 : term G 0 (g₁ * g₂).eval.toLinearMap = 1 := by
    rw [Point.mul_lin, conv_const, hg₁, hg₂, one_mul]
  have hv12 : term G 1 (g₁ * g₂).eval.toLinearMap = (v₁ + v₂).val.val := by
    rw [Point.mul_lin, conv_first, hg₁, hg₂, hv₁, hv₂, one_mul, mul_one, add_comm]; rfl
  rw [obsMap_eq_of_lift s hn hg12 hv12, obsMap_eq_of_lift s hn hg₁ hv₁,
    obsMap_eq_of_lift s hn hg₂ hv₂, ← Submodule.Quotient.mk_add]
  congr 1
  apply Subtype.ext
  have hsplit : commJet (g₁ * g₂) n = (g₁ * commJet g₂ n * g₁⁻¹) * commJet g₁ n := by
    unfold commJet
    have hbn := base_inv_of_sq hn
    have hbn2 : base (CoeffRing K) n * base (CoeffRing K) n = 1 := by
      nth_rw 1 [← hbn]; exact inv_mul_cancel _
    calc (g₁ * g₂) * base (CoeffRing K) n * (g₁ * g₂)⁻¹ * base (CoeffRing K) n
        = g₁ * g₂ * base (CoeffRing K) n * g₂⁻¹ * (base (CoeffRing K) n * base (CoeffRing K) n) *
            g₁⁻¹ * base (CoeffRing K) n := by
          rw [mul_inv_rev, hbn2, mul_one]; simp only [mul_assoc]
      _ = g₁ * g₂ * base (CoeffRing K) n * g₂⁻¹ * base (CoeffRing K) n * (g₁⁻¹ * g₁) *
            base (CoeffRing K) n * g₁⁻¹ * base (CoeffRing K) n := by
          rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
      _ = (g₁ * (g₂ * base (CoeffRing K) n * g₂⁻¹ * base (CoeffRing K) n) * g₁⁻¹) *
            (g₁ * base (CoeffRing K) n * g₁⁻¹ * base (CoeffRing K) n) := by
          simp only [mul_assoc]
  have h2_0 := commJet_term0 hn hg₂
  have h2_1 : term G 1 (commJet g₂ n).eval.toLinearMap = 0 := by
    rw [commJet_term1 hn hg₂ hv₂, v₂.property]; rfl
  have h1_0 := commJet_term0 hn hg₁
  have h1_1 : term G 1 (commJet g₁ n).eval.toLinearMap = 0 := by
    rw [commJet_term1 hn hg₁ hv₁, v₁.property]; rfl
  obtain ⟨hc0, hc1, hc2⟩ := term2_conj_flat hg₁ h2_0 h2_1
  change term G 2 (commJet (g₁ * g₂) n).eval.toLinearMap =
    term G 2 (commJet g₁ n).eval.toLinearMap + term G 2 (commJet g₂ n).eval.toLinearMap
  rw [hsplit, Point.mul_lin, conv_second, hc0, h1_0, hc1, h1_1, hc2, one_mul, mul_one,
    mul_zero, zero_add]

/-- Rescaling endomorphism `s ↦ c * s` on `CoeffRing K = K[s]/(s³)`. -/
def scaleCoeff (c : K) : CoeffRing K →ₐ[K] CoeffRing K :=
  Ideal.Quotient.liftₐ _ ((cut K (B := K) 3).comp (Polynomial.aeval (Polynomial.C c * Polynomial.X)))
    (fun p hp => by
      change cut K 3 (Polynomial.aeval (Polynomial.C c * Polynomial.X) p) = 0
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul, map_pow, Polynomial.aeval_X, mul_pow, map_mul, map_mul,
        show cut K 3 (Polynomial.X ^ 3) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
        mul_zero, zero_mul])

omit [CharP K 2] in
theorem component_scaleCoeff (c : K) (u : CoeffRing K) (i : Fin 3) :
    component i (scaleCoeff c u) = c ^ (i : ℕ) * component i u := by
  obtain ⟨p, rfl⟩ := cut_surjective (K := K) 3 u
  have hmap : ∀ q : Polynomial K,
      scaleCoeff c (cut K 3 q) = cut K 3 (q.comp (Polynomial.C c * Polynomial.X)) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, Polynomial.add_comp, map_add, h₁, h₂]
    | monomial k a =>
      change cut K 3 (Polynomial.aeval (Polynomial.C c * Polynomial.X) (Polynomial.monomial k a)) =
        cut K 3 ((Polynomial.monomial k a).comp (Polynomial.C c * Polynomial.X))
      rw [Polynomial.aeval_monomial, Polynomial.monomial_comp]; rfl
  rw [hmap p, component_cut, component_cut]
  clear hmap
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial k a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases hki : k = (i : ℕ)
    · subst hki; rw [ite_eq_left rfl, Finsupp.single_eq_same, mul_comm]
    · rw [ite_eq_right (Ne.symm hki), Finsupp.single_eq_of_ne (Ne.symm hki), mul_zero]

/-- `obsMap` is Frobenius-semilinear: `obsMap (c • v) = c² • obsMap v` (`prop:pairs`, L2284). -/
theorem obsMap_smul (s : G.Smooth) {n : G.Point K} (hn : n ^ 2 = 1)
    (c : K) (v : LinearMap.ker (diffOp n)) :
    obsMap s hn (c • v) = c ^ 2 • obsMap s hn v := by
  obtain ⟨g, hg, hv⟩ := tangent_jet G s v.val
  let gc : G.Point (CoeffRing K) := Point.extend (scaleCoeff c) g
  have hgc0 : term G 0 gc.eval.toLinearMap = 1 := by
    apply Dual.ext; intro a
    change component 0 (scaleCoeff c (g.eval a)) = G.ε a
    rw [component_scaleCoeff, Fin.val_zero, pow_zero, one_mul]
    exact congrArg (fun u : G.Dual => u.lin a) hg
  have hgc1 : term G 1 gc.eval.toLinearMap = (c • v).val.val := by
    apply Dual.ext; intro a
    change component 1 (scaleCoeff c (g.eval a)) = c * v.val.val.lin a
    rw [component_scaleCoeff]
    change c ^ (1 : ℕ) * component 1 (g.eval a) = c * v.val.val.lin a
    rw [pow_one]
    exact congrArg (c * ·) (congrArg (fun u : G.Dual => u.lin a) hv)
  have hcomm_ext : commJet gc n = Point.extend (scaleCoeff c) (commJet g n) := by
    unfold commJet
    have hbase : base (CoeffRing K) n = Point.extend (scaleCoeff c) (base (CoeffRing K) n) := by
      apply Point.ext; apply AlgHom.ext; intro a
      change algebraMap K (CoeffRing K) (n.eval a) =
        scaleCoeff c (algebraMap K (CoeffRing K) (n.eval a))
      rw [AlgHom.commutes]
    conv_lhs => rw [hbase]
    simp only [gc, ← map_mul, ← map_inv]
  rw [obsMap_eq_of_lift s hn hgc0 hgc1, obsMap_eq_of_lift s hn hg hv, ← Submodule.Quotient.mk_smul]
  congr 1; apply Subtype.ext; apply Dual.ext; intro a
  change component 2 ((commJet gc n).eval a) = c ^ 2 * component 2 ((commJet g n).eval a)
  rw [hcomm_ext]
  exact component_scaleCoeff c ((commJet g n).eval a) 2

/-- **`eq:obstruction` (`prop:pairs`, L2292–2298)**:
on `im (diffOp n) ≤ ker (diffOp n)`, the 2-jet obstruction map is `v ↦ v^{[2]} mod im (diffOp n)`. -/
theorem obsMap_on_range (s : G.Smooth) {n : G.Point K} (hn : n ^ 2 = 1) (u : G.lie) :
    obsMap s hn ⟨diffOp n u, diffOp_sq_zero hn u⟩ =
      Submodule.Quotient.mk (G.rsq (diffOp n u)) := by
  obtain ⟨h, hh0, hh1⟩ := tangent_jet G s u
  let g : G.Point (CoeffRing K) := commJet h n
  have hg0 : term G 0 g.eval.toLinearMap = 1 := commJet_term0 hn hh0
  have hg1 : term G 1 g.eval.toLinearMap = (diffOp n u).val := commJet_term1 hn hh0 hh1
  rw [obsMap_eq_of_lift s hn hg0 hg1]
  congr 1; apply Subtype.ext
  -- `base n * g * base n = g⁻¹`, so `commJet g n = g * g`!
  have hbn := base_inv_of_sq hn
  have hbn2 : base (CoeffRing K) n * base (CoeffRing K) n = 1 := by
    nth_rw 1 [← hbn]; exact inv_mul_cancel _
  have hconj_inv : base (CoeffRing K) n * g⁻¹ * base (CoeffRing K) n = g := by
    unfold g commJet
    rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, hbn]
    simp only [mul_assoc, ← mul_assoc (base (CoeffRing K) n) (base (CoeffRing K) n), hbn2, one_mul]
  have hcomm_sq : commJet g n = g * g := by
    unfold commJet
    calc g * base (CoeffRing K) n * g⁻¹ * base (CoeffRing K) n
        = g * (base (CoeffRing K) n * g⁻¹ * base (CoeffRing K) n) := by simp only [mul_assoc]
      _ = g * g := by rw [hconj_inv]
  change term G 2 (commJet g n).eval.toLinearMap = (diffOp n u).val * (diffOp n u).val
  rw [hcomm_sq, Point.mul_lin, conv_second, hg0, hg1, one_mul, mul_one]
  have hself : term G 2 g.eval.toLinearMap + term G 2 g.eval.toLinearMap = 0 := by
    apply Dual.ext; intro a; exact CharTwo.add_self_eq_zero _
  calc term G 2 g.eval.toLinearMap +
        ((diffOp n u).val * (diffOp n u).val + term G 2 g.eval.toLinearMap)
      = (diffOp n u).val * (diffOp n u).val +
        (term G 2 g.eval.toLinearMap + term G 2 g.eval.toLinearMap) := by abel
    _ = (diffOp n u).val * (diffOp n u).val := by rw [hself, add_zero]

end SecondOrderJet

section PairsRootStructure

variable [Infinite K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}

/-- Every root vector `rootVec p γ` (`γ ∈ Φ`) satisfies `G.rsq (rootVec p γ) = 0`. -/
theorem rootVec_rsq_zero {p : d.RootGroups} (hs : d.Signed) {γ : F.P}
    (hγ : γ ∈ d.signedRoots) : G.rsq (rootVec p γ) = 0 := by
  rcases (d.mem_signedRoots γ).mp hγ with hp | hn
  · rw [rootVec_of_pos p hp]
    exact (p.root γ hp).plus.vector_square
  · rw [rootVec_of_neg hs p hn]
    exact (p.root (-γ) hn).minus.vector_square

/-- On any fixed root `ξ ∈ fixedRoots d w`, `localAd n` acts as the identity on `g_ξ`,
so `d.weightProj ξ` vanishes identically on `im (diffOp n)`. -/
theorem weightProj_diffOp_fixed_zero {p : d.RootGroups} (h : p.RootSpaces)
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} (himp : F.Implements n w.toLinearMap) (hn : n ^ 2 = 1)
    {ξ : F.P} (hξ : ξ ∈ fixedRoots d w) (v : G.lie) :
    d.weightProj ξ (diffOp n v) = 0 := by
  have hs := h.support.signed
  obtain ⟨hξs, hξfix⟩ := Finset.mem_filter.mp hξ
  -- `localAd n` acts on the 1-dim root space `g_ξ` by a scalar `c` with `c^2 = 1`, hence `c = 1`.
  have hfix_root : localAd n (rootVec p ξ) = rootVec p ξ := by
    have hwt : F.T.Weight ξ (localAd n (rootVec p ξ)) := by
      have := himp.adjoint (rootVec_weight hs p hξs)
      rwa [show (w.toLinearMap ξ) = ξ from hξfix] at this
    obtain ⟨c, hc⟩ := h.multiple (d.signedRoot_ne ⟨ξ, hξs⟩) (rootVec_weight hs p hξs)
      (rootVec_ne h hξs) hwt
    have hc2 : c ^ 2 = 1 := by
      have hsq : localAd n (localAd n (rootVec p ξ)) = rootVec p ξ := by
        rw [← localAd_mul, ← pow_two, hn, localAd_one]
      rw [hc, map_smul, hc, smul_smul, ← pow_two] at hsq
      have hsub : (c ^ 2 + 1) • rootVec p ξ = 0 := by
        rw [add_smul, one_smul, hsq]
        have : rootVec p ξ + rootVec p ξ = (1 + 1 : K) • rootVec p ξ := by rw [add_smul, one_smul]
        rw [this, CharTwo.add_self_eq_zero, zero_smul]
      rcases smul_eq_zero.mp hsub with h0 | hne
      · calc c ^ 2 = c ^ 2 + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = (c ^ 2 + 1) + 1 := by rw [add_assoc]
          _ = 1 := by rw [h0, zero_add]
      · exact (rootVec_ne h hξs hne).elim
    have hc1 : c = 1 := by
      have h0 : (c + 1) ^ 2 = 0 := by rw [add_sq, hc2, one_pow, CharTwo.add_self_eq_zero]
      have h1 := sq_eq_zero_iff.mp h0
      calc c = c + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (c + 1) + 1 := by rw [add_assoc]
        _ = 1 := by rw [h1, zero_add]
    rw [hc, hc1, one_smul]
  have hfix_wt : ∀ x : G.lie, F.T.Weight ξ x → localAd n x = x := by
    intro x hx
    obtain ⟨c, rfl⟩ := h.multiple (d.signedRoot_ne ⟨ξ, hξs⟩) (rootVec_weight hs p hξs)
      (rootVec_ne h hξs) hx
    rw [map_smul, hfix_root]
  -- `d.weightProj ξ (localAd n v) = localAd n (d.weightProj ξ v) = d.weightProj ξ v`.
  have hproj_comm : d.weightProj ξ (localAd n v) = d.weightProj ξ v := by
    conv_lhs => rw [← d.adSplit.sum_proj v, map_sum, map_sum]
    have hsum : ∑ b ∈ d.adSplit.support v, d.weightProj ξ (localAd n (d.adSplit.proj b v)) =
        ∑ b ∈ d.adSplit.support v, if b = ξ then d.weightProj ξ v else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb_wt : F.T.Weight (w b) (localAd n (d.adSplit.proj b v)) :=
        himp.adjoint (d.adEig.mp (d.adSplit.weight_proj b v))
      by_cases hbe : b = ξ
      · subst b
        rw [ite_eq_left rfl]
        change d.weightProj ξ (localAd n (d.weightProj ξ v)) = d.weightProj ξ v
        rw [hfix_wt _ (d.weightProj_weight ξ v), d.weightProj_same (d.weightProj_weight ξ v)]
      · rw [ite_eq_right hbe]
        have hne : w b ≠ ξ := fun heq => hbe (w.injective (heq.trans hξfix.symm))
        exact d.weightProj_other hne.symm hb_wt
    rw [hsum]
    by_cases hξsup : ξ ∈ d.adSplit.support v
    · rw [Finset.sum_eq_single ξ]
      · rw [ite_eq_left rfl]
      · intro b _ hb; rw [ite_eq_right hb]
      · intro hna; exact (hna hξsup).elim
    · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right (fun (he : b = ξ) => hξsup (he ▸ hb)))]
      symm
      exact d.adSplit.zero_outside hξsup
  rw [diffOp_apply, map_add, hproj_comm]
  have : d.weightProj ξ v + d.weightProj ξ v = (1 + 1 : K) • d.weightProj ξ v := by
    rw [add_smul, one_smul]
  rw [this, CharTwo.add_self_eq_zero, zero_smul]

/-- **Evaluation of `obsMap` on exchanged root vectors (`prop:pairs`, L2300–2305)**:
for any `γ ∈ Φ`, `G.rsq (diffOp n (rootVec p γ))` is a nonzero scalar multiple of
`[E_γ, E_{w γ}]`, hence nonzero iff `γ + w γ ∈ Ω(w)`. -/
theorem obsMap_exchanged_root (s : G.Smooth) {p : d.RootGroups} (h : p.RootSpaces)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    {n : G.Point K} (himp : F.Implements n w.toLinearMap) (hn : n ^ 2 = 1)
    {γ : F.P} (hγ : γ ∈ d.signedRoots) :
    ∃ c : K, c ≠ 0 ∧
      G.rsq (diffOp n (rootVec p γ)) = c • G.model.ad (rootVec p γ) (rootVec p (w γ)) ∧
      obsMap s hn ⟨diffOp n (rootVec p γ), diffOp_sq_zero hn _⟩ =
        Submodule.Quotient.mk (c • G.model.ad (rootVec p γ) (rootVec p (w γ))) := by
  have hs := h.support.signed
  have hwγ : w γ ∈ d.signedRoots := hw.signed_mem hγ
  obtain ⟨c, hc⟩ := h.multiple (d.signedRoot_ne ⟨w γ, hwγ⟩) (rootVec_weight hs p hwγ)
    (rootVec_ne h hwγ) (himp.adjoint (rootVec_weight hs p hγ))
  have hc0 : c ≠ 0 := fun hz =>
    (localAdEquiv n).map_ne_zero_iff.mpr (rootVec_ne h hγ) (by
      change localAd n (rootVec p γ) = 0; rw [hc, hz, zero_smul])
  have hrsq : G.rsq (diffOp n (rootVec p γ)) = c • G.model.ad (rootVec p γ) (rootVec p (w γ)) := by
    rw [diffOp_apply, Rigidity.lie_rsq_add_ad, rootVec_rsq_zero hs hγ,
      localAd_sq, rootVec_rsq_zero hs hγ, map_zero, zero_add, zero_add, hc, map_smul]
  refine ⟨c, hc0, hrsq, ?_⟩
  rw [obsMap_on_range s hn, hrsq]

/-- **Linear independence of the `Ω(w)` obstruction root lines modulo `im (diffOp n)`
(`prop:pairs`, L2303–2305)**:
the images of `{rootVec p ξ | ξ ∈ Omega d w}` in `G.lie ⧸ im (diffOp n)` are `K`-linearly independent
and every one of them lies in the span of the obstruction image of `im (diffOp n)`. -/
theorem obsMap_Omega_linearIndependent (s : G.Smooth) {p : d.RootGroups} (h : p.RootSpaces)
    (hd : d.NoDouble) {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    {n : G.Point K} (himp : F.Implements n w.toLinearMap) (hn : n ^ 2 = 1) :
    LinearIndependent K
      (fun ξ : ↥(Omega d w) =>
        (Submodule.Quotient.mk (p := LinearMap.range (diffOp n)) (rootVec p ξ.val))) ∧
    ∀ ξ : ↥(Omega d w), ∃ (u : G.lie) (c : K), c ≠ 0 ∧
      obsMap s hn ⟨diffOp n u, diffOp_sq_zero hn u⟩ =
        c • Submodule.Quotient.mk (p := LinearMap.range (diffOp n)) (rootVec p ξ.val) := by
  have hs := h.support.signed
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg ξ
    have hmem : ∑ η : ↥(Omega d w), g η • rootVec p η.val ∈ LinearMap.range (diffOp n) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (LinearMap.range (diffOp n)).mkQ (∑ η : ↥(Omega d w), g η • rootVec p η.val) = 0
      rw [map_sum]
      exact (Finset.sum_congr rfl fun η _ => map_smul _ _ _).trans hg
    obtain ⟨v, hv⟩ := hmem
    have hξfix : ξ.val ∈ fixedRoots d w := ((mem_Omega d).mp ξ.property).1
    have hξs : ξ.val ∈ d.signedRoots := (Finset.mem_filter.mp hξfix).1
    have hproj := congrArg (d.weightProj ξ.val) hv
    rw [weightProj_diffOp_fixed_zero h himp hn hξfix v, map_sum, Finset.sum_eq_single ξ] at hproj
    · rw [map_smul, d.weightProj_same (rootVec_weight hs p hξs)] at hproj
      exact (smul_eq_zero.mp hproj.symm).resolve_right (rootVec_ne h hξs)
    · intro η _ hηξ
      rw [map_smul, d.weightProj_other (Subtype.val_injective.ne hηξ.symm)
        (rootVec_weight hs p ((Finset.mem_filter.mp ((mem_Omega d).mp η.property).1).1)),
        smul_zero]
    · intro hna; exact (hna (Finset.mem_univ ξ)).elim
  · intro ξ
    have hξfix : ξ.val ∈ fixedRoots d w := ((mem_Omega d).mp ξ.property).1
    have hξs : ξ.val ∈ d.signedRoots := (Finset.mem_filter.mp hξfix).1
    obtain ⟨γ, hγ, hsum, had_ne⟩ := (mem_Omega_iff_ad_ne_zero h hd hw hξfix).mp ξ.property
    obtain ⟨c₁, hc₁, _, hobs⟩ := obsMap_exchanged_root s h hw himp hn hγ
    have had_wt : F.T.Weight ξ.val (G.model.ad (rootVec p γ) (rootVec p (w γ))) := by
      rw [hsum]
      exact (rootVec_weight hs p hγ).ad (rootVec_weight hs p (hw.signed_mem hγ))
    obtain ⟨c₂, hc₂⟩ := h.multiple (d.signedRoot_ne ⟨ξ.val, hξs⟩) (rootVec_weight hs p hξs)
      (rootVec_ne h hξs) had_wt
    have hc₂0 : c₂ ≠ 0 := fun hz => had_ne (by rw [hc₂, hz, zero_smul])
    refine ⟨rootVec p γ, c₁ * c₂, mul_ne_zero hc₁ hc₂0, ?_⟩
    rw [hobs, hc₂, smul_smul, Submodule.Quotient.mk_smul]

/-- **Proposition `prop:pairs` (dimension formula & common differential rank)**:
for any Weyl involution `w² = 1`, lift `n` with `n² = 1`, and strongly orthogonal cascade `C`
expanding `w` (`X_w = ∑_{β ∈ C} E_{-β}`):
1. Both orbit maps `G → I` at `n` and `G → N` at `X_w` have the exact same differential rank
   `p(w) + a(w)`.
2. The sum of the differential rank `p(w) + a(w)`, the toral/Levi defect `f_w w = r(w) - a(w)`,
   and the root-pair obstruction dimension `|Ω(w)|` equals `p(w) + r(w) + |Ω(w)|` (`eq:dimensions`). -/
theorem prop_pairs (s : G.Smooth) {p : d.RootGroups} (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    {n : G.Point K} (himp : F.Implements n w.toLinearMap) (hn : n ^ 2 = 1)
    {C : Finset F.P} (hc : InvolutionCascade d w C) :
    Module.finrank K
      (LinearMap.range ((G.involutionAction s).orbitDifferential (involutionEval n hn))) =
        p_w d w + a_w w ∧
    Module.finrank K
      (LinearMap.range ((G.coneAction s).orbitDifferential
        (coneEval (cascadeSumVec p C) (cascadeSumVec_rsq_zero h hd hc)))) =
        p_w d w + a_w w ∧
    (p_w d w + a_w w) + (f_w w + (Omega d w).card) =
      p_w d w + r_w w + (Omega d w).card := by
  refine ⟨involution_orbitDifferential_rank s (h.rank ht) hw.involutive hw.signed_mem himp hn,
    cone_orbitDifferential_rank s h ht hd hw hc, ?_⟩
  have hfa := f_w_add_a_w w hw.involutive
  omega

end PairsRootStructure

end PairsObstruction

/-! ## Section 7: `cor:pairs` — Face Occurrence Criterion & Closed `A₂` Commutator Conjugation -/

section PairsFaceCriterion

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Positive roots in the obstruction set `Ω(w)`. -/
def OmegaPos (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Finset F.P :=
  Omega d w ∩ d.roots

theorem mem_OmegaPos {w : F.P ≃ₗ[ℤ] F.P} {ξ : F.P} :
    ξ ∈ OmegaPos d w ↔ ξ ∈ Omega d w ∧ ξ ∈ d.roots :=
  Finset.mem_inter

theorem two_mul_OmegaPos_card (hs : d.Signed) (w : F.P ≃ₗ[ℤ] F.P) :
    2 * (OmegaPos d w).card = (Omega d w).card :=
  two_mul_Omega_pos_card hs w

/-- **Every positive root in `Ω(w₀ w_J)` is a simple node of `J` (`cor:pairs`, L2340–2343)**,
orthogonal to every other root of `subsystem d J` and fixed by opposition (`-d.w₀ ξ = ξ`). -/
theorem OmegaPos_subset_J {J : Finset F.P} (h : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hex : d.Expansion) (wrep : d.Representative)
    (hJ : OppositionStable d J) (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    OmegaPos d (wOppFace h hJ) ⊆ J := by
  have hw := wOppFace_weylInvolution h o hex wrep hJ
  intro ξ hξ
  obtain ⟨hξΩ, hξr⟩ := mem_OmegaPos.mp hξ
  have hξfix : wOppFace h hJ ξ = ξ := (Finset.mem_filter.mp ((mem_Omega d).mp hξΩ).1).2
  have hξsub : ξ ∈ subsystem d J := by
    rw [← wOppFace_pos_fixedRoots h o wrep hJ hwJ]
    exact Finset.mem_filter.mpr ⟨hξr, hξfix⟩
  have hsys := subsystem_is_subsystem h hJ.1
  rw [← hsys.2]
  refine mem_simpleRoots.mpr ⟨hξsub, fun x hx y hy hxy => ?_⟩
  have hxr := subsystem_subset d J hx
  have hyr := subsystem_subset d J hy
  have hxne : x ≠ ξ := fun he =>
    ((d.positive y).mp hyr).1 (by
      have h0 : x + y = x + 0 := by rw [hxy, he, add_zero]
      exact add_left_cancel h0)
  have hyne : y ≠ ξ := fun he =>
    ((d.positive x).mp hxr).1 (by
      have h0 : y + x = y + 0 := by rw [add_comm, hxy, he, add_zero]
      exact add_left_cancel h0)
  have hox := Omega_isolated_fixed_pos h.signed hd hw hξΩ hξr hxr
    (wOppFace_fix_subsystem h hJ hwJ hx) hxne
  have hoy := Omega_isolated_fixed_pos h.signed hd hw hξΩ hξr hyr
    (wOppFace_fix_subsystem h hJ hwJ hy) hyne
  have hmx : d.metric ξ x = 0 := by
    have hm := d.metric_pair hxr ξ
    rw [hox.2, zero_mul] at hm; omega
  have hmy : d.metric ξ y = 0 := by
    have hm := d.metric_pair hyr ξ
    rw [hoy.2, zero_mul] at hm; omega
  have hmξ : d.metric ξ ξ = 0 := by
    conv_lhs => rhs; rw [← hxy]
    rw [metric_add_right, hmx, hmy, add_zero]
  exact (d.metric_pos ((d.positive ξ).mp hξr).1).ne' hmξ

/-- Every `ξ ∈ OmegaPos d (w₀ w_J)` is an isolated opposition-fixed node of `J`:
orthogonal to `J \ {ξ}`, with `w_J ξ = -ξ` and `-d.w₀ ξ = ξ`. -/
theorem OmegaPos_isolated_opp_fixed {J : Finset F.P} (h : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hex : d.Expansion) (wrep : d.Representative)
    (hJ : OppositionStable d J) (hwJ : ∀ α ∈ J, wOppFace h hJ α = α)
    {ξ : F.P} (hξ : ξ ∈ OmegaPos d (wOppFace h hJ)) :
    ξ ∈ J ∧
    (∀ α ∈ J, α ≠ ξ → Lattice.pair α (d.coroot ξ) = 0 ∧ Lattice.pair ξ (d.coroot α) = 0) ∧
    FaceData.w_J h hJ.1 ξ = -ξ ∧
    -d.w₀ ξ = ξ := by
  have hw := wOppFace_weylInvolution h o hex wrep hJ
  obtain ⟨hξΩ, hξr⟩ := mem_OmegaPos.mp hξ
  have hξJ : ξ ∈ J := OmegaPos_subset_J h hd o hex wrep hJ hwJ hξ
  have hξsub : ξ ∈ subsystem d J :=
    mem_subsystem.mpr ⟨hξr, AddSubmonoid.subset_closure hξJ⟩
  have horth : ∀ α ∈ J, α ≠ ξ →
      Lattice.pair α (d.coroot ξ) = 0 ∧ Lattice.pair ξ (d.coroot α) = 0 := fun α hαJ hne =>
    Omega_isolated_fixed_pos h.signed hd hw hξΩ hξr (mem_simpleRoots.mp (hJ.1 hαJ)).1
      (hwJ α hαJ) hne
  have hwJξ : FaceData.w_J h hJ.1 ξ = -ξ := by
    rw [FaceData.w_J_apply, reflectSum]
    by_cases hξC : ξ ∈ faceCascade h hJ.1
    · rw [Finset.sum_eq_single ξ]
      · rw [(d.reflection ξ hξr).1, two_zsmul]; abel
      · intro β hβ hne
        have hβsub := faceCascade_subset h hJ.1 hβ
        have hβorth := Omega_isolated_fixed_pos h.signed hd hw hξΩ hξr
          (subsystem_subset d J hβsub) (wOppFace_fix_subsystem h hJ hwJ hβsub) hne
        rw [hβorth.2, zero_smul]
      · intro hna; exact (hna hξC).elim
    · exfalso
      have hsum0 : ∑ c ∈ faceCascade h hJ.1, Lattice.pair ξ (d.coroot c) • c = 0 :=
        Finset.sum_eq_zero fun c hc => by
          have hcsub := faceCascade_subset h hJ.1 hc
          have hne : c ≠ ξ := fun he => hξC (he ▸ hc)
          have hcorth := Omega_isolated_fixed_pos h.signed hd hw hξΩ hξr
            (subsystem_subset d J hcsub) (wOppFace_fix_subsystem h hJ hwJ hcsub) hne
          rw [hcorth.2, zero_smul]
      have hfix : FaceData.w_J h hJ.1 ξ = ξ := by
        rw [FaceData.w_J_apply, reflectSum, hsum0, sub_zero]
      have hneg := FaceData.w_J_neg_subsystem h hJ.1 hξsub
      rw [hfix] at hneg
      exact h.signed.asymmetric hξr (subsystem_subset d J hneg)
  have hopp : -d.w₀ ξ = ξ := by
    have h1 := hwJ ξ hξJ
    rw [wOppFace_apply, hwJξ, map_neg] at h1
    exact h1
  exact ⟨hξJ, horth, hwJξ, hopp⟩

/-- Removing `OmegaPos d (w₀ w_J)` from `J` yields an opposition-stable subset `J \ Ω⁺(w)`. -/
theorem oppositionStable_sdiff_OmegaPos {J : Finset F.P} (h : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hex : d.Expansion) (wrep : d.Representative)
    (hJ : OppositionStable d J) (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    OppositionStable d (J \ OmegaPos d (wOppFace h hJ)) := by
  refine ⟨(Finset.sdiff_subset).trans hJ.1, fun α hα => ?_⟩
  obtain ⟨hαJ, hαnot⟩ := Finset.mem_sdiff.mp hα
  refine Finset.mem_sdiff.mpr ⟨hJ.2 α hαJ, fun hoppΩ => hαnot ?_⟩
  have hfix := (OmegaPos_isolated_opp_fixed h hd o hex wrep hJ hwJ hoppΩ).2.2.2
  rw [map_neg, wrep.involutive, neg_neg] at hfix
  rw [hfix]; exact hoppΩ

/-- **`cor:pairs` dimension jump (`D_J(J \ Ω⁺(w)) = D_J(J) + |Ω(w)| = p(w) + r(w) + |Ω(w)|`)**:
deleting the isolated opposition-fixed nodes `Ω⁺(w)` removes `|Ω⁺(w)|` roots from `subsystem d J`
and adds `|Ω⁺(w)|` singleton opposition orbits, raising `D_J` by `2 * |Ω⁺(w)| = |Ω(w)|`. -/
theorem D_J_sdiff_OmegaPos {J : Finset F.P} (h : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hex : d.Expansion) (wrep : d.Representative)
    (hJ : OppositionStable d J) (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    let w := wOppFace h hJ
    let J' := J \ OmegaPos d w
    subsystem d J = subsystem d J' ∪ OmegaPos d w ∧
    Disjoint (subsystem d J') (OmegaPos d w) ∧
    N_J d J' + (OmegaPos d w).card = N_J d J ∧
    r_J d J' = r_J d J + (OmegaPos d w).card ∧
    D_J d J' = D_J d J + 2 * (OmegaPos d w).card ∧
    D_J d J' = p_w d w + r_w w + (Omega d w).card := by
  set w := wOppFace h hJ
  set Ωp := OmegaPos d w
  set J' := J \ Ωp
  have hw := wOppFace_weylInvolution h o hex wrep hJ
  have hΩsub : Ωp ⊆ J := OmegaPos_subset_J h hd o hex wrep hJ hwJ
  have hJ'_opp := oppositionStable_sdiff_OmegaPos h hd o hex wrep hJ hwJ
  -- Metric orthogonality between `Ωp` and `J'`
  have hmet_orth : ∀ ξ ∈ Ωp, ∀ α ∈ J', d.metric ξ α = 0 := by
    intro ξ hξ α hα
    have hαJ := (Finset.mem_sdiff.mp hα).1
    have hne : α ≠ ξ := fun he => (Finset.mem_sdiff.mp hα).2 (he ▸ hξ)
    have hp := ((OmegaPos_isolated_opp_fixed h hd o hex wrep hJ hwJ hξ).2.1 α hαJ hne).2
    have hm := d.metric_pair (mem_simpleRoots.mp (hJ.1 hαJ)).1 ξ
    rw [hp, zero_mul] at hm; omega
  have hdisj_sub : Disjoint (subsystem d J') Ωp := by
    rw [Finset.disjoint_left]
    intro ξ hξ' hξΩ
    obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_closure (mem_subsystem.mp hξ').2
    have hm0 : d.metric ξ ξ = 0 := by
      have h1 : d.metric ξ (∑ α ∈ J', c α • α) = ∑ α ∈ J', (c α : ℤ) * d.metric ξ α := by
        rw [metric_sum_right]
        exact Finset.sum_congr rfl fun α _ => by rw [← natCast_zsmul, metric_smul_right]
      conv_lhs => rhs; rw [← hc]
      calc d.metric ξ (∑ α ∈ J', c α • α)
          = ∑ α ∈ J', (c α : ℤ) * d.metric ξ α := h1
        _ = 0 := Finset.sum_eq_zero fun α hα => by rw [hmet_orth ξ hξΩ α hα, mul_zero]
    exact (d.metric_pos ((d.positive ξ).mp (mem_OmegaPos.mp hξΩ).2).1).ne' hm0
  have hunion_sub : subsystem d J = subsystem d J' ∪ Ωp := by
    ext β
    rw [Finset.mem_union]
    constructor
    · intro hβ
      by_cases hβΩ : β ∈ Ωp
      · exact Or.inr hβΩ
      · left
        have hβr := subsystem_subset d J hβ
        obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_closure (mem_subsystem.mp hβ).2
        -- Every `ξ ∈ Ωp` has `c ξ = 0` by orthogonality to `β` and to `J \ {ξ}`.
        have hc0 : ∀ ξ ∈ Ωp, c ξ = 0 := by
          intro ξ hξ
          have hne : β ≠ ξ := fun he => hβΩ (he ▸ hξ)
          have hξΩ := (mem_OmegaPos.mp hξ).1
          have hξr := (mem_OmegaPos.mp hξ).2
          have hβorth := (Omega_isolated_fixed_pos h.signed hd hw hξΩ hξr hβr
            (wOppFace_fix_subsystem h hJ hwJ hβ) hne).1
          have hmβξ : d.metric β ξ = 0 := by
            have hm := d.metric_pair hξr β
            rw [hβorth, zero_mul] at hm; omega
          have hsum : d.metric β ξ = (c ξ : ℤ) * d.metric ξ ξ := by
            rw [← hc, metric_sum_left, Finset.sum_eq_single ξ]
            · rw [← natCast_zsmul, d.metric_smul]
            · intro α hαJ hαξ
              have hp := ((OmegaPos_isolated_opp_fixed h hd o hex wrep hJ hwJ hξ).2.1 α hαJ hαξ).1
              have hm := d.metric_pair hξr α
              rw [hp, zero_mul] at hm
              rw [← natCast_zsmul, d.metric_smul, show d.metric α ξ = 0 by omega, mul_zero]
            · intro hna; exact (hna (hΩsub hξ)).elim
          have hmpos := d.metric_pos ((d.positive ξ).mp hξr).1
          have hcz : (c ξ : ℤ) = 0 := by
            have : (c ξ : ℤ) * d.metric ξ ξ = 0 := hsum.symm.trans hmβξ
            exact (mul_eq_zero.mp this).resolve_right hmpos.ne'
          exact Int.ofNat.inj hcz
        refine mem_subsystem.mpr ⟨hβr, ?_⟩
        have hβeq : β = ∑ α ∈ J', c α • α := by
          rw [← hc]
          symm
          refine Finset.sum_subset Finset.sdiff_subset fun α hαJ hαnot => ?_
          have hαΩ : α ∈ Ωp := by
            by_contra hnot; exact hαnot (Finset.mem_sdiff.mpr ⟨hαJ, hnot⟩)
          rw [hc0 α hαΩ, zero_smul]
        rw [hβeq]
        exact sum_nat_mem_closure c
    · rintro (hβ' | hβΩ)
      · exact mem_subsystem.mpr ⟨subsystem_subset d J' hβ',
          AddSubmonoid.closure_mono (Finset.coe_subset.mpr Finset.sdiff_subset) (mem_subsystem.mp hβ').2⟩
      · exact mem_subsystem.mpr ⟨(mem_OmegaPos.mp hβΩ).2,
          AddSubmonoid.subset_closure (hΩsub hβΩ)⟩
  have hN : N_J d J' + Ωp.card = N_J d J := by
    unfold N_J
    rw [hunion_sub, Finset.card_union_of_disjoint hdisj_sub]
  -- Opposition orbits: `oppOrbits d J' = oppOrbits d J ∪ Ωp.image (oppOrbit d)` disjointly.
  have horb_sdiff : simpleRoots d.roots \ J' = (simpleRoots d.roots \ J) ∪ Ωp := by
    ext α
    simp only [J', Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hαs, hnot⟩
      by_cases hαJ : α ∈ J
      · right; by_contra hnotΩ; exact hnot ⟨hαJ, hnotΩ⟩
      · left; exact ⟨hαs, hαJ⟩
    · rintro (⟨hαs, hαnJ⟩ | hαΩ)
      · exact ⟨hαs, fun h => hαnJ h.1⟩
      · exact ⟨hJ.1 (hΩsub hαΩ), fun h => h.2 hαΩ⟩
  have horb_img : oppOrbits d J' = oppOrbits d J ∪ Ωp.image (oppOrbit d) := by
    unfold oppOrbits
    rw [horb_sdiff, Finset.image_union]
  have horb_disj : Disjoint (oppOrbits d J) (Ωp.image (oppOrbit d)) := by
    rw [Finset.disjoint_left]
    intro O hO₁ hO₂
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨ξ, hξ, hOeq⟩ := Finset.mem_image.mp hO₂
    have hξfix := (OmegaPos_isolated_opp_fixed h hd o hex wrep hJ hwJ hξ).2.2.2
    have hOξ : oppOrbit d ξ = {ξ} := by
      ext z; simp [oppOrbit, hξfix]
    have hαin : α ∈ oppOrbit d ξ := hOeq ▸ oppOrbit_self d α
    rw [hOξ, Finset.mem_singleton] at hαin
    exact (Finset.mem_sdiff.mp hα).2 (hαin ▸ hΩsub hξ)
  have horb_inj : Set.InjOn (oppOrbit d) (Ωp : Set F.P) := by
    intro ξ₁ hξ₁ ξ₂ hξ₂ heq
    have h1 := (OmegaPos_isolated_opp_fixed h hd o hex wrep hJ hwJ hξ₁).2.2.2
    have h2 := (OmegaPos_isolated_opp_fixed h hd o hex wrep hJ hwJ hξ₂).2.2.2
    have hO₁ : oppOrbit d ξ₁ = {ξ₁} := by ext z; simp [oppOrbit, h1]
    have hO₂ : oppOrbit d ξ₂ = {ξ₂} := by ext z; simp [oppOrbit, h2]
    rw [hO₁, hO₂] at heq
    exact Finset.singleton_injective heq
  have hr : r_J d J' = r_J d J + Ωp.card := by
    unfold r_J
    rw [horb_img, Finset.card_union_of_disjoint horb_disj, Finset.card_image_of_injOn horb_inj]
  have hNle : N_J d J ≤ d.N := Finset.card_le_card (subsystem_subset d J)
  have hD1 : D_J d J' = D_J d J + 2 * Ωp.card := by
    unfold D_J; omega
  have hD2 : D_J d J' = p_w d w + r_w w + (Omega d w).card := by
    rw [hD1, two_mul_OmegaPos_card h.signed w, D_J_eq_p_w_add_r_w h o hex wrep hJ hwJ]
  exact ⟨hunion_sub, hdisj_sub, hN, hr, hD1, hD2⟩

/-- In a closed `A₂` pair `{γ, w γ}` witnessing `ξ ∈ Ω(w)`, no combination
`i • γ + j • w γ` with `i, j > 0` and `(i, j) ≠ (1, 1)` is a signed root. -/
theorem A2_higher_not_signedRoot (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    {ξ γ : F.P} (hγ : γ ∈ d.signedRoots) (hsum : ξ = γ + w γ)
    (hmet : d.metric γ γ = d.metric ξ ξ)
    (h12 : γ + (2 : ℤ) • w γ ∉ d.signedRoots)
    (h21 : (2 : ℤ) • γ + w γ ∉ d.signedRoots)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hne : ¬(i = 1 ∧ j = 1)) :
    (i : ℤ) • γ + (j : ℤ) • w γ ∉ d.signedRoots := by
  intro hv
  have hwγ : w γ ∈ d.signedRoots := hw.signed_mem hγ
  have hmet_wγ : d.metric (w γ) (w γ) = d.metric γ γ := hw.metric_eq γ γ
  have hmet_gw : 2 * d.metric γ (w γ) = -d.metric γ γ := by
    have h1 : d.metric (γ + w γ) (γ + w γ) = d.metric γ γ := by rw [← hsum, hmet]
    rw [d.index_metric_add, metric_add_right, metric_add_right, d.metric_symm (w γ) γ, hmet_wγ] at h1
    omega
  set v : F.P := (i : ℤ) • γ + (j : ℤ) • w γ
  have hmg : 0 < d.metric γ γ := signedRoot_metric_pos hγ
  have hmv : d.metric v v = ((i : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2) * d.metric γ γ := by
    have h1 : d.metric v v =
        (i : ℤ) ^ 2 * d.metric γ γ + 2 * (i : ℤ) * (j : ℤ) * d.metric γ (w γ) +
          (j : ℤ) ^ 2 * d.metric (w γ) (w γ) := by
      simp only [v, d.index_metric_add, metric_add_right, d.metric_smul, metric_smul_right,
        d.metric_symm (w γ) γ]
      ring
    calc d.metric v v
        = (i : ℤ) ^ 2 * d.metric γ γ + (i : ℤ) * (j : ℤ) * (2 * d.metric γ (w γ)) +
            (j : ℤ) ^ 2 * d.metric (w γ) (w γ) := by rw [h1]; ring
      _ = ((i : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2) * d.metric γ γ := by
            rw [hmet_gw, hmet_wγ]; ring
  have hpγ : Lattice.pair v (WeylInvolutions.signedCoroot d γ) = 2 * (i : ℤ) - (j : ℤ) := by
    have h1 := metric_pair_signed hs hγ v
    have h2 : 2 * d.metric v γ = (2 * (i : ℤ) - (j : ℤ)) * d.metric γ γ := by
      simp only [v, d.index_metric_add, d.metric_smul, d.metric_symm (w γ) γ]
      nlinarith
    exact mul_right_cancel₀ hmg.ne' (h1.trans h2)
  have hpwγ : Lattice.pair v (WeylInvolutions.signedCoroot d (w γ)) = 2 * (j : ℤ) - (i : ℤ) := by
    have h1 := metric_pair_signed hs hwγ v
    have h2 : 2 * d.metric v (w γ) = (2 * (j : ℤ) - (i : ℤ)) * d.metric γ γ := by
      simp only [v, d.index_metric_add, d.metric_smul, hmet_wγ]
      nlinarith
    rw [hmet_wγ] at h1
    exact mul_right_cancel₀ hmg.ne' (h1.trans h2)
  have hne_γ : v ≠ γ ∧ v ≠ -γ := by
    constructor <;> intro he
    · have h1 := congrArg (fun x => Lattice.pair x (WeylInvolutions.signedCoroot d (w γ))) he
      have hgw : Lattice.pair γ (WeylInvolutions.signedCoroot d (w γ)) = -1 := by
        have hm := metric_pair_signed hs hwγ γ
        rw [hmet_wγ] at hm; exact mul_right_cancel₀ hmg.ne' (by linarith)
      rw [hpwγ, hgw] at h1
      have h2 := congrArg (fun x => Lattice.pair x (WeylInvolutions.signedCoroot d γ)) he
      rw [hpγ, pair_signedCoroot_self hs hγ] at h2
      omega
    · have h2 := congrArg (fun x => Lattice.pair x (WeylInvolutions.signedCoroot d γ)) he
      rw [hpγ, neg_pair, pair_signedCoroot_self hs hγ] at h2
      have h1 := congrArg (fun x => Lattice.pair x (WeylInvolutions.signedCoroot d (w γ))) he
      have hgw : Lattice.pair γ (WeylInvolutions.signedCoroot d (w γ)) = -1 := by
        have hm := metric_pair_signed hs hwγ γ
        rw [hmet_wγ] at hm; exact mul_right_cancel₀ hmg.ne' (by linarith)
      rw [hpwγ, neg_pair, hgw] at h1
      omega
  have hne_wγ : v ≠ w γ ∧ v ≠ -w γ := by
    constructor <;> intro he
    · have h1 := congrArg (fun x => Lattice.pair x (WeylInvolutions.signedCoroot d (w γ))) he
      rw [hpwγ, pair_signedCoroot_self hs hwγ] at h1
      have h2 := congrArg (fun x => Lattice.pair x (WeylInvolutions.signedCoroot d γ)) he
      have hwg : Lattice.pair (w γ) (WeylInvolutions.signedCoroot d γ) = -1 := by
        have hm := metric_pair_signed hs hγ (w γ)
        rw [d.metric_symm (w γ) γ] at hm; exact mul_right_cancel₀ hmg.ne' (by linarith)
      rw [hpγ, hwg] at h2
      omega
    · have h1 := congrArg (fun x => Lattice.pair x (WeylInvolutions.signedCoroot d (w γ))) he
      rw [hpwγ, neg_pair, pair_signedCoroot_self hs hwγ] at h1
      have h2 := congrArg (fun x => Lattice.pair x (WeylInvolutions.signedCoroot d γ)) he
      have hwg : Lattice.pair (w γ) (WeylInvolutions.signedCoroot d γ) = -1 := by
        have hm := metric_pair_signed hs hγ (w γ)
        rw [d.metric_symm (w γ) γ] at hm; exact mul_right_cancel₀ hmg.ne' (by linarith)
      rw [hpγ, neg_pair, hwg] at h2
      omega
  -- Metric ratio bound: since `2i - j ≠ 0` or `2j - i ≠ 0`, `i² - ij + j² ≤ 3`.
  have hbound : (i : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2 ≤ 3 := by
    by_cases h1 : 2 * (i : ℤ) - (j : ℤ) ≠ 0
    · have hb := pair_mul_pair_bounds hs hd hv hγ hne_γ.1 hne_γ.2
      rw [hpγ] at hb
      have hqne : Lattice.pair γ (WeylInvolutions.signedCoroot d v) ≠ 0 := by
        intro hz
        have := (pair_zero_iff_signed hs hγ hv).mp hz
        rw [hpγ] at this; exact h1 this
      have hratio : Lattice.pair γ (WeylInvolutions.signedCoroot d v) * d.metric v v =
          (2 * (i : ℤ) - (j : ℤ)) * d.metric γ γ := by
        have hm1 := metric_pair_signed hs hv γ
        have hm2 := metric_pair_signed hs hγ v
        rw [d.metric_symm γ v] at hm1
        rw [hpγ] at hm2; linarith
      rw [hmv] at hratio
      have hdiv : Lattice.pair γ (WeylInvolutions.signedCoroot d v) *
          ((i : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2) = 2 * (i : ℤ) - (j : ℤ) :=
        mul_right_cancel₀ hmg.ne' (by linarith)
      have hposq : 0 < (i : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2 := by nlinarith
      have hmul3 : (Lattice.pair γ (WeylInvolutions.signedCoroot d v)) ^ 2 *
          ((i : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2) ≤ 3 := by
        nlinarith [hb.2]
      have hsq1 : 1 ≤ (Lattice.pair γ (WeylInvolutions.signedCoroot d v)) ^ 2 := by
        rcases lt_or_gt_of_ne hqne with hlt | hgt <;> nlinarith
      nlinarith
    · push Not at h1
      have h2 : 2 * (j : ℤ) - (i : ℤ) ≠ 0 := by omega
      have hb := pair_mul_pair_bounds hs hd hv hwγ hne_wγ.1 hne_wγ.2
      rw [hpwγ] at hb
      have hqne : Lattice.pair (w γ) (WeylInvolutions.signedCoroot d v) ≠ 0 := by
        intro hz
        have := (pair_zero_iff_signed hs hwγ hv).mp hz
        rw [hpwγ] at this; exact h2 this
      have hratio : Lattice.pair (w γ) (WeylInvolutions.signedCoroot d v) * d.metric v v =
          (2 * (j : ℤ) - (i : ℤ)) * d.metric γ γ := by
        have hm1 := metric_pair_signed hs hv (w γ)
        have hm2 := metric_pair_signed hs hwγ v
        rw [d.metric_symm (w γ) v] at hm1
        rw [hpwγ, hmet_wγ] at hm2; linarith
      rw [hmv] at hratio
      have hdiv : Lattice.pair (w γ) (WeylInvolutions.signedCoroot d v) *
          ((i : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2) = 2 * (j : ℤ) - (i : ℤ) :=
        mul_right_cancel₀ hmg.ne' (by linarith)
      have hposq : 0 < (i : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2 := by nlinarith
      have hmul3 : (Lattice.pair (w γ) (WeylInvolutions.signedCoroot d v)) ^ 2 *
          ((i : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2) ≤ 3 := by
        nlinarith [hb.2]
      have hsq1 : 1 ≤ (Lattice.pair (w γ) (WeylInvolutions.signedCoroot d v)) ^ 2 := by
        rcases lt_or_gt_of_ne hqne with hlt | hgt <;> nlinarith
      nlinarith
  -- The only positive integer solutions to `i² - ij + j² ≤ 3` are `(1, 1), (1, 2), (2, 1)`.
  have hcases : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
    have hij_prod : (i : ℤ) * (j : ℤ) ≤ 3 := by nlinarith [sq_nonneg ((i : ℤ) - (j : ℤ))]
    have hi_le : i ≤ 3 := by nlinarith
    have hj_le : j ≤ 3 := by nlinarith
    interval_cases i <;> interval_cases j <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h12 (by simpa [v, one_smul] using hv)
  · exact h21 (by simpa [v, one_smul] using hv)

section A2Conjugation

variable [CharP K 2] [Algebra.FiniteType K A]

/-- If two root parameters commute identically on `K`-points, their tangent Lie vectors commute. -/
theorem ad_eq_zero_of_commute {a b : F.P} (p : F.Parameter a) (q : F.Parameter b)
    (hcomm : ∀ x y : K, p.u x * q.u y = q.u y * p.u x) :
    G.model.ad p.vector q.vector = 0 := by
  -- For every `x : K`, `localAd (p.u x) q.vector = q.vector`.
  have hfix : ∀ x : K, localAd (p.u x) q.vector = q.vector := by
    intro x
    have hpath : (conjugate (p.u x)⁻¹).point q.path = q.path := by
      apply Point.polynomial_ext; intro y
      change (conjugate (p.u x)⁻¹).point (Point.specializeAt y q.path) = Point.specializeAt y q.path
      rw [conjugate_at, inv_inv, q.path_at]
      have hc := hcomm x y
      have hinv : p.u x * q.u y * (p.u x)⁻¹ = q.u y := by
        rw [hc, mul_inv_cancel_right]
      exact hinv
    apply Subtype.ext; apply Dual.ext; intro f
    change q.vector.val.lin ((conjugate (p.u x)⁻¹).pull f) = q.vector.val.lin f
    rw [Parameter.vector_apply, Parameter.vector_apply]
    have hev : ((conjugate (p.u x)⁻¹).point q.path).eval f = q.path.eval ((conjugate (p.u x)⁻¹).pull f) := rfl
    rw [← hev, hpath]
  -- Consequently `G.adj p.path (G.scalarLie K[X] q.vector) = G.scalarLie K[X] q.vector`.
  have hadj_poly : G.adj p.path (G.scalarLie (Polynomial K) q.vector) =
      G.scalarLie (Polynomial K) q.vector := by
    apply LinearMap.ext; intro f
    apply Polynomial.funext; intro x
    let ev : Polynomial K →ₐ[K] K := Polynomial.aeval x
    have hev_p : Point.extend ev p.path = p.u x := p.path_at x
    have hev_sc : ev.toLinearMap.comp (G.scalarLie (Polynomial K) q.vector) = q.vector.val.lin := by
      apply LinearMap.ext; intro a
      change (Polynomial.C (q.vector.val.lin a)).eval x = q.vector.val.lin a
      exact Polynomial.eval_C
    have h1 := LinearMap.congr_fun (G.adj_extend p.path (G.scalarLie (Polynomial K) q.vector) ev) f
    rw [hev_p, hev_sc] at h1
    have h2 : G.adj (p.u x) q.vector.val.lin = (localAd (p.u x)⁻¹ q.vector).val.lin := by
      have hbase := G.adj_base (R := K) (p.u x) q.vector.val.lin
      have hbp : base K (p.u x) = p.u x := by
        apply Point.ext; apply AlgHom.ext; intro a; rfl
      rw [hbp] at hbase
      rw [hbase]
      apply LinearMap.ext; intro a
      change q.vector.val.lin ((conjugate (p.u x)).pull a) =
        q.vector.val.lin ((conjugate (p.u x)⁻¹⁻¹).pull a)
      rw [inv_inv]
    have hpx_inv : (p.u x)⁻¹ = p.u x := p.involution x
    change ev (G.adj p.path (G.scalarLie (Polynomial K) q.vector) f) =
      ev (G.scalarLie (Polynomial K) q.vector f)
    rw [show ev (G.adj p.path (G.scalarLie (Polynomial K) q.vector) f) =
      (ev.toLinearMap.comp (G.adj p.path (G.scalarLie (Polynomial K) q.vector))) f from rfl,
      h1, h2, hpx_inv, hfix x]
    exact (LinearMap.congr_fun hev_sc f).symm
  -- Project to `CoeffRing K` via `cut K 3` and apply `Local.Jet.adj_terms`.
  let g : G.Point (CoeffRing K) := Point.extend (Symbol.Jets.cut K 3) p.path
  have hg0 : term G 0 g.eval.toLinearMap = 1 := by
    apply Dual.ext; intro a
    change component 0 (Symbol.Jets.cut K 3 (p.path.eval a)) = G.ε a
    rw [component_cut, Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero, ← Point.specializeAt_eval,
      p.path_at, p.zero]; rfl
  have hg1 : term G 1 g.eval.toLinearMap = p.vector.val := by
    apply Dual.ext; intro a
    change component 1 (Symbol.Jets.cut K 3 (p.path.eval a)) = p.vector.val.lin a
    rw [component_cut, Parameter.vector_apply]; rfl
  have hadj_cut : G.adj g (G.scalarLie (CoeffRing K) q.vector) =
      G.scalarLie (CoeffRing K) q.vector := by
    have h1 := G.adj_extend p.path (G.scalarLie (Polynomial K) q.vector) (Symbol.Jets.cut K 3)
    have hsc : (Symbol.Jets.cut K 3).toLinearMap.comp (G.scalarLie (Polynomial K) q.vector) =
        G.scalarLie (CoeffRing K) q.vector := by
      apply LinearMap.ext; intro a
      change Symbol.Jets.cut K 3 (Polynomial.C (q.vector.val.lin a)) =
        algebraMap K (CoeffRing K) (q.vector.val.lin a)
      rfl
    rw [hadj_poly, hsc] at h1
    exact h1.symm
  have hterm1 := (Local.Jet.adj_terms G g hg0 q.vector).2
  rw [hadj_cut, Local.Jet.scalar_first, hg1] at hterm1
  apply Subtype.ext
  change (G.model.ad p.vector q.vector).val = 0
  rw [G.model_ad, add_comm]
  exact hterm1.symm

/-- **Closed `A₂` conjugation (`cor:pairs`, L2345–2348)**:
For any `ξ ∈ OmegaPos d w` (positive root in `Ω(w)`), choosing an equal-length `A₂` pair
`-ξ = γ + w γ` (`p_γ, p_{wγ}` with `p_{wγ} = n p_γ n`), there exists `x : K` such that
conjugating `n` by `g = p_γ.u x * p_{wγ}.u x` yields `r_ξ.minus.u 1 * n`, which lies in
`F.U * (r_ξ.n * n) * F.U` (moving `n` into the Bruhat cell `B s_ξ w B`!). -/
theorem conj_by_exchanged_A2_pair [IsAlgClosed K] {p : d.RootGroups} (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble) {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w)
    {n : G.Point K} (himp : F.Implements n w.toLinearMap) (hn : n ^ 2 = 1)
    {ξ : F.P} (hξ : ξ ∈ OmegaPos d w) :
    let r_ξ := p.root ξ (mem_OmegaPos.mp hξ).2
    ∃ (γ : F.P) (_ : γ ∈ d.signedRoots) (p_γ : F.Parameter γ) (x : K),
      -ξ = γ + w γ ∧
      (let g := p_γ.u x * (n * p_γ.u x * n)
       g * n * g⁻¹ = r_ξ.minus.u 1 * n) ∧
      ∃ u₁ u₂ : G.Point K, u₁ ∈ F.U ∧ u₂ ∈ F.U ∧
        r_ξ.minus.u 1 * n = u₁ * (r_ξ.n * n) * u₂ := by
  have hs := h.support.signed
  have hn2 : n * n = 1 := by rwa [← pow_two]
  obtain ⟨hξΩ, hξr⟩ := mem_OmegaPos.mp hξ
  have hξfix : w ξ = ξ := (Finset.mem_filter.mp ((mem_Omega d).mp hξΩ).1).2
  have hnegξΩ : -ξ ∈ Omega d w := (mem_Omega_neg_iff d).mp hξΩ
  obtain ⟨γ, hγ, hsum, _, hmet, hdiff, h12, h21, _, _⟩ := Omega_closed_A2 hs hd hw hnegξΩ
  have hwγ : w γ ∈ d.signedRoots := hw.signed_mem hγ
  -- Choose root parameter `p_γ : F.Parameter γ` from `p` (positive or negative).
  let p_γ : F.Parameter γ :=
    if hpos : γ ∈ d.roots then (p.root γ hpos).plus
    else
      have hneg : -γ ∈ d.roots := ((d.mem_signedRoots γ).mp hγ).resolve_left hpos
      have hneg_eq : -(-γ) = γ := neg_neg γ
      hneg_eq ▸ (p.root (-γ) hneg).minus
  have hcast_vec : ∀ (a b : F.P) (q : F.Parameter a) (e : a = b), (e ▸ q).vector = q.vector := by
    rintro _ _ _ rfl; rfl
  have hcast_u : ∀ (a b : F.P) (q : F.Parameter a) (e : a = b) (t : K), (e ▸ q).u t = q.u t := by
    rintro _ _ _ rfl _; rfl
  have hpγ_vec : p_γ.vector = rootVec p γ := by
    dsimp only [p_γ]
    split_ifs with hpos
    · rw [rootVec_of_pos p hpos]
    · have hneg : -γ ∈ d.roots := ((d.mem_signedRoots γ).mp hγ).resolve_left hpos
      rw [rootVec_of_neg hs p hneg]
      exact hcast_vec (-(-γ)) γ (p.root (-γ) hneg).minus (neg_neg γ)
  let p_wγ : F.Parameter (w γ) :=
    Rigidity.Parameter.conjBy p_γ n w.toLinearMap himp hn2 rfl
  have hp_wγ_vec : p_wγ.vector = localAd n p_γ.vector := by
    apply Subtype.ext; apply Dual.ext; intro f
    rw [Parameter.vector_apply]
    change (p_wγ.path.eval f).coeff 1 = p_γ.vector.val.lin ((conjugate n⁻¹).pull f)
    have hninv : n⁻¹ = n := inv_eq_of_mul_eq_one_right hn2
    rw [hninv, Parameter.vector_apply]
    have hpath : p_wγ.path.eval f = p_γ.path.eval ((conjugate n).pull f) := by
      apply Polynomial.funext; intro t
      rw [← Point.specializeAt_eval, p_wγ.path_at, ← Point.specializeAt_eval, p_γ.path_at]
      change (n * p_γ.u t * n).eval f = (p_γ.u t).eval ((conjugate n).pull f)
      have hconj : ((conjugate n).point (p_γ.u t)).eval f = (p_γ.u t).eval ((conjugate n).pull f) := rfl
      rw [← hconj, conjugate_at, hninv]
    rw [hpath]
  let r_ξ := p.root ξ hξr
  have hsum_eq : γ + w γ = -ξ := hsum.symm
  let r_negξ : F.Parameter (γ + w γ) := hsum_eq.symm ▸ r_ξ.minus
  have hr_negξ_u : ∀ t : K, r_negξ.u t = r_ξ.minus.u t := fun t =>
    hcast_u (-ξ) (γ + w γ) r_ξ.minus hsum_eq.symm t
  have hr_negξ_vec : r_negξ.vector = r_ξ.minus.vector :=
    hcast_vec (-ξ) (γ + w γ) r_ξ.minus hsum_eq.symm
  have hspan : ∀ v : G.lie, F.T.Weight (γ + w γ) v → ∃ c : K, v = c • r_negξ.vector := by
    intro v hv
    rw [hr_negξ_vec]
    rw [hsum_eq] at hv
    exact h.minus ξ hξr v hv
  have hhigh : ∀ i j : ℕ, 0 < i → 0 < j → ¬(i = 1 ∧ j = 1) →
      ∀ v : G.lie, F.T.Weight ((i : ℤ) • γ + (j : ℤ) • w γ) v → v = 0 := by
    intro i j hi hj hne11 v hv
    by_contra hv0
    have hnotroot := A2_higher_not_signedRoot hs hd hw hγ hsum hmet h12 h21 hi hj hne11
    have hne0 : (i : ℤ) • γ + (j : ℤ) • w γ ≠ 0 := by
      intro h0
      have hmv : d.metric ((i : ℤ) • γ + (j : ℤ) • w γ) ((i : ℤ) • γ + (j : ℤ) • w γ) = 0 := by
        rw [h0]; simp [Data.metric]
      have hmet_wγ : d.metric (w γ) (w γ) = d.metric γ γ := hw.metric_eq γ γ
      have hmet_gw : 2 * d.metric γ (w γ) = -d.metric γ γ := by
        have h1 : d.metric (γ + w γ) (γ + w γ) = d.metric γ γ := by rw [← hsum, hmet]
        rw [d.index_metric_add, metric_add_right, metric_add_right, d.metric_symm (w γ) γ, hmet_wγ] at h1
        omega
      have h1 : d.metric ((i : ℤ) • γ + (j : ℤ) • w γ) ((i : ℤ) • γ + (j : ℤ) • w γ) =
          (i : ℤ) ^ 2 * d.metric γ γ + 2 * (i : ℤ) * (j : ℤ) * d.metric γ (w γ) +
            (j : ℤ) ^ 2 * d.metric (w γ) (w γ) := by
        simp only [d.index_metric_add, metric_add_right, d.metric_smul, metric_smul_right,
          d.metric_symm (w γ) γ]; ring
      have hmg := signedRoot_metric_pos hγ
      nlinarith [sq_nonneg ((i : ℤ) - (j : ℤ))]
    exact hnotroot ((d.mem_signedRoots _).mpr (h.support _ hne0 _ hv0 hv))
  obtain ⟨c, hc⟩ := commutator_eq_root p_γ p_wγ r_negξ hspan hhigh
  have hc0 : c ≠ 0 := by
    intro h0
    have hcomm : ∀ x y : K, p_γ.u x * p_wγ.u y = p_wγ.u y * p_γ.u x := by
      intro x y
      have h1 := hc x y
      rw [h0, zero_mul, zero_mul, r_negξ.zero] at h1
      exact mul_inv_eq_one.mp h1
    have had0 := ad_eq_zero_of_commute p_γ p_wγ hcomm
    rw [hp_wγ_vec, hpγ_vec] at had0
    -- `localAd n (rootVec p γ) = c' • rootVec p (w γ)` with `c' ≠ 0`, contradicting `ad ≠ 0`!
    obtain ⟨c', hc'⟩ := h.multiple (d.signedRoot_ne ⟨w γ, hwγ⟩) (rootVec_weight hs p hwγ)
      (rootVec_ne h hwγ) (himp.adjoint (rootVec_weight hs p hγ))
    have hc'0 : c' ≠ 0 := fun hz =>
      (localAdEquiv n).map_ne_zero_iff.mpr (rootVec_ne h hγ) (by
        change localAd n (rootVec p γ) = 0; rw [hc', hz, zero_smul])
    rw [hc', map_smul, smul_eq_zero] at had0
    have had_ne : G.model.ad (rootVec p γ) (rootVec p (w γ)) ≠ 0 := by
      -- Equal-length witness with `γ - w γ ∉ Φ` has `[E_γ, E_{wγ}] ≠ 0` by `mem_Omega_iff_ad_ne_zero`?
      -- Check directly via `mem_Omega_iff_ad_ne_zero`? Actually we know `c' ≠ 0`, and by `Omega_closed_A2`
      -- `⟨-ξ, γ^∨⟩ = 1` and `γ - w γ ∉ Φ`, so let's check via `bracket_criterion` or `mem_Omega_iff_ad_ne_zero`!
      -- Wait: `mem_Omega_iff_ad_ne_zero` gives `∃ γ', ...` not necessarily THIS `γ`, so let's show
      -- `G.model.ad (rootVec p γ) (rootVec p (w γ)) ≠ 0` for THIS `γ` (since `⟨-ξ, γ^∨⟩ = 1`, `γ - w γ ∉ Φ`):
      have hnegξs : -ξ ∈ d.signedRoots := signed_neg ((d.mem_signedRoots _).mpr (.inl hξr))
      obtain ⟨a, ha, u, g, hdom, hg, huγ, hmet_u, hus⟩ := exists_weyl_dominant h.support hγ
      let gd : d.DominantRoot a := ⟨h.support, hd, ha, hdom⟩
      let δ := u (w γ)
      have hδ : δ ∈ d.signedRoots := hus (w γ) hwγ
      have hpair_ξ : Lattice.pair (-ξ) (WeylInvolutions.signedCoroot d γ) = 1 := by
        have hm1 := metric_pair_signed hs hγ (-ξ)
        have hm_gw : 2 * d.metric γ (w γ) = -d.metric γ γ := by
          have h1 : d.metric (γ + w γ) (γ + w γ) = d.metric γ γ := by rw [← hsum, hmet]
          rw [d.index_metric_add, metric_add_right, metric_add_right, d.metric_symm (w γ) γ,
            hw.metric_eq γ γ] at h1; omega
        have hm2 : 2 * d.metric (-ξ) γ = d.metric γ γ := by
          rw [hsum, d.index_metric_add, d.metric_symm (w γ) γ]; omega
        exact mul_right_cancel₀ (signedRoot_metric_pos hγ).ne' (by linarith)
      have hδp : Lattice.pair δ (d.coroot a) = 1 := by
        have h1 : Lattice.pair (u (w γ)) (WeylInvolutions.signedCoroot d (u γ)) =
            Lattice.pair (w γ) (WeylInvolutions.signedCoroot d γ) := by
          have hm1 := metric_pair_signed hs (hus γ hγ) (u (w γ))
          have hm2 := metric_pair_signed hs hγ (w γ)
          rw [hmet_u, hmet_u] at hm1
          exact mul_right_cancel₀ (signedRoot_metric_pos hγ).ne' (hm1.trans hm2.symm)
        have h2 : WeylInvolutions.signedCoroot d (u γ) = -d.coroot a := by
          rw [huγ, WeylInvolutions.signedCoroot_of_neg_mem_roots hs (by rwa [neg_neg]), neg_neg]
        rw [h2, pair_neg] at h1
        have h3 : Lattice.pair (-ξ) (WeylInvolutions.signedCoroot d γ) =
            2 + Lattice.pair (w γ) (WeylInvolutions.signedCoroot d γ) := by
          rw [hsum, add_pair, pair_signedCoroot_self hs hγ]
        change Lattice.pair (u (w γ)) (d.coroot a) = 1; omega
      have hnot_root : a + δ ∉ d.roots := by
        intro hroot
        have hsub_eq : u (γ - w γ) = -(a + δ) := by
          rw [map_sub, huγ]; change -a - u (w γ) = -(a + u (w γ)); abel
        have hsig : u (γ - w γ) ∈ d.signedRoots := by
          rw [hsub_eq]; exact signed_neg ((d.mem_signedRoots _).mpr (.inl hroot))
        have himg : d.signedRoots.image u = d.signedRoots :=
          Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hus)
            (by rw [Finset.card_image_of_injective _ u.injective])
        rw [← himg, Finset.mem_image] at hsig
        obtain ⟨y, hy, hyu⟩ := hsig
        exact hdiff ((u.injective hyu) ▸ hy)
      rw [ad_rootVec_ne_zero_iff_weyl h hg hus hγ hwγ, huγ, rootVec_neg_pos hs p ha]
      intro hz
      exact rootVec_ne h hδ (gd.single_injective hδp hnot_root (rootVec_weight hs p hδ) hz)
    exact had0.elim hc'0 had_ne
  -- Choose `x : K` with `x ^ 2 = c⁻¹`, so `c * x * x = 1`.
  obtain ⟨x, hx⟩ := exists_pow_two_pow_eq (K := K) 1 c⁻¹
  rw [pow_one] at hx
  have hcx : c * x * x = 1 := by
    rw [mul_assoc, ← pow_two, hx, mul_inv_cancel₀ hc0]
  refine ⟨γ, hγ, p_γ, x, hsum, ?_, ?_⟩
  · -- Compute `g * n * g⁻¹ = r_ξ.minus.u 1 * n` for `g = p_γ.u x * p_wγ.u x`.
    dsimp only
    have hp1 : (p_γ.u x)⁻¹ = p_γ.u x := p_γ.involution x
    have hp2 : (p_wγ.u x)⁻¹ = p_wγ.u x := p_wγ.involution x
    have hpw_eq : p_wγ.u x = n * p_γ.u x * n := rfl
    have hconj_g : (p_γ.u x * p_wγ.u x) * n * (p_γ.u x * p_wγ.u x)⁻¹ =
        (p_γ.u x * p_wγ.u x * (p_wγ.u x * p_γ.u x)⁻¹) * n := by
      rw [mul_inv_rev, mul_inv_rev, hp1, hp2, hpw_eq]
      simp only [mul_assoc, hn2, mul_one]
    rw [← hpw_eq, hconj_g, hc x x, hcx, hr_negξ_u 1]
  · -- Express `r_ξ.minus.u 1 * n = u₁ * (r_ξ.n * n) * u₂` with `u₁, u₂ ∈ F.U`.
    have hgauss := r_ξ.gauss (1 : Kˣ)
    have hco1 : cocharacter (d.coroot ξ) (1 : Kˣ) = 1 := funext fun _ => one_zpow _
    rw [Units.val_one, inv_one, Units.val_one, hco1, map_one, mul_one] at hgauss
    have hu₂_mem : n * r_ξ.plus.u 1 * n ∈ F.U := by
      let p_conj : F.Parameter ξ :=
        Rigidity.Parameter.conjBy r_ξ.plus n w.toLinearMap himp hn2 hξfix
      obtain ⟨c_ξ, hc_ξ⟩ := Rigidity.Parameter.unique_up_to_scale h.support hd (h.rank ht)
        ((d.mem_signedRoots _).mpr (.inl hξr)) p_conj r_ξ.plus (h.plus_nonzero hξr)
      have h1 : n * r_ξ.plus.u 1 * n = r_ξ.plus.u (c_ξ * 1) := hc_ξ 1
      rw [h1]
      exact r_ξ.positive (c_ξ * 1)
    refine ⟨r_ξ.plus.u 1, n * r_ξ.plus.u 1 * n, r_ξ.positive 1, hu₂_mem, ?_⟩
    rw [hgauss]
    calc r_ξ.plus.u 1 * r_ξ.n * r_ξ.plus.u 1 * n
        = r_ξ.plus.u 1 * (r_ξ.n * n) * (n * r_ξ.plus.u 1 * n) := by
          calc r_ξ.plus.u 1 * r_ξ.n * r_ξ.plus.u 1 * n
              = r_ξ.plus.u 1 * r_ξ.n * (n * n) * r_ξ.plus.u 1 * n := by rw [hn2, mul_one]
            _ = r_ξ.plus.u 1 * (r_ξ.n * n) * (n * r_ξ.plus.u 1 * n) := by simp only [mul_assoc]

end A2Conjugation

/-- **Corollary `cor:pairs` (`eq:pairs` face occurrence criterion)**:
for opposition-stable `J` with `w = w₀ w_J` fixing `J` pointwise:
1. `D_J d J = p(w) + r(w) + |Ω(w)| ↔ Ω(w) = ∅`.
2. `J' := J \ Ω⁺(w)` is opposition-stable with `D_J d J' = p(w) + r(w) + |Ω(w)|`. -/
theorem cor_pairs_face_criterion {J : Finset F.P} (h : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hex : d.Expansion) (wrep : d.Representative)
    (hJ : OppositionStable d J) (hwJ : ∀ α ∈ J, wOppFace h hJ α = α) :
    let w := wOppFace h hJ
    (D_J d J = p_w d w + r_w w + (Omega d w).card ↔ Omega d w = ∅) ∧
    OppositionStable d (J \ OmegaPos d w) ∧
    D_J d (J \ OmegaPos d w) = p_w d w + r_w w + (Omega d w).card := by
  have hD := D_J_eq_p_w_add_r_w h o hex wrep hJ hwJ
  have hsdiff := D_J_sdiff_OmegaPos h hd o hex wrep hJ hwJ
  refine ⟨?_, oppositionStable_sdiff_OmegaPos h hd o hex wrep hJ hwJ, hsdiff.2.2.2.2.2⟩
  constructor
  · intro heq
    have h0 : (Omega d (wOppFace h hJ)).card = 0 := by omega
    exact Finset.card_eq_zero.mp h0
  · intro hempty
    rw [hempty, Finset.card_empty, add_zero]
    exact hD

end PairsFaceCriterion

/-! ## Section 8: `cor:square-index` — When Are All Invariants Squares? -/

section SquareIndex

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The root-system consequences of `d.f = 0` (`cor:square-index`, L2380–2386):
1. The cascade coroots `{β^∨ | β ∈ d.cascade}` are `𝔽₂`-linearly independent in `F.Y / 2 F.Y`.
2. Every long negated root lies in `±d.cascade` (excluding types `B, D, E, F_4, G_2`).
3. No two distinct opposition-fixed simple roots are adjacent (excluding type `C_n`, `n ≥ 2`). -/
structure DefectZeroRootType (d : F.Data) : Prop where
  coroot_indep :
    LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val))
  long_in_cascade :
    ∀ γ ∈ d.signedRoots, d.w₀ γ = -γ →
      (∀ β ∈ d.cascade, Lattice.pair γ (d.coroot β) ≠ 0 → d.metric β β ≤ d.metric γ γ) →
      γ ∈ d.cascade ∨ -γ ∈ d.cascade
  no_adjacent_fixed :
    ∀ α ∈ simpleRoots d.roots, ∀ β ∈ simpleRoots d.roots,
      α ≠ β → -d.w₀ α = α → -d.w₀ β = β → Lattice.pair α (d.coroot β) = 0

/-- **Unconditional root-type deduction from `d.f = 0` (`cor:square-index`, L2380–2386)**. -/
theorem defect_zero_rootType (red : G.Reductive) (hf : d.f = 0) :
    DefectZeroRootType d := by
  obtain ⟨hsupp, _, hexp, ⟨wrep⟩⟩ := reductive_root_hypotheses d red
  have hw := wrep.involutive
  have ht₀ : d.t₀ = d.r := by
    have h1 := hexp.orbit_defect hw
    omega
  have hsum := hexp.orbit_cascade_rank hw (ZMod 2)
  rw [ht₀] at hsum
  have hcard : d.cascade.card = d.r := hexp.rank hw
  have hpsi_le : Module.finrank (ZMod 2) (LinearMap.range (d.orbitPsi (ZMod 2))) ≤ d.r := by
    have h1 := LinearMap.finrank_range_le (d.orbitPsi (ZMod 2))
    rwa [Module.finrank_pi, Fintype.card_coe, hcard] at h1
  have halpha_le : Module.finrank (ZMod 2) (LinearMap.range (d.orbitAlpha (ZMod 2))) ≤ d.r := by
    have h1 := Submodule.finrank_le (LinearMap.range (d.orbitAlpha (ZMod 2)))
    rwa [Module.finrank_pi, Fintype.card_coe, hcard] at h1
  have hpsi_eq : Module.finrank (ZMod 2) (LinearMap.range (d.orbitPsi (ZMod 2))) = d.r := by omega
  have hker_bot : LinearMap.ker (d.orbitPsi (ZMod 2)) = ⊥ := by
    have hrk := (d.orbitPsi (ZMod 2)).finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_coe, hcard, hpsi_eq] at hrk
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker (d.orbitPsi (ZMod 2))) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0
  have hindep := (coroot_indep_iff_orbitPsi_ker_bot d).mpr hker_bot
  exact ⟨hindep,
    fun γ hγ hneg hlong => coroot_indep_forces_long_in_cascade hsupp.signed hexp hindep hγ hneg hlong,
    fun α hα β hβ hne hαf hβf =>
      defect_zero_no_adjacent_fixed_of_f_zero hsupp.signed hexp hw hf hα hβ hne hαf hβf⟩

/-- Explicit external-theorem hypothesis for Donkin's normality theorem in type `A`
(`cor:square-index`, L2386–2387): when `d.f = 0` forces `DefectZeroRootType d` (leaving only
type `A` components), the reduced square-zero nilpotent cone `G.Cone` and reduced involution locus
`G.Involutions` are normal. -/
def DonkinTypeANormality (G : AffineGroup K A) (F : G.Flag) (d : F.Data) : Prop :=
  DefectZeroRootType d → IsIntegrallyClosed G.Cone ∧ IsIntegrallyClosed G.Involutions

/-- **Corollary `cor:square-index`**:
Each of `T_G = k[𝕀]²` and `H_G = k[ℕ]²` is equivalent to `d.f = 0` (under the explicit
`DonkinTypeANormality` hypothesis for the type `A` normality step). -/
theorem cor_square_index (red : G.Reductive) (hDonkin : DonkinTypeANormality G F d)
    {n : G.Point K} {hn : n ^ 2 = 1} {x : G.lie} {hx : G.rsq x = 0}
    (o : d.OrbitOnExt red n hn x hx) (r : d.OrbitRanks red.smooth n hn x hx) :
    ((↑(OrbitRow.middle red.tateEvaluation.toAlgHom).range : Set G.Involutions) =
        {b | ∃ a : G.Involutions, a ^ 2 = b} ↔ d.f = 0) ∧
    ((↑(OrbitRow.middle red.extEvaluation.toAlgHom).range : Set G.Cone) =
        {b | ∃ a : G.Cone, a ^ 2 = b} ↔ d.f = 0) := by
  obtain ⟨hg, hl⟩ := o.conclusions r
  constructor
  · rw [hg.locus, hg.smooth]
    exact ⟨fun h => h.1, fun hf => ⟨hf, (hDonkin (defect_zero_rootType red hf)).2⟩⟩
  · rw [hl.locus, hl.smooth]
    exact ⟨fun h => h.1, fun hf => ⟨hf, (hDonkin (defect_zero_rootType red hf)).1⟩⟩

/-- **Corollary `cor:square-index` (orbit closures, L2397–2399)**:
when `A_V = k[V]²` on the ambient variety `V`, surjectivity of restriction `A_V → A_Z` and
`k[V] → k[Z]` forces `A_Z = k[Z]²`, so every orbit closure `Z ⊆ V` is normal and its
scheme-theoretic stabilizer is smooth (`e_Z = 0`). -/
theorem cor_square_index_orbit_closures {B_V A_V B_Z A_Z : Type}
    [CommRing B_V] [Algebra K B_V] [CommRing A_V] [Algebra K A_V]
    [CommRing B_Z] [Algebra K B_Z] [Algebra.FiniteType K B_Z]
    [CommRing A_Z] [Algebra K A_Z]
    (red : G.Reductive)
    {X_V : G.AlgebraAction B_V} {X_Z : G.AlgebraAction B_Z}
    {f_V : A_V →ₐ[K] X_V.firstInvariants} {f_Z : A_Z →ₐ[K] X_Z.firstInvariants}
    (res_B : B_V →ₐ[K] B_Z) (res_A : A_V →ₐ[K] A_Z)
    (hres_B_surj : Function.Surjective res_B)
    (hres_A_surj : Function.Surjective res_A)
    (hcomm : ∀ a : A_V, (f_Z (res_A a)).val = res_B (f_V a).val)
    (hV_sq : (↑(OrbitRow.middle f_V).range : Set B_V) = {b | ∃ a : B_V, a ^ 2 = b})
    {y : B_Z →ₐ[K] K} {D e : ℕ}
    (hZ : X_Z.OrbitRow y f_Z F D)
    (hr : Module.finrank K (LinearMap.range (X_Z.orbitDifferential y)) + e = D) :
    (↑(OrbitRow.middle f_Z).range : Set B_Z) = {b | ∃ a : B_Z, a ^ 2 = b} ∧
    e = 0 ∧
    (X_Z.schemeStabilizer y).scheme.Smooth ∧
    IsIntegrallyClosed B_Z := by
  have hZ_sq : (↑(OrbitRow.middle f_Z).range : Set B_Z) = {b | ∃ a : B_Z, a ^ 2 = b} := by
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, rfl⟩ := hres_A_surj x
      have hu : (OrbitRow.middle f_V u) ∈ (↑(OrbitRow.middle f_V).range : Set B_V) := ⟨u, rfl⟩
      rw [hV_sq] at hu
      obtain ⟨a, ha⟩ := hu
      refine ⟨res_B a, ?_⟩
      change (res_B a) ^ 2 = (f_Z (res_A u)).val
      rw [← map_pow, ha, hcomm u]
      rfl
    · rintro ⟨a, rfl⟩
      obtain ⟨a₀, rfl⟩ := hres_B_surj a
      have ha0 : a₀ ^ 2 ∈ (↑(OrbitRow.middle f_V).range : Set B_V) := by
        rw [hV_sq]; exact ⟨a₀, rfl⟩
      obtain ⟨u, hu⟩ := ha0
      refine ⟨res_A u, ?_⟩
      change (f_Z (res_A u)).val = (res_B a₀) ^ 2
      rw [hcomm u, ← map_pow]
      exact congrArg res_B hu
  have hc := hZ.conclusions red hr
  obtain ⟨hsm, hnorm⟩ := hc.locus.mp hZ_sq
  exact ⟨hZ_sq, hc.smooth.mp hsm, hsm, hnorm⟩

end SquareIndex

/-! ## Section 9: `cor:smooth` — Rank-1 Models, Quadric Cone Singularity, and Lattice Criteria -/

section SmoothLoci

open PGL2.Cotner Symbol.Jets

section GeneralSmoothAlgebra

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

theorem smoothAlgebra_of_equiv (e : R ≃ₐ[K] S) (hR : SmoothAlgebra K R) :
    SmoothAlgebra K S := by
  intro T₁ T₂ _ _ _ _ p hp hsq f
  obtain ⟨g, hg⟩ := hR p hp hsq (f.comp e.toAlgHom)
  refine ⟨g.comp e.symm.toAlgHom, ?_⟩
  apply AlgHom.ext; intro x
  change p (g (e.symm x)) = f x
  have h1 := AlgHom.congr_fun hg (e.symm x)
  simpa using h1

theorem smoothAlgebra_k : SmoothAlgebra K K := by
  intro T₁ T₂ _ _ _ _ p _ _ f
  refine ⟨Algebra.ofId K T₁, ?_⟩
  apply AlgHom.ext; intro c
  change p (algebraMap K T₁ c) = f (algebraMap K K c)
  rw [AlgHom.commutes, AlgHom.commutes]

theorem smoothAlgebra_mvPolynomial (ι : Type) : SmoothAlgebra K (MvPolynomial ι K) := by
  intro T₁ T₂ _ _ _ _ p hp _ f
  choose a ha using fun i : ι => hp (f (MvPolynomial.X i))
  refine ⟨MvPolynomial.aeval a, ?_⟩
  apply MvPolynomial.algHom_ext; intro i
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, ha i]

theorem smoothAlgebra_tensor (hR : SmoothAlgebra K R) (hS : SmoothAlgebra K S) :
    SmoothAlgebra K (R ⊗[K] S) := by
  intro T₁ T₂ _ _ _ _ p hp hsq f
  obtain ⟨gR, hgR⟩ := hR p hp hsq (f.comp Algebra.TensorProduct.includeLeft)
  obtain ⟨gS, hgS⟩ := hS p hp hsq (f.comp Algebra.TensorProduct.includeRight)
  refine ⟨Algebra.TensorProduct.lift gR gS (fun _ _ => Commute.all _ _), ?_⟩
  apply Algebra.TensorProduct.ext'
  intro r s
  rw [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_mul]
  have h1 := AlgHom.congr_fun hgR r
  have h2 := AlgHom.congr_fun hgS s
  change p (gR r) * p (gS s) = f (r ⊗ₜ[K] s)
  rw [show p (gR r) = (p.comp gR) r from rfl, show p (gS s) = (p.comp gS) s from rfl, h1, h2]
  change f (r ⊗ₜ[K] (1 : S)) * f ((1 : R) ⊗ₜ[K] s) = f (r ⊗ₜ[K] s)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem smoothAlgebra_of_retract (i : R →ₐ[K] S) (r : S →ₐ[K] R)
    (hri : r.comp i = AlgHom.id K R) (hS : SmoothAlgebra K S) :
    SmoothAlgebra K R := by
  intro T₁ T₂ _ _ _ _ p hp hsq f
  obtain ⟨g, hg⟩ := hS p hp hsq (f.comp r)
  refine ⟨g.comp i, ?_⟩
  apply AlgHom.ext; intro x
  have h1 := AlgHom.congr_fun hg (i x)
  have h2 := AlgHom.congr_fun hri x
  change p (g (i x)) = f x
  rw [show p (g (i x)) = (p.comp g) (i x) from rfl, hg, AlgHom.comp_apply,
    show r (i x) = (r.comp i) x from rfl, h2, AlgHom.id_apply]

/-- **Universal non-smoothness criterion for the char-2 quadric cone `x² + y z = 0`**:
if `x, y, z : R` satisfy `x² + y z = 0` and there is a `K`-algebra hom `φ : R →ₐ[K] Trunc K 2`
sending `(x, y, z) ↦ (t, 0, 0)`, then `¬ SmoothAlgebra K R`. -/
theorem quadricCone_not_smooth [CharP K 2] {x y z : R} (hrel : x ^ 2 + y * z = 0)
    (φ : R →ₐ[K] Trunc K 2) (hx : φ x = cut K 2 Polynomial.X) (hy : φ y = 0) (hz : φ z = 0) :
    ¬ SmoothAlgebra K R := by
  intro hsm
  let proj : Trunc K 3 →ₐ[K] Trunc K 2 :=
    Ideal.Quotient.liftₐ _ (cut K (B := K) 2) (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      change cut K 2 (Polynomial.X ^ 3 * q) = 0
      rw [show Polynomial.X ^ 3 = Polynomial.X ^ 2 * Polynomial.X by ring, mul_assoc, map_mul,
        show cut K 2 (Polynomial.X ^ 2) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul])
  have hproj_cut : ∀ p : Polynomial K, proj (cut K 3 p) = cut K 2 p := fun _ => rfl
  have hproj_surj : Function.Surjective proj := fun u => by
    obtain ⟨p, rfl⟩ := cut_surjective (K := K) 2 u
    exact ⟨cut K 3 p, rfl⟩
  have hproj_sq : ∀ u v : Trunc K 3, proj u = 0 → proj v = 0 → u * v = 0 := by
    intro u v hu hv
    obtain ⟨p, rfl⟩ := cut_surjective (K := K) 3 u
    obtain ⟨q, rfl⟩ := cut_surjective (K := K) 3 v
    rw [hproj_cut] at hu hv
    have hp : Polynomial.X ^ 2 ∣ p :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu)
    have hq : Polynomial.X ^ 2 ∣ q :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv)
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [Ideal.mem_span_singleton]
    exact ⟨Polynomial.X * p' * q', by ring⟩
  obtain ⟨ψ, hψ⟩ := hsm proj hproj_surj hproj_sq φ
  have hψx : proj (ψ x) = cut K 2 Polynomial.X := by
    rw [← AlgHom.comp_apply, hψ, hx]
  have hψy : proj (ψ y) = 0 := by
    rw [← AlgHom.comp_apply, hψ, hy]
  have hψz : proj (ψ z) = 0 := by
    rw [← AlgHom.comp_apply, hψ, hz]
  have hyz0 : ψ y * ψ z = 0 := hproj_sq _ _ hψy hψz
  have hx2 : (ψ x) ^ 2 = 0 := by
    have h0 := congrArg ψ hrel
    rw [map_add, map_pow, map_mul, map_zero, hyz0, add_zero] at h0
    exact h0
  obtain ⟨p, hp⟩ := cut_surjective (K := K) 3 (ψ x)
  rw [← hp, hproj_cut] at hψx
  have h01 : p.coeff 0 = 0 ∧ p.coeff 1 = 1 := by
    have hdiff : Polynomial.X ^ 2 ∣ p - Polynomial.X := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change cut K 2 (p - Polynomial.X) = 0
      rw [map_sub, hψx, sub_self]
    obtain ⟨q, hq⟩ := hdiff
    have hp_eq : p = Polynomial.X + Polynomial.X ^ 2 * q := by
      have := eq_add_of_sub_eq hq; rwa [add_comm] at this
    constructor
    · rw [hp_eq, Polynomial.coeff_add, Polynomial.coeff_X_zero, zero_add,
        Polynomial.coeff_X_pow_mul']
      simp
    · rw [hp_eq, Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_X_pow_mul']
      simp
  have hc2 : Local.Jet.component 2 ((ψ x) ^ 2) = 1 := by
    rw [← hp, pow_two, component_mul_two, component_cut, component_cut, component_cut,
      Fin.val_zero, h01.1, zero_mul, mul_zero, zero_add, add_zero]
    change p.coeff 1 * p.coeff 1 = 1
    rw [h01.2, mul_one]
  rw [hx2, map_zero] at hc2
  exact zero_ne_one hc2

end GeneralSmoothAlgebra

section RankOneSmoothness

variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] PGL2.finite_type

/-- Explicit `K`-algebra hom `PGL2.E K →ₐ[K] Trunc K 2` sending `U*V ↦ t` and `U², V² ↦ 0`. -/
def pgl2EvenToTrunc2 : PGL2.E K →ₐ[K] Trunc K 2 :=
  let m00 : Fin 2 →₀ ℕ := 0
  let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have heven_deg : ∀ f ∈ PGL2.E K, ∀ d : Fin 2 →₀ ℕ,
      f.coeff d ≠ 0 → Even (d 0 + d 1) := by
    intro f hf
    refine Algebra.adjoin_induction
      (p := fun g _ => ∀ d : Fin 2 →₀ ℕ, g.coeff d ≠ 0 → Even (d 0 + d 1))
      ?_ ?_ ?_ ?_ hf
    · rintro g (rfl | rfl | rfl) d hd
      · have h2 : PGL2.U K ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : K) := by
          rw [pow_two, PGL2.U, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
            ← Finsupp.single_add]
        rw [h2, MvPolynomial.coeff_monomial] at hd
        by_cases h : Finsupp.single (0 : Fin 2) 2 = d
        · subst h; simp
        · exact (hd (ite_eq_right h)).elim
      · have h11 : PGL2.U K * PGL2.V K = MvPolynomial.monomial m11 (1 : K) := by
          rw [PGL2.U, PGL2.V, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [h11, MvPolynomial.coeff_monomial] at hd
        by_cases h : m11 = d
        · subst h; simp [m11]
        · exact (hd (ite_eq_right h)).elim
      · have h2 : PGL2.V K ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : K) := by
          rw [pow_two, PGL2.V, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
            ← Finsupp.single_add]
        rw [h2, MvPolynomial.coeff_monomial] at hd
        by_cases h : Finsupp.single (1 : Fin 2) 2 = d
        · subst h; simp
        · exact (hd (ite_eq_right h)).elim
    · intro c d hd
      rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C] at hd
      by_cases h : 0 = d
      · subst h; simp
      · exact (hd (ite_eq_right h)).elim
    · intro g₁ g₂ _ _ h₁ h₂ d hd
      change (g₁ + g₂).coeff d ≠ 0 at hd
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
      by_cases hg1 : g₁.coeff d = 0
      · rw [hg1, zero_add] at hd; exact h₂ d hd
      · exact h₁ d hg1
    · intro g₁ g₂ _ _ h₁ h₂ d hd
      rw [MvPolynomial.coeff_mul] at hd
      obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      have hne1 : g₁.coeff a ≠ 0 := left_ne_zero_of_mul hne
      have hne2 : g₂.coeff b ≠ 0 := right_ne_zero_of_mul hne
      have hsum : a + b = d := Finset.mem_antidiagonal.mp hab
      rw [← hsum, Finsupp.add_apply, Finsupp.add_apply]
      have heq : a 0 + b 0 + (a 1 + b 1) = (a 0 + a 1) + (b 0 + b 1) := by omega
      rw [heq]
      exact (h₁ a hne1).add (h₂ b hne2)
  let t : Trunc K 2 := cut K 2 Polynomial.X
  have ht2 : t * t = 0 := by
    change cut K 2 Polynomial.X * cut K 2 Polynomial.X = 0
    rw [← map_mul, ← pow_two]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  { toFun := fun f => algebraMap K (Trunc K 2) (f.val.coeff m00) + f.val.coeff m11 • t
    map_one' := by
      have h0 : (1 : PGL2.P K).coeff m00 = 1 := by simp [m00]
      have h1 : (1 : PGL2.P K).coeff m11 = 0 := by
        rw [MvPolynomial.coeff_one, ite_eq_right]
        intro h
        have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
        simp [m11] at this
      change algebraMap K (Trunc K 2) ((1 : PGL2.P K).coeff m00) + (1 : PGL2.P K).coeff m11 • t = 1
      rw [h0, h1, map_one, zero_smul, add_zero]
    map_zero' := by simp
    map_add' := fun f g => by
      change algebraMap K (Trunc K 2) ((f.val + g.val).coeff m00) + (f.val + g.val).coeff m11 • t = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, map_add, add_smul]
      abel
    map_mul' := fun f g => by
      have h00 : (f.val * g.val).coeff m00 = f.val.coeff m00 * g.val.coeff m00 := by
        rw [MvPolynomial.coeff_mul]
        have hant : Finset.antidiagonal m00 = {(m00, m00)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq, m00]
          exact add_eq_zero
        rw [hant, Finset.sum_singleton]
      have h11 : (f.val * g.val).coeff m11 =
          f.val.coeff m00 * g.val.coeff m11 + f.val.coeff m11 * g.val.coeff m00 := by
        rw [MvPolynomial.coeff_mul]
        let s0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
        let s1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
        have hant_sub : ∀ ab ∈ Finset.antidiagonal m11,
            ab = (m00, m11) ∨ ab = (m11, m00) ∨ ab = (s0, s1) ∨ ab = (s1, s0) := by
          rintro ⟨a, b⟩ hab
          have hsum := Finset.mem_antidiagonal.mp hab
          have h0 : a 0 + b 0 = 1 := by
            have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hsum; simpa [m11] using this
          have h1 : a 1 + b 1 = 1 := by
            have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) hsum; simpa [m11] using this
          have hext : ∀ (u v : Fin 2 →₀ ℕ), u 0 = v 0 → u 1 = v 1 → u = v := by
            intro u v h0' h1'; ext i; fin_cases i <;> assumption
          have ha0 : a 0 = 0 ∨ a 0 = 1 := by omega
          have ha1 : a 1 = 0 ∨ a 1 = 1 := by omega
          rcases ha0 with h'0 | h'0 <;> rcases ha1 with h'1 | h'1
          · left; exact Prod.ext (hext a m00 h'0 h'1) (hext b m11 (by simp [m11]; omega) (by simp [m11]; omega))
          · right; right; right
            exact Prod.ext (hext a s1 (by simp [s1]; omega) (by simp [s1]; omega))
              (hext b s0 (by simp [s0]; omega) (by simp [s0]; omega))
          · right; right; left
            exact Prod.ext (hext a s0 (by simp [s0]; omega) (by simp [s0]; omega))
              (hext b s1 (by simp [s1]; omega) (by simp [s1]; omega))
          · right; left
            exact Prod.ext (hext a m11 (by simp [m11]; omega) (by simp [m11]; omega))
              (hext b m00 (by simp [m00]; omega) (by simp [m00]; omega))
        have hfs0 : f.val.coeff s0 = 0 := by
          by_contra hne; have := heven_deg f.val f.property s0 hne; simp [s0] at this
        have hfs1 : f.val.coeff s1 = 0 := by
          by_contra hne; have := heven_deg f.val f.property s1 hne; simp [s1] at this
        have hne_pair : (m00, m11) ≠ (m11, m00) := by
          intro h
          have := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 0) h
          simp [m00, m11] at this
        have hm1 : (m00, m11) ∈ Finset.antidiagonal m11 := Finset.mem_antidiagonal.mpr (zero_add m11)
        have hm2 : (m11, m00) ∈ Finset.antidiagonal m11 := Finset.mem_antidiagonal.mpr (add_zero m11)
        rw [← Finset.sum_subset (show ({(m00, m11), (m11, m00)} : Finset _) ⊆ Finset.antidiagonal m11 by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hm1; exact hm2)]
        · rw [Finset.sum_pair hne_pair]
        · intro ab hab hnot
          rcases hant_sub ab hab with rfl | rfl | rfl | rfl
          · exact (hnot (Finset.mem_insert_self _ _)).elim
          · exact (hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
          · simp [hfs0]
          · simp [hfs1]
      change algebraMap K (Trunc K 2) ((f.val * g.val).coeff m00) + (f.val * g.val).coeff m11 • t =
        (algebraMap K (Trunc K 2) (f.val.coeff m00) + f.val.coeff m11 • t) *
        (algebraMap K (Trunc K 2) (g.val.coeff m00) + g.val.coeff m11 • t)
      rw [h00, h11, map_mul, add_smul, add_mul, mul_add, mul_add, smul_mul_smul_comm, ht2,
        smul_zero, add_zero]
      have hsmul : ∀ (c : K) (x : Trunc K 2), c • x = algebraMap K (Trunc K 2) c * x :=
        fun c x => Algebra.smul_def c x
      simp only [hsmul, map_mul]
      ring
    commutes' := fun c => by
      have h0 : (algebraMap K (PGL2.P K) c).coeff m00 = c := by
        rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C, ite_eq_left rfl]
      have h1 : (algebraMap K (PGL2.P K) c).coeff m11 = 0 := by
        rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C, ite_eq_right]
        intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp [m11] at this
      change algebraMap K (Trunc K 2) ((algebraMap K (PGL2.P K) c).coeff m00) +
        (algebraMap K (PGL2.P K) c).coeff m11 • t = algebraMap K (Trunc K 2) c
      rw [h0, h1, zero_smul, add_zero] }

theorem pgl2Even_not_smooth : ¬ SmoothAlgebra K (PGL2.E K) := by
  let xE : PGL2.E K := ⟨PGL2.U K * PGL2.V K, Algebra.subset_adjoin (by simp)⟩
  let yE : PGL2.E K := ⟨PGL2.U K ^ 2, Algebra.subset_adjoin (by simp)⟩
  let zE : PGL2.E K := ⟨PGL2.V K ^ 2, Algebra.subset_adjoin (by simp)⟩
  have hrel : xE ^ 2 + yE * zE = 0 := by
    apply Subtype.ext
    change (PGL2.U K * PGL2.V K) ^ 2 + PGL2.U K ^ 2 * PGL2.V K ^ 2 = 0
    rw [mul_pow]
    exact CharTwo.add_self_eq_zero _
  have hx : pgl2EvenToTrunc2 K xE = cut K 2 Polynomial.X := by
    have h11 : PGL2.U K * PGL2.V K =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : K) := by
      rw [PGL2.U, PGL2.V, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have h0 : (PGL2.U K * PGL2.V K).coeff 0 = 0 := by
      rw [h11, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
    have h1 : (PGL2.U K * PGL2.V K).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
      rw [h11, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    change algebraMap K (Trunc K 2) ((PGL2.U K * PGL2.V K).coeff 0) +
      (PGL2.U K * PGL2.V K).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • cut K 2 Polynomial.X = _
    rw [h0, h1, map_zero, zero_add, one_smul]
  have hy : pgl2EvenToTrunc2 K yE = 0 := by
    have h2 : PGL2.U K ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : K) := by
      rw [pow_two, PGL2.U, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add]
    have h0 : (PGL2.U K ^ 2).coeff 0 = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
    have h1 : (PGL2.U K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
    change algebraMap K (Trunc K 2) ((PGL2.U K ^ 2).coeff 0) +
      (PGL2.U K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • cut K 2 Polynomial.X = 0
    rw [h0, h1, map_zero, zero_smul, add_zero]
  have hz : pgl2EvenToTrunc2 K zE = 0 := by
    have h2 : PGL2.V K ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : K) := by
      rw [pow_two, PGL2.V, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add]
    have h0 : (PGL2.V K ^ 2).coeff 0 = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp at this
    have h1 : (PGL2.V K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp at this
    change algebraMap K (Trunc K 2) ((PGL2.V K ^ 2).coeff 0) +
      (PGL2.V K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • cut K 2 Polynomial.X = 0
    rw [h0, h1, map_zero, zero_smul, add_zero]
  exact quadricCone_not_smooth hrel (pgl2EvenToTrunc2 K) hx hy hz

/-- **Rank-1 smoothness & singularity table (`cor:smooth`, `ex:sl2`)**:
all 8 algebras for `SL₂` and `PGL₂` over any characteristic-two field `K`. -/
theorem sl2_tate_smooth : SmoothAlgebra K (SL2.group K).T :=
  smoothAlgebra_of_equiv (SL2.tate K) (smoothAlgebra_mvPolynomial (Fin 2))

theorem sl2_cup_smooth : SmoothAlgebra K (SL2.group K).H :=
  smoothAlgebra_of_equiv (SL2.cup K) (smoothAlgebra_mvPolynomial (Fin 2))

theorem pgl2_cone_smooth : SmoothAlgebra K (PGL2.group K).Cone :=
  smoothAlgebra_of_equiv (PGL2.plane K).symm (smoothAlgebra_mvPolynomial (Fin 2))

theorem pgl2_involutions_smooth : SmoothAlgebra K (PGL2.group K).Involutions :=
  PGL2.Cotner.involutions_smooth K

theorem pgl2_tate_not_smooth : ¬ SmoothAlgebra K (PGL2.group K).T := fun h =>
  pgl2Even_not_smooth K (smoothAlgebra_of_equiv (PGL2.tate K) h)

theorem pgl2_cup_not_smooth : ¬ SmoothAlgebra K (PGL2.group K).H := fun h =>
  pgl2Even_not_smooth K (smoothAlgebra_of_equiv (PGL2.cup K) h)

theorem sl2_cone_not_smooth : ¬ SmoothAlgebra K (SL2.group K).Cone := by
  let xE : PGL2.E K := ⟨PGL2.U K * PGL2.V K, Algebra.subset_adjoin (by simp)⟩
  let yE : PGL2.E K := ⟨PGL2.U K ^ 2, Algebra.subset_adjoin (by simp)⟩
  let zE : PGL2.E K := ⟨PGL2.V K ^ 2, Algebra.subset_adjoin (by simp)⟩
  have hrelE : ![xE, yE, zE] 0 ^ 2 + ![xE, yE, zE] 1 * ![xE, yE, zE] 2 = 0 := by
    apply Subtype.ext
    change (PGL2.U K * PGL2.V K) ^ 2 + PGL2.U K ^ 2 * PGL2.V K ^ 2 = 0
    rw [mul_pow]; exact CharTwo.add_self_eq_zero _
  let φ_E : (SL2.group K).Cone →ₐ[K] PGL2.E K := SL2.coneAt K ![xE, yE, zE] hrelE
  let φ : (SL2.group K).Cone →ₐ[K] Trunc K 2 := (pgl2EvenToTrunc2 K).comp φ_E
  have hrel : (SL2.group K).polyD.restrict (SL2.h K) ^ 2 +
      (SL2.group K).polyD.restrict (SL2.u K) * (SL2.group K).polyD.restrict (SL2.v K) = 0 := by
    rw [SL2.square_on_cone K]
    let : Nontrivial (SL2.group K).Cone :=
      (SL2.coneAt K ![(0 : K), 0, 0] (by simp)).toRingHom.domain_nontrivial
    have hch : CharP (SL2.group K).Cone 2 :=
      CharP.of_ringHom_of_ne_zero (algebraMap K (SL2.group K).Cone) 2 (by decide)
    exact CharTwo.add_self_eq_zero _
  have hφh : φ ((SL2.group K).polyD.restrict (SL2.h K)) = cut K 2 Polynomial.X := by
    change pgl2EvenToTrunc2 K (φ_E ((SL2.group K).polyD.restrict (SL2.h K))) = _
    dsimp only [φ_E]
    rw [SL2.coneAt_restrict, SL2.atMatrix_h]
    change pgl2EvenToTrunc2 K xE = cut K 2 Polynomial.X
    have h11 : PGL2.U K * PGL2.V K =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : K) := by
      rw [PGL2.U, PGL2.V, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have h0 : (PGL2.U K * PGL2.V K).coeff 0 = 0 := by
      rw [h11, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
    have h1 : (PGL2.U K * PGL2.V K).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
      rw [h11, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    change algebraMap K (Trunc K 2) ((PGL2.U K * PGL2.V K).coeff 0) +
      (PGL2.U K * PGL2.V K).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • cut K 2 Polynomial.X = _
    rw [h0, h1, map_zero, zero_add, one_smul]
  have hφu : φ ((SL2.group K).polyD.restrict (SL2.u K)) = 0 := by
    change pgl2EvenToTrunc2 K (φ_E ((SL2.group K).polyD.restrict (SL2.u K))) = 0
    dsimp only [φ_E]
    rw [SL2.coneAt_restrict, SL2.atMatrix_u]
    have h2 : PGL2.U K ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : K) := by
      rw [pow_two, PGL2.U, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add]
    have h0 : (PGL2.U K ^ 2).coeff 0 = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
    have h1 : (PGL2.U K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
    change algebraMap K (Trunc K 2) ((PGL2.U K ^ 2).coeff 0) +
      (PGL2.U K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • cut K 2 Polynomial.X = 0
    rw [h0, h1, map_zero, zero_smul, add_zero]
  have hφv : φ ((SL2.group K).polyD.restrict (SL2.v K)) = 0 := by
    change pgl2EvenToTrunc2 K (φ_E ((SL2.group K).polyD.restrict (SL2.v K))) = 0
    dsimp only [φ_E]
    rw [SL2.coneAt_restrict, SL2.atMatrix_v]
    have h2 : PGL2.V K ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : K) := by
      rw [pow_two, PGL2.V, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add]
    have h0 : (PGL2.V K ^ 2).coeff 0 = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp at this
    have h1 : (PGL2.V K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp at this
    change algebraMap K (Trunc K 2) ((PGL2.V K ^ 2).coeff 0) +
      (PGL2.V K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • cut K 2 Polynomial.X = 0
    rw [h0, h1, map_zero, zero_smul, add_zero]
  exact quadricCone_not_smooth hrel φ hφh hφu hφv

theorem sl2_involutions_not_smooth : ¬ SmoothAlgebra K (SL2.group K).Involutions := by
  let xE : PGL2.E K := ⟨PGL2.U K * PGL2.V K, Algebra.subset_adjoin (by simp)⟩
  let yE : PGL2.E K := ⟨PGL2.U K ^ 2, Algebra.subset_adjoin (by simp)⟩
  let zE : PGL2.E K := ⟨PGL2.V K ^ 2, Algebra.subset_adjoin (by simp)⟩
  have hcharE : CharP (PGL2.E K) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (PGL2.E K)) 2 (by decide)
  have hdet : (1 + xE) * (1 + xE) - yE * zE = 1 := by
    apply Subtype.ext
    change (1 + PGL2.U K * PGL2.V K) * (1 + PGL2.U K * PGL2.V K) -
      PGL2.U K ^ 2 * PGL2.V K ^ 2 = 1
    rw [← pow_two, add_sq, one_pow, mul_pow, sub_eq_add_neg, CharTwo.neg_eq,
      add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let M : Matrix.SpecialLinearGroup (Fin 2) (PGL2.E K) :=
    ⟨!![1 + xE, yE; zE, 1 + xE], by rw [Matrix.det_fin_two]; exact hdet⟩
  let evM : SL2.Coord K →ₐ[K] PGL2.E K := SL2.evaluate K M
  have hev_σ : evM.comp (SL2.group K).σ = evM := by
    apply SL2.hom_ext K
    intro i j
    fin_cases i <;> fin_cases j
    · change evM ((SL2.group K).σ (SL2.a K)) = evM (SL2.a K)
      rw [SL2.σ_a, SL2.eval_entry, SL2.eval_entry]; rfl
    · change evM ((SL2.group K).σ (SL2.b K)) = evM (SL2.b K)
      rw [SL2.σ_b]
    · change evM ((SL2.group K).σ (SL2.c K)) = evM (SL2.c K)
      rw [SL2.σ_c]
    · change evM ((SL2.group K).σ (SL2.e K)) = evM (SL2.e K)
      rw [SL2.σ_e, SL2.eval_entry, SL2.eval_entry]; rfl
  have hker : (Inversion.equations (SL2.group K).σ).radical ≤ RingHom.ker evM.toRingHom := by
    apply radical_le_ker _ _ inferInstance
    rw [Inversion.equations, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    change evM (a - (SL2.group K).σ a) = 0
    rw [map_sub, ← AlgHom.comp_apply, hev_σ, sub_self]
  let φ_E : (SL2.group K).Involutions →ₐ[K] PGL2.E K :=
    Ideal.Quotient.liftₐ _ evM (fun _ ha => hker ha)
  let φ : (SL2.group K).Involutions →ₐ[K] Trunc K 2 := (pgl2EvenToTrunc2 K).comp φ_E
  let r := Inversion.restrict (SL2.group K).σ
  have hrel : (r (SL2.a K + 1)) ^ 2 + r (SL2.b K) * r (SL2.c K) = 0 := by
    have htr := congrArg r (SL2.trace_relation K)
    rw [map_mul, map_add (f := r) ((SL2.a K + 1) ^ 2), map_pow, map_mul] at htr
    have hta : r (SL2.t K) = 0 := by
      change r (SL2.a K + SL2.e K) = 0
      rw [map_add, ← SL2.σ_a K, Inversion.restrict_apply]
      let : Nontrivial (SL2.group K).Involutions := φ_E.toRingHom.domain_nontrivial
      have hch : CharP (SL2.group K).Involutions 2 :=
        CharP.of_ringHom_of_ne_zero (algebraMap K (SL2.group K).Involutions) 2 (by decide)
      exact CharTwo.add_self_eq_zero _
    rw [hta, mul_zero] at htr
    exact htr.symm
  have hφx : φ (r (SL2.a K + 1)) = cut K 2 Polynomial.X := by
    have h1 : φ_E (r (SL2.a K + 1)) = xE := by
      change evM (SL2.a K + 1) = xE
      rw [map_add, map_one, SL2.eval_entry]
      change (1 + xE) + 1 = xE
      rw [add_comm 1 xE, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    change pgl2EvenToTrunc2 K (φ_E (r (SL2.a K + 1))) = _
    rw [h1]
    have h11 : PGL2.U K * PGL2.V K =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : K) := by
      rw [PGL2.U, PGL2.V, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have h0 : (PGL2.U K * PGL2.V K).coeff 0 = 0 := by
      rw [h11, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
    have h1' : (PGL2.U K * PGL2.V K).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
      rw [h11, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    change algebraMap K (Trunc K 2) ((PGL2.U K * PGL2.V K).coeff 0) +
      (PGL2.U K * PGL2.V K).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • cut K 2 Polynomial.X = _
    rw [h0, h1', map_zero, zero_add, one_smul]
  have hφy : φ (r (SL2.b K)) = 0 := by
    have h1 : φ_E (r (SL2.b K)) = yE := SL2.eval_entry K M 0 1
    change pgl2EvenToTrunc2 K (φ_E (r (SL2.b K))) = 0
    rw [h1]
    have h2 : PGL2.U K ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : K) := by
      rw [pow_two, PGL2.U, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add]
    have h0 : (PGL2.U K ^ 2).coeff 0 = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
    have h1' : (PGL2.U K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
    change algebraMap K (Trunc K 2) ((PGL2.U K ^ 2).coeff 0) +
      (PGL2.U K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • cut K 2 Polynomial.X = 0
    rw [h0, h1', map_zero, zero_smul, add_zero]
  have hφz : φ (r (SL2.c K)) = 0 := by
    have h1 : φ_E (r (SL2.c K)) = zE := SL2.eval_entry K M 1 0
    change pgl2EvenToTrunc2 K (φ_E (r (SL2.c K))) = 0
    rw [h1]
    have h2 : PGL2.V K ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : K) := by
      rw [pow_two, PGL2.V, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add]
    have h0 : (PGL2.V K ^ 2).coeff 0 = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp at this
    have h1' : (PGL2.V K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      rw [h2, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp at this
    change algebraMap K (Trunc K 2) ((PGL2.V K ^ 2).coeff 0) +
      (PGL2.V K ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • cut K 2 Polynomial.X = 0
    rw [h0, h1', map_zero, zero_smul, add_zero]
  exact quadricCone_not_smooth hrel φ hφx hφy hφz

/-- Split tori have smooth coordinate rings and smooth invariant spectra (`≃ₐ[K] K`). -/
theorem splitTorus_all_smooth [IsAlgClosed K] (n : ℕ) :
    SmoothAlgebra K (SplitMap.Laurent K n) ∧
    SmoothAlgebra K (splitTorus K n).T ∧
    SmoothAlgebra K (splitTorus K n).H := by
  let := splitTorus_finiteType K n
  exact ⟨splitTorus_smooth K n,
    smoothAlgebra_of_equiv (splitTorus_T_equiv (K := K) n).symm smoothAlgebra_k,
    smoothAlgebra_of_equiv (splitTorus_H_equiv (K := K) n).symm smoothAlgebra_k⟩

end RankOneSmoothness

section SmoothLatticeCriteria

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}
attribute [local instance] PGL2.finite_type

/-- Transpose (dual) endomorphism `wᵀ : F.Y →ₗ[ℤ] F.Y` satisfying `⟨w x, y⟩ = ⟨x, wᵀ y⟩`. -/
def dualEnd (w : Module.End ℤ F.P) : Module.End ℤ F.Y where
  toFun y i := Lattice.pair (w (unitVector i)) y
  map_add' y₁ y₂ := funext fun _ => pair_add _ y₁ y₂
  map_smul' c y := funext fun _ => pair_smul _ c y

theorem pair_dualEnd (w : Module.End ℤ F.P) (x : F.P) (y : F.Y) :
    Lattice.pair x (dualEnd w y) = Lattice.pair (w x) y := by
  have hx : x = ∑ i : Fin F.rank, x i • unitVector i := by
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [unitVector]
    · intro i _ hij; simp [unitVector, Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact (h (Finset.mem_univ j)).elim
  conv_rhs => rw [hx, map_sum, sum_pair]
  unfold Lattice.pair dualEnd
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i * Lattice.pair (w (unitVector i)) y = Lattice.pair (w (x i • unitVector i)) y
  rw [map_zsmul, smul_pair]

/-- Anti-invariant cocharacter sublattice `Y⁻ = ker(1 + wᵀ) ≤ F.Y` (`cor:smooth`, L2402–2409). -/
def antiFixedCochar (w : F.P ≃ₗ[ℤ] F.P) : Submodule ℤ F.Y :=
  LinearMap.ker (LinearMap.id + dualEnd w.toLinearMap)

theorem mem_antiFixedCochar (w : F.P ≃ₗ[ℤ] F.P) (y : F.Y) :
    y ∈ antiFixedCochar w ↔ dualEnd w.toLinearMap y = -y := by
  change y + dualEnd w.toLinearMap y = 0 ↔ _
  exact ⟨fun h => eq_neg_of_add_eq_zero_right h, fun h => by rw [h, add_neg_cancel]⟩

/-- The variety smoothness lattice criterion `α^∨ ∈ 2Y + Y⁻` for all `α ∈ Ψ = fixedRoots d w`
(`eq:smooth`, L2409). -/
def VarietySmoothCriterion (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  ∀ α ∈ fixedRoots d w, ∃ y : F.Y, ∃ ym ∈ antiFixedCochar w,
    WeylInvolutions.signedCoroot d α = (2 : ℤ) • y + ym

/-- The invariant-spectrum smoothness lattice criterion `α ∈ 2P + P_w` for all `α ∈ Ψ = fixedRoots d w`
(`eq:smooth`, L2410). -/
def SpectrumSmoothCriterion (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  ∀ α ∈ fixedRoots d w, ∃ μ : F.P, ∃ pm ∈ antiFixed w,
    α = (2 : ℤ) • μ + pm

/-- Under `VarietySmoothCriterion d w`, distinct non-opposite fixed roots are mutually orthogonal
(`cor:smooth`, L2434–2438). -/
theorem varietySmoothCriterion_orth [Infinite K] {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hcrit : VarietySmoothCriterion d w)
    {α β : F.P} (hα : α ∈ fixedRoots d w) (hβ : β ∈ fixedRoots d w)
    (hne : α ≠ β) (hneg : α ≠ -β) :
    Lattice.pair α (WeylInvolutions.signedCoroot d β) = 0 ∧
    Lattice.pair β (WeylInvolutions.signedCoroot d α) = 0 := by
  have heven : ∀ u ∈ fixedRoots d w, ∀ v ∈ fixedRoots d w,
      Even (Lattice.pair u (WeylInvolutions.signedCoroot d v)) := by
    intro u hu v hv
    obtain ⟨y, ym, hym, hv_eq⟩ := hcrit v hv
    have hu_fix : w u = u := (Finset.mem_filter.mp hu).2
    have h0 : Lattice.pair u ym = 0 := by
      have h1 : Lattice.pair u (dualEnd w.toLinearMap ym) = Lattice.pair u ym := by
        rw [pair_dualEnd]; exact congrArg (fun z => Lattice.pair z ym) hu_fix
      rw [(mem_antiFixedCochar w ym).mp hym, pair_neg] at h1
      omega
    rw [hv_eq, pair_add, pair_smul, h0, add_zero]
    exact ⟨Lattice.pair u y, by omega⟩
  exact pair_eq_zero_of_even_pairings hs hd (Finset.mem_filter.mp hα).1
    (Finset.mem_filter.mp hβ).1 hne hneg (heven α hα β hβ) (heven β hβ α hα)

/-- Under `SpectrumSmoothCriterion d w`, distinct non-opposite fixed roots are mutually orthogonal
(`cor:smooth`, L2434–2438). -/
theorem spectrumSmoothCriterion_orth [Infinite K] {d : F.Data} (hs : d.Signed) (hd : d.NoDouble)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : WeylInvolution d w) (hcrit : SpectrumSmoothCriterion d w)
    {α β : F.P} (hα : α ∈ fixedRoots d w) (hβ : β ∈ fixedRoots d w)
    (hne : α ≠ β) (hneg : α ≠ -β) :
    Lattice.pair α (WeylInvolutions.signedCoroot d β) = 0 ∧
    Lattice.pair β (WeylInvolutions.signedCoroot d α) = 0 := by
  have heven : ∀ u ∈ fixedRoots d w, ∀ v ∈ fixedRoots d w,
      Even (Lattice.pair u (WeylInvolutions.signedCoroot d v)) := by
    intro u hu v hv
    obtain ⟨μ, pm, hpm, hu_eq⟩ := hcrit u hu
    have h0 : Lattice.pair pm (WeylInvolutions.signedCoroot d v) = 0 := by
      have h1 := hw.pair_coroot_fixed hs hv pm
      rw [(mem_antiFixed w pm).mp hpm, neg_pair] at h1
      omega
    rw [hu_eq, add_pair, smul_pair, h0, add_zero]
    exact ⟨Lattice.pair μ (WeylInvolutions.signedCoroot d v), by omega⟩
  exact pair_eq_zero_of_even_pairings hs hd (Finset.mem_filter.mp hα).1
    (Finset.mem_filter.mp hβ).1 hne hneg (heven α hα β hβ) (heven β hβ α hα)

/-- At `w = 1`, no root `α` can satisfy both `α ∈ 2P` and `α^∨ ∈ 2Y` (since `⟨α, α^∨⟩ = 2`). -/
theorem not_both_root_and_coroot_even {d : F.Data} {α : F.P} (hα : α ∈ d.roots) :
    ¬((∃ μ : F.P, α = (2 : ℤ) • μ) ∧ (∃ y : F.Y, d.coroot α = (2 : ℤ) • y)) := by
  rintro ⟨⟨μ, hμ⟩, ⟨y, hy⟩⟩
  have h2 := (d.reflection α hα).1
  rw [hy, hμ, smul_pair, pair_smul] at h2
  omega

/-- **Identity-point lattice dichotomy (`cor:smooth`, L2419–2440)**:
At `w = 1`, if no positive root `α ∈ d.roots` has both `α ∉ 2P` and `α^∨ ∉ 2Y`, then all simple
roots are pairwise orthogonal and each simple root splits cleanly into either `SL₂`-type
(`α ∈ 2P`, `α^∨ ∉ 2Y`) or `PGL₂`-type (`α^∨ ∈ 2Y`, `α ∉ 2P`). -/
theorem smooth_at_identity_dichotomy [Infinite K] {d : F.Data} (hs : d.Signed)
    (h : ∀ α ∈ d.roots, ¬((¬ ∃ μ : F.P, α = (2 : ℤ) • μ) ∧ (¬ ∃ y : F.Y, d.coroot α = (2 : ℤ) • y))) :
    (∀ α ∈ simpleRoots d.roots, ∀ β ∈ simpleRoots d.roots, α ≠ β →
      Lattice.pair α (d.coroot β) = 0) ∧
    (∀ α ∈ simpleRoots d.roots,
      ((∃ μ : F.P, α = (2 : ℤ) • μ) ∧ ¬ ∃ y : F.Y, d.coroot α = (2 : ℤ) • y) ∨
      ((∃ y : F.Y, d.coroot α = (2 : ℤ) • y) ∧ ¬ ∃ μ : F.P, α = (2 : ℤ) • μ)) := by
  obtain ⟨horth, hdich⟩ := smooth_lattice_dichotomy hs h
  refine ⟨horth, fun α hα => ?_⟩
  have hαr := (mem_simpleRoots.mp hα).1
  have hexcl := not_both_root_and_coroot_even hαr
  rcases hdich α hα with hP | hY
  · exact Or.inl ⟨hP, fun hY => hexcl ⟨hP, hY⟩⟩
  · exact Or.inr ⟨hY, fun hP => hexcl ⟨hP, hY⟩⟩

/-- Explicit local-product étale model hypothesis (`cor:models` + `cor:smooth`, L2183–2250, 2415–2440):
captures the geometric reduction of smoothness at `n_w` and `X_w` (and their images in `Spec T_G, Spec H_G`)
to the rank-1 `SL₂`/`PGL₂` local product models governed by `VarietySmoothCriterion` and
`SpectrumSmoothCriterion`. -/
structure LocalProductSmoothModel [CharP K 2] (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P)
    (SmoothI SmoothN SmoothT SmoothH : Prop) : Prop where
  variety_of_criterion : VarietySmoothCriterion d w →
    SmoothAlgebra K (PGL2.group K).Involutions →
    SmoothAlgebra K (PGL2.group K).Cone →
    SmoothI ∧ SmoothN
  variety_not_of_neg : ¬ VarietySmoothCriterion d w →
    ¬ SmoothAlgebra K (SL2.group K).Involutions →
    ¬ SmoothAlgebra K (SL2.group K).Cone →
    ¬ SmoothI ∧ ¬ SmoothN
  spectrum_of_criterion : SpectrumSmoothCriterion d w →
    SmoothAlgebra K (SL2.group K).T →
    SmoothAlgebra K (SL2.group K).H →
    SmoothT ∧ SmoothH
  spectrum_not_of_neg : ¬ SpectrumSmoothCriterion d w →
    ¬ SmoothAlgebra K (PGL2.group K).T →
    ¬ SmoothAlgebra K (PGL2.group K).H →
    ¬ SmoothT ∧ ¬ SmoothH

/-- **Corollary `cor:smooth`**:
Combining the verified rank-1 smoothness/singularity criteria (`sl2_*`, `pgl2_*`), the
orthogonality theorems (`varietySmoothCriterion_orth`, `spectrumSmoothCriterion_orth`), and the
local-product reduction (`LocalProductSmoothModel`), smoothness at `n_w, X_w` and their invariant
images is equivalent to the exact lattice criteria `eq:smooth`:
- `𝕀, ℕ` smooth at `n_w, X_w` ↔ `∀ α ∈ Ψ, α^∨ ∈ 2Y + Y⁻` (`VarietySmoothCriterion d w`),
- `Spec T_G, Spec H_G` smooth at images of `n_w, X_w` ↔ `∀ α ∈ Ψ, α ∈ 2P + P_w`
  (`SpectrumSmoothCriterion d w`). -/
theorem cor_smooth [CharP K 2] {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {SmoothI SmoothN SmoothT SmoothH : Prop}
    (hmodel : LocalProductSmoothModel d w SmoothI SmoothN SmoothT SmoothH) :
    (SmoothI ↔ VarietySmoothCriterion d w) ∧
    (SmoothN ↔ VarietySmoothCriterion d w) ∧
    (SmoothT ↔ SpectrumSmoothCriterion d w) ∧
    (SmoothH ↔ SpectrumSmoothCriterion d w) := by
  have hvar : ∀ h : VarietySmoothCriterion d w, SmoothI ∧ SmoothN := fun h =>
    hmodel.variety_of_criterion h (pgl2_involutions_smooth K) (pgl2_cone_smooth K)
  have hvar_neg : ∀ h : ¬ VarietySmoothCriterion d w, ¬ SmoothI ∧ ¬ SmoothN := fun h =>
    hmodel.variety_not_of_neg h (sl2_involutions_not_smooth K) (sl2_cone_not_smooth K)
  have hspec : ∀ h : SpectrumSmoothCriterion d w, SmoothT ∧ SmoothH := fun h =>
    hmodel.spectrum_of_criterion h (sl2_tate_smooth K) (sl2_cup_smooth K)
  have hspec_neg : ∀ h : ¬ SpectrumSmoothCriterion d w, ¬ SmoothT ∧ ¬ SmoothH := fun h =>
    hmodel.spectrum_not_of_neg h (pgl2_tate_not_smooth K) (pgl2_cup_not_smooth K)
  refine ⟨⟨fun hi => by_contra fun hn => (hvar_neg hn).1 hi, fun h => (hvar h).1⟩,
    ⟨fun hn' => by_contra fun hn => (hvar_neg hn).2 hn', fun h => (hvar h).2⟩,
    ⟨fun ht => by_contra fun hn => (hspec_neg hn).1 ht, fun h => (hspec h).1⟩,
    ⟨fun hh => by_contra fun hn => (hspec_neg hn).2 hh, fun h => (hspec h).2⟩⟩

end SmoothLatticeCriteria

end SmoothLoci

end
end CharTwo.Extension.OrbitGeometry

/-! ## Section 10: Axiom Audit (`#print axioms`) -/

#print axioms CharTwo.Extension.OrbitGeometry.prime_subset_eq_face
#print axioms CharTwo.Extension.OrbitGeometry.prop_restriction_general
#print axioms CharTwo.Extension.OrbitGeometry.prop_restriction
#print axioms CharTwo.Extension.OrbitGeometry.cor_faces_inclusion_and_inter
#print axioms CharTwo.Extension.OrbitGeometry.cor_faces_sup_prime
#print axioms CharTwo.Extension.OrbitGeometry.boundary_codim_ge_two
#print axioms CharTwo.Extension.OrbitGeometry.p_w_wOppFace
#print axioms CharTwo.Extension.OrbitGeometry.antiFixed_wOppFace
#print axioms CharTwo.Extension.OrbitGeometry.r_w_wOppFace
#print axioms CharTwo.Extension.OrbitGeometry.maximal_cell_face_of_involution
#print axioms CharTwo.Extension.OrbitGeometry.character_eq_one_on_torusFaceKernel_iff
#print axioms CharTwo.Extension.OrbitGeometry.torusFaceKernel_centralizes_n
#print axioms CharTwo.Extension.OrbitGeometry.face_orbit_saturation
#print axioms CharTwo.Extension.OrbitGeometry.involution_orbitDifferential_rank
#print axioms CharTwo.Extension.OrbitGeometry.cone_orbitDifferential_rank
#print axioms CharTwo.Extension.OrbitGeometry.prop_degrees
#print axioms CharTwo.Extension.OrbitGeometry.prop_degrees_face
#print axioms CharTwo.Extension.OrbitGeometry.cor_squares
#print axioms CharTwo.Extension.OrbitGeometry.oneSubWTorus_points_iff
#print axioms CharTwo.Extension.OrbitGeometry.oneSubWTorus_fppf_lift
#print axioms CharTwo.Extension.OrbitGeometry.bruhat_torus_coord_unique
#print axioms CharTwo.Extension.OrbitGeometry.cor_translations_points
#print axioms CharTwo.Extension.OrbitGeometry.cor_translations_scheme
#print axioms CharTwo.Extension.OrbitGeometry.obsMap_add
#print axioms CharTwo.Extension.OrbitGeometry.obsMap_smul
#print axioms CharTwo.Extension.OrbitGeometry.obsMap_on_range
#print axioms CharTwo.Extension.OrbitGeometry.obsMap_Omega_linearIndependent
#print axioms CharTwo.Extension.OrbitGeometry.prop_pairs
#print axioms CharTwo.Extension.OrbitGeometry.OmegaPos_subset_J
#print axioms CharTwo.Extension.OrbitGeometry.OmegaPos_isolated_opp_fixed
#print axioms CharTwo.Extension.OrbitGeometry.D_J_sdiff_OmegaPos
#print axioms CharTwo.Extension.OrbitGeometry.conj_by_exchanged_A2_pair
#print axioms CharTwo.Extension.OrbitGeometry.cor_pairs_face_criterion
#print axioms CharTwo.Extension.OrbitGeometry.defect_zero_rootType
#print axioms CharTwo.Extension.OrbitGeometry.cor_square_index
#print axioms CharTwo.Extension.OrbitGeometry.cor_square_index_orbit_closures
#print axioms CharTwo.Extension.OrbitGeometry.quadricCone_not_smooth
#print axioms CharTwo.Extension.OrbitGeometry.sl2_tate_smooth
#print axioms CharTwo.Extension.OrbitGeometry.sl2_cup_smooth
#print axioms CharTwo.Extension.OrbitGeometry.sl2_cone_not_smooth
#print axioms CharTwo.Extension.OrbitGeometry.sl2_involutions_not_smooth
#print axioms CharTwo.Extension.OrbitGeometry.pgl2_cone_smooth
#print axioms CharTwo.Extension.OrbitGeometry.pgl2_involutions_smooth
#print axioms CharTwo.Extension.OrbitGeometry.pgl2_tate_not_smooth
#print axioms CharTwo.Extension.OrbitGeometry.pgl2_cup_not_smooth
#print axioms CharTwo.Extension.OrbitGeometry.splitTorus_all_smooth
#print axioms CharTwo.Extension.OrbitGeometry.varietySmoothCriterion_orth
#print axioms CharTwo.Extension.OrbitGeometry.spectrumSmoothCriterion_orth
#print axioms CharTwo.Extension.OrbitGeometry.smooth_at_identity_dichotomy
#print axioms CharTwo.Extension.OrbitGeometry.cor_smooth
