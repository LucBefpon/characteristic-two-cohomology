import CharTwo.CentralTorus
import CharTwo.BarGradedPull
import CharTwo.DirectA

/-!
# Product reduction `G × Z → G` for a split torus factor `Z`

Formalizes the product reduction of `central.tex` (lines 13–21):
1. Constructs the direct product `prodGroup G₁ G₂` on `A₁ ⊗[K] A₂` via
   `GroupFunctor.Coordinates`, with projection `fstHom` and unit-section `inclLeft`.
2. Proves that if `G` is connected reductive and `Z` is a connected reductive split
   torus over an algebraically closed field `K` of characteristic two, then
   `prodGroup G Z` is connected reductive.
3. Proves that projection `fstHom G Z : G × Z → G` and inclusion `inclLeft G Z : G → G × Z`
   at `1 ∈ Z` induce mutually inverse `K`-algebra isomorphisms on `T`, `OrderSum`, `GrT`,
   `FirstExt`, and `H`, preserving the order filtrations `orderAt q` (`F^q`) strictly.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice CharTwo.Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A₁ A₂ : Type} [Field K]
  [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂]

/-- Finite type of the tensor product of two finite-type `K`-algebras. -/
theorem tensor_finiteType [Algebra.FiniteType K A₁] [Algebra.FiniteType K A₂] :
    Algebra.FiniteType K (A₁ ⊗[K] A₂) := by
  classical
  obtain ⟨s₁, hs₁⟩ := (‹Algebra.FiniteType K A₁›).out
  obtain ⟨s₂, hs₂⟩ := (‹Algebra.FiniteType K A₂›).out
  refine ⟨⟨s₁.image (fun a => a ⊗ₜ[K] (1 : A₂)) ∪ s₂.image (fun b => (1 : A₁) ⊗ₜ[K] b), ?_⟩⟩
  rw [eq_top_iff]
  intro u _
  let incL : A₁ →ₐ[K] A₁ ⊗[K] A₂ := Algebra.TensorProduct.includeLeft
  let incR : A₂ →ₐ[K] A₁ ⊗[K] A₂ := Algebra.TensorProduct.includeRight
  have h1 (a : A₁) : a ⊗ₜ[K] (1 : A₂) ∈ Algebra.adjoin K
      ((s₁.image (fun a => a ⊗ₜ[K] (1 : A₂)) ∪ s₂.image (fun b => (1 : A₁) ⊗ₜ[K] b) :
        Finset (A₁ ⊗[K] A₂)) : Set (A₁ ⊗[K] A₂)) := by
    have ha : a ∈ Algebra.adjoin K (s₁ : Set A₁) := by rw [hs₁]; trivial
    have hmap : incL a ∈ (Algebra.adjoin K (s₁ : Set A₁)).map incL := ⟨a, ha, rfl⟩
    rw [AlgHom.map_adjoin] at hmap
    refine Algebra.adjoin_mono ?_ hmap
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have h2 (b : A₂) : (1 : A₁) ⊗ₜ[K] b ∈ Algebra.adjoin K
      ((s₁.image (fun a => a ⊗ₜ[K] (1 : A₂)) ∪ s₂.image (fun b => (1 : A₁) ⊗ₜ[K] b) :
        Finset (A₁ ⊗[K] A₂)) : Set (A₁ ⊗[K] A₂)) := by
    have hb : b ∈ Algebra.adjoin K (s₂ : Set A₂) := by rw [hs₂]; trivial
    have hmap : incR b ∈ (Algebra.adjoin K (s₂ : Set A₂)).map incR := ⟨b, hb, rfl⟩
    rw [AlgHom.map_adjoin] at hmap
    refine Algebra.adjoin_mono ?_ hmap
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  have hmem (v : A₁ ⊗[K] A₂) : v ∈ Algebra.adjoin K
      ((s₁.image (fun a => a ⊗ₜ[K] (1 : A₂)) ∪ s₂.image (fun b => (1 : A₁) ⊗ₜ[K] b) :
        Finset (A₁ ⊗[K] A₂)) : Set (A₁ ⊗[K] A₂)) := by
    induction v using TensorProduct.inductionOn with
    | tmul a b =>
      have hm : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : A₂)) * ((1 : A₁) ⊗ₜ[K] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hm]
      exact Subalgebra.mul_mem _ (h1 a) (h2 b)
    | add x y hx hy => exact Subalgebra.add_mem _ hx hy
  exact hmem u

section ProductGroup

/-- The product group functor `R ↦ G₁(R) × G₂(R)`. -/
def prodFunctor (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) : GroupFunctor K where
  obj R _ _ := G₁.Point R × G₂.Point R
  group _ _ _ := inferInstance
  map {_ _ _ _ _ _} u :=
    { toFun := fun xy => (Point.extend u xy.1, Point.extend u xy.2)
      map_one' := Prod.ext (map_one _) (map_one _)
      map_mul' := fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _) }
  id _ _ _ _ := Prod.ext (Point.ext (AlgHom.ext fun _ => rfl))
    (Point.ext (AlgHom.ext fun _ => rfl))
  comp _ _ _ := Prod.ext (Point.ext (AlgHom.ext fun _ => rfl))
    (Point.ext (AlgHom.ext fun _ => rfl))

/-- Coordinate representation of `G₁ × G₂` by `A₁ ⊗[K] A₂`. -/
def prodCoordinates (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) :
    (prodFunctor G₁ G₂).Coordinates (A₁ ⊗[K] A₂) where
  chart S _ _ :=
    { toFun := fun (p : A₁ ⊗[K] A₂ →ₐ[K] S) =>
        ((⟨p.comp Algebra.TensorProduct.includeLeft⟩ : G₁.Point S),
         (⟨p.comp Algebra.TensorProduct.includeRight⟩ : G₂.Point S))
      invFun := fun (xy : G₁.Point S × G₂.Point S) =>
        Algebra.TensorProduct.productMap xy.1.eval xy.2.eval
      left_inv := fun p => Algebra.TensorProduct.ext' fun a b => by
        rw [Algebra.TensorProduct.productMap_apply_tmul]
        change p (a ⊗ₜ[K] (1 : A₂)) * p ((1 : A₁) ⊗ₜ[K] b) = p (a ⊗ₜ[K] b)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      right_inv := fun (xy : G₁.Point S × G₂.Point S) => Prod.ext
        (Point.ext (AlgHom.ext fun a => by
          change Algebra.TensorProduct.productMap xy.1.eval xy.2.eval (a ⊗ₜ[K] (1 : A₂)) = xy.1.eval a
          rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]))
        (Point.ext (AlgHom.ext fun b => by
          change Algebra.TensorProduct.productMap xy.1.eval xy.2.eval ((1 : A₁) ⊗ₜ[K] b) = xy.2.eval b
          rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul])) }
  natural _ _ := Prod.ext (Point.ext (AlgHom.ext fun _ => rfl))
    (Point.ext (AlgHom.ext fun _ => rfl))

/-- Direct product of two affine group schemes over `K`. -/
def prodGroup (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) : AffineGroup K (A₁ ⊗[K] A₂) :=
  (prodCoordinates G₁ G₂).groupScheme

/-- First projection `G₁ × G₂ → G₁`. -/
def fstHom (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) : (prodGroup G₁ G₂).Hom G₁ where
  pull := Algebra.TensorProduct.includeLeft
  product {R} _ _ x y := by
    have hmul : ((prodCoordinates G₁ G₂).points R (x * y) : G₁.Point R × G₂.Point R) =
        ((prodCoordinates G₁ G₂).points R x : G₁.Point R × G₂.Point R) *
        ((prodCoordinates G₁ G₂).points R y : G₁.Point R × G₂.Point R) :=
      map_mul ((prodCoordinates G₁ G₂).points R) x y
    exact congrArg Prod.fst hmul

/-- Second projection `G₁ × G₂ → G₂`. -/
def sndHom (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) : (prodGroup G₁ G₂).Hom G₂ where
  pull := Algebra.TensorProduct.includeRight
  product {R} _ _ x y := by
    have hmul : ((prodCoordinates G₁ G₂).points R (x * y) : G₁.Point R × G₂.Point R) =
        ((prodCoordinates G₁ G₂).points R x : G₁.Point R × G₂.Point R) *
        ((prodCoordinates G₁ G₂).points R y : G₁.Point R × G₂.Point R) :=
      map_mul ((prodCoordinates G₁ G₂).points R) x y
    exact congrArg Prod.snd hmul

/-- Inclusion `G₁ → G₁ × G₂`, `g ↦ (g, 1)`. -/
def inclLeft (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) : G₁.Hom (prodGroup G₁ G₂) where
  pull := Algebra.TensorProduct.productMap (AlgHom.id K A₁) ((Algebra.ofId K A₁).comp G₂.ε)
  product {R} _ _ x y := by
    let e : (prodGroup G₁ G₂).Point R ≃* G₁.Point R × G₂.Point R :=
      (prodCoordinates G₁ G₂).points R
    apply e.injective
    have hpt (g : G₁.Point R) :
        e ⟨g.eval.comp (Algebra.TensorProduct.productMap (AlgHom.id K A₁)
          ((Algebra.ofId K A₁).comp G₂.ε))⟩ = (g, 1) := by
      refine Prod.ext (Point.ext (AlgHom.ext fun a => ?_)) (Point.ext (AlgHom.ext fun b => ?_))
      · change g.eval (Algebra.TensorProduct.productMap (AlgHom.id K A₁)
          ((Algebra.ofId K A₁).comp G₂.ε) (a ⊗ₜ[K] (1 : A₂))) = g.eval a
        rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          map_one, map_one, mul_one]
      · change g.eval (Algebra.TensorProduct.productMap (AlgHom.id K A₁)
          ((Algebra.ofId K A₁).comp G₂.ε) ((1 : A₁) ⊗ₜ[K] b)) = algebraMap K R (G₂.ε b)
        rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          one_mul, Algebra.ofId_apply, AlgHom.commutes]
    rw [map_mul e, hpt (x * y), hpt x, hpt y]
    exact Prod.ext rfl (mul_one (1 : G₂.Point R)).symm

theorem fstHom_comp_inclLeft (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) :
    (fstHom G₁ G₂).comp (inclLeft G₁ G₂) = Hom.id G₁ := by
  apply Hom.ext
  apply AlgHom.ext
  intro a
  change (Algebra.TensorProduct.productMap (AlgHom.id K A₁)
      ((Algebra.ofId K A₁).comp G₂.ε)) (a ⊗ₜ[K] (1 : A₂)) = a
  rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    map_one, map_one, mul_one]

theorem prodGroup_sigma (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) :
    (prodGroup G₁ G₂).σ = Algebra.TensorProduct.map G₁.σ G₂.σ := by
  apply ((prodCoordinates G₁ G₂).chart (A₁ ⊗[K] A₂)).injective
  have hL : ((prodCoordinates G₁ G₂).chart (A₁ ⊗[K] A₂) (prodGroup G₁ G₂).σ :
        G₁.Point (A₁ ⊗[K] A₂) × G₂.Point (A₁ ⊗[K] A₂)) =
      ((prodCoordinates G₁ G₂).chart (A₁ ⊗[K] A₂) (AlgHom.id K (A₁ ⊗[K] A₂)) :
        G₁.Point (A₁ ⊗[K] A₂) × G₂.Point (A₁ ⊗[K] A₂))⁻¹ :=
    Equiv.apply_symm_apply _ _
  change ((prodCoordinates G₁ G₂).chart (A₁ ⊗[K] A₂) (prodGroup G₁ G₂).σ :
        G₁.Point (A₁ ⊗[K] A₂) × G₂.Point (A₁ ⊗[K] A₂)) = _
  rw [hL]
  refine Prod.ext (Point.ext (AlgHom.ext fun a => ?_)) (Point.ext (AlgHom.ext fun b => ?_))
  · have h1 : (((prodCoordinates G₁ G₂).chart (A₁ ⊗[K] A₂) (AlgHom.id K (A₁ ⊗[K] A₂)))⁻¹.1 :
        G₁.Point (A₁ ⊗[K] A₂)).eval a = G₁.σ a ⊗ₜ[K] (1 : A₂) := by
      change (((⟨(AlgHom.id K (A₁ ⊗[K] A₂)).comp Algebra.TensorProduct.includeLeft⟩ :
        G₁.Point (A₁ ⊗[K] A₂))⁻¹).eval a) = G₁.σ a ⊗ₜ[K] (1 : A₂)
      rw [Point.inv_eval]
      rfl
    have h2 : (((prodCoordinates G₁ G₂).chart (A₁ ⊗[K] A₂)
        (Algebra.TensorProduct.map G₁.σ G₂.σ)).1 : G₁.Point (A₁ ⊗[K] A₂)).eval a =
        G₁.σ a ⊗ₜ[K] (1 : A₂) := by
      change Algebra.TensorProduct.map G₁.σ G₂.σ (a ⊗ₜ[K] (1 : A₂)) = G₁.σ a ⊗ₜ[K] (1 : A₂)
      rw [Algebra.TensorProduct.map_tmul, map_one]
    exact h1.trans h2.symm
  · have h1 : (((prodCoordinates G₁ G₂).chart (A₁ ⊗[K] A₂) (AlgHom.id K (A₁ ⊗[K] A₂)))⁻¹.2 :
        G₂.Point (A₁ ⊗[K] A₂)).eval b = (1 : A₁) ⊗ₜ[K] G₂.σ b := by
      change (((⟨(AlgHom.id K (A₁ ⊗[K] A₂)).comp Algebra.TensorProduct.includeRight⟩ :
        G₂.Point (A₁ ⊗[K] A₂))⁻¹).eval b) = (1 : A₁) ⊗ₜ[K] G₂.σ b
      rw [Point.inv_eval]
      rfl
    have h2 : (((prodCoordinates G₁ G₂).chart (A₁ ⊗[K] A₂)
        (Algebra.TensorProduct.map G₁.σ G₂.σ)).2 : G₂.Point (A₁ ⊗[K] A₂)).eval b =
        (1 : A₁) ⊗ₜ[K] G₂.σ b := by
      change Algebra.TensorProduct.map G₁.σ G₂.σ ((1 : A₁) ⊗ₜ[K] b) = (1 : A₁) ⊗ₜ[K] G₂.σ b
      rw [Algebra.TensorProduct.map_tmul, map_one]
    exact h1.trans h2.symm

theorem prodGroup_sigma_tmul (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) (a : A₁) (b : A₂) :
    (prodGroup G₁ G₂).σ (a ⊗ₜ[K] b) = G₁.σ a ⊗ₜ[K] G₂.σ b := by
  rw [prodGroup_sigma, Algebra.TensorProduct.map_tmul]

theorem prodGroup_smooth {G₁ : AffineGroup K A₁} {G₂ : AffineGroup K A₂}
    (s₁ : G₁.Smooth) (s₂ : G₂.Smooth) : (prodGroup G₁ G₂).Smooth := by
  apply (prodCoordinates G₁ G₂).smooth_iff.mp
  intro R S _ _ _ _ p hp hsq xy
  obtain ⟨f₁, hf₁⟩ := s₁ p hp hsq xy.1.eval
  obtain ⟨f₂, hf₂⟩ := s₂ p hp hsq xy.2.eval
  refine ⟨((⟨f₁⟩ : G₁.Point R), (⟨f₂⟩ : G₂.Point R)), ?_⟩
  exact Prod.ext (Point.ext hf₁) (Point.ext hf₂)

theorem prodGroup_connected {G₁ : AffineGroup K A₁} {G₂ : AffineGroup K A₂}
    {L : Type} [Field L] [Algebra K L]
    (c₁ : G₁.Connected (Set.univ : Set (G₁.Point L)))
    (c₂ : G₂.Connected (Set.univ : Set (G₂.Point L))) :
    (prodGroup G₁ G₂).Connected (Set.univ : Set ((prodGroup G₁ G₂).Point L)) := by
  change (prodCoordinates G₁ G₂).groupScheme.Connected
    (Set.univ : Set ((prodCoordinates G₁ G₂).groupScheme.Point L))
  have huniv : ((prodCoordinates G₁ G₂).points L) ⁻¹'
      (Set.univ : Set ((prodFunctor G₁ G₂).obj L)) = Set.univ := rfl
  rw [← huniv, ← (prodCoordinates G₁ G₂).connected_iff]
  have hclosed_slice₂ (x : G₁.Point L) {W : Set ((prodFunctor G₁ G₂).obj L)}
      (hW : (prodFunctor G₁ G₂).Closed W) :
      G₂.Closed ((fun y : G₂.Point L => ((x, y) : (prodFunctor G₁ G₂).obj L)) ⁻¹' W) := by
    intro y hy
    obtain ⟨f, ⟨m, a, c, hf⟩, hfx, hfW⟩ := hW (x, y) hy
    have hreg_item (i : Fin m) :
        G₂.Regular (fun z : G₂.Point L => (a i).app L ((x, z) : (prodFunctor G₁ G₂).obj L)) := by
      let t : A₁ ⊗[K] A₂ := (prodCoordinates G₁ G₂).value (a i)
      have heq (z : G₂.Point L) :
          (a i).app L ((x, z) : (prodFunctor G₁ G₂).obj L) =
            Algebra.TensorProduct.productMap x.eval z.eval t := by
        have hv := (prodCoordinates G₁ G₂).value_apply (a i)
          (((prodCoordinates G₁ G₂).points L).symm (x, z))
        rw [MulEquiv.apply_symm_apply ((prodCoordinates G₁ G₂).points L) (x, z)] at hv
        exact hv
      have hreg_t (u : A₁ ⊗[K] A₂) :
          G₂.Regular (fun z : G₂.Point L => Algebra.TensorProduct.productMap x.eval z.eval u) := by
        induction u using TensorProduct.inductionOn with
        | tmul a₁ a₂ =>
          refine ⟨1, fun _ => a₂, fun _ => x.eval a₁, fun z => ?_⟩
          simp [Algebra.TensorProduct.productMap_apply_tmul]
        | add u₁ u₂ hu₁ hu₂ =>
          obtain ⟨n₁, b₁, d₁, h₁⟩ := hu₁
          obtain ⟨n₂, b₂, d₂, h₂⟩ := hu₂
          refine ⟨n₁ + n₂, Fin.append b₁ b₂, Fin.append d₁ d₂, fun z => ?_⟩
          dsimp only at h₁ h₂ ⊢
          rw [map_add, h₁ z, h₂ z, Fin.sum_univ_add]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ => by simp
      simpa only [heq] using hreg_t t
    have hreg_sum : ∀ (s : Finset (Fin m)),
        G₂.Regular (fun z : G₂.Point L =>
          ∑ i ∈ s, c i * (a i).app L ((x, z) : (prodFunctor G₁ G₂).obj L)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨0, Fin.elim0, Fin.elim0, fun _ => by simp⟩
      | @insert i s hi ih =>
        obtain ⟨n₁, b₁, d₁, h₁⟩ := hreg_item i
        obtain ⟨n₂, b₂, d₂, h₂⟩ := ih
        refine ⟨n₁ + n₂, Fin.append b₁ b₂, Fin.append (fun j => c i * d₁ j) d₂, fun z => ?_⟩
        dsimp only at h₁ h₂ ⊢
        rw [Finset.sum_insert hi, h₁ z, h₂ z, Finset.mul_sum, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
        · refine Finset.sum_congr rfl fun j _ => by simp
    refine ⟨fun z => f (x, z), ?_, hfx, fun z hz => hfW (x, z) hz⟩
    have hfun : (fun z : G₂.Point L => f (x, z)) =
        fun z => ∑ i ∈ Finset.univ, c i * (a i).app L ((x, z) : (prodFunctor G₁ G₂).obj L) :=
      funext fun z => hf (x, z)
    rw [hfun]
    exact hreg_sum Finset.univ
  have hclosed_slice₁ {W : Set ((prodFunctor G₁ G₂).obj L)}
      (hW : (prodFunctor G₁ G₂).Closed W) :
      G₁.Closed ((fun x : G₁.Point L => ((x, (1 : G₂.Point L)) : (prodFunctor G₁ G₂).obj L)) ⁻¹' W) := by
    intro x hx
    obtain ⟨f, ⟨m, a, c, hf⟩, hfx, hfW⟩ := hW (x, 1) hx
    have hreg_item (i : Fin m) :
        G₁.Regular (fun z : G₁.Point L => (a i).app L ((z, 1) : (prodFunctor G₁ G₂).obj L)) := by
      let t : A₁ ⊗[K] A₂ := (prodCoordinates G₁ G₂).value (a i)
      refine ⟨1, fun _ => (inclLeft G₁ G₂).pull t, fun _ => 1, fun z => ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      have hv := (prodCoordinates G₁ G₂).value_apply (a i)
        (((prodCoordinates G₁ G₂).points L).symm (z, 1))
      rw [MulEquiv.apply_symm_apply ((prodCoordinates G₁ G₂).points L) (z, 1)] at hv
      rw [hv]
      change Algebra.TensorProduct.productMap z.eval (1 : G₂.Point L).eval t =
        z.eval (Algebra.TensorProduct.productMap (AlgHom.id K A₁) ((Algebra.ofId K A₁).comp G₂.ε) t)
      induction t using TensorProduct.inductionOn with
      | add u v hu hv' => simp only [map_add, hu, hv']
      | tmul a₁ a₂ =>
        simp only [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          map_mul, Point.one_eval, Algebra.ofId_apply, AlgHom.commutes]
    have hreg_sum : ∀ (s : Finset (Fin m)),
        G₁.Regular (fun z : G₁.Point L =>
          ∑ i ∈ s, c i * (a i).app L ((z, 1) : (prodFunctor G₁ G₂).obj L)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨0, Fin.elim0, Fin.elim0, fun _ => by simp⟩
      | @insert i s hi ih =>
        obtain ⟨n₁, b₁, d₁, h₁⟩ := hreg_item i
        obtain ⟨n₂, b₂, d₂, h₂⟩ := ih
        refine ⟨n₁ + n₂, Fin.append b₁ b₂, Fin.append (fun j => c i * d₁ j) d₂, fun z => ?_⟩
        dsimp only at h₁ h₂ ⊢
        rw [Finset.sum_insert hi, h₁ z, h₂ z, Finset.mul_sum, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
        · refine Finset.sum_congr rfl fun j _ => by simp
    refine ⟨fun z => f (z, 1), ?_, hfx, fun z hz => hfW (z, 1) hz⟩
    have hfun : (fun z : G₁.Point L => f (z, 1)) =
        fun z => ∑ i ∈ Finset.univ, c i * (a i).app L ((z, 1) : (prodFunctor G₁ G₂).obj L) :=
      funext fun z => hf (z, 1)
    rw [hfun]
    exact hreg_sum Finset.univ
  refine ⟨⟨(1, 1), Set.mem_univ _⟩, fun U V hU hV hcov hdisj => ?_⟩
  have hcontain (U V : Set ((prodFunctor G₁ G₂).obj L))
      (hU : (prodFunctor G₁ G₂).Closed U) (hV : (prodFunctor G₁ G₂).Closed V)
      (hcov : Set.univ ⊆ U ∪ V) (hdisj : Set.univ ∩ U ∩ V = ∅)
      (h11 : (((1 : G₁.Point L), (1 : G₂.Point L)) : (prodFunctor G₁ G₂).obj L) ∈ U) :
      Set.univ ⊆ U := by
    have hslice₁ : Set.univ ⊆
        (fun x : G₁.Point L => ((x, (1 : G₂.Point L)) : (prodFunctor G₁ G₂).obj L)) ⁻¹' U := by
      rcases c₁.2 _ _ (hclosed_slice₁ hU) (hclosed_slice₁ hV)
        (fun x _ => hcov (Set.mem_univ ((x, 1) : (prodFunctor G₁ G₂).obj L)))
        (Set.eq_empty_of_forall_notMem fun x hx =>
          Set.notMem_empty ((x, 1) : (prodFunctor G₁ G₂).obj L)
            (hdisj ▸ ⟨⟨Set.mem_univ _, hx.1.2⟩, hx.2⟩)) with h | h
      · exact h
      · exfalso
        exact Set.notMem_empty (((1 : G₁.Point L), (1 : G₂.Point L)) : (prodFunctor G₁ G₂).obj L)
          (hdisj ▸ ⟨⟨Set.mem_univ _, h11⟩, h (Set.mem_univ 1)⟩)
    intro p _
    rcases p with ⟨x, y⟩
    have hx1 : ((x, (1 : G₂.Point L)) : (prodFunctor G₁ G₂).obj L) ∈ U := hslice₁ (Set.mem_univ x)
    rcases c₂.2 _ _ (hclosed_slice₂ x hU) (hclosed_slice₂ x hV)
      (fun z _ => hcov (Set.mem_univ ((x, z) : (prodFunctor G₁ G₂).obj L)))
      (Set.eq_empty_of_forall_notMem fun z hz =>
        Set.notMem_empty ((x, z) : (prodFunctor G₁ G₂).obj L)
          (hdisj ▸ ⟨⟨Set.mem_univ _, hz.1.2⟩, hz.2⟩)) with h | h
    · exact h (Set.mem_univ y)
    · exfalso
      exact Set.notMem_empty ((x, (1 : G₂.Point L)) : (prodFunctor G₁ G₂).obj L)
        (hdisj ▸ ⟨⟨Set.mem_univ _, hx1⟩, h (Set.mem_univ 1)⟩)
  rcases hcov (Set.mem_univ (((1 : G₁.Point L), (1 : G₂.Point L)) : (prodFunctor G₁ G₂).obj L)) with h1U | h1V
  · exact Or.inl (hcontain U V hU hV hcov hdisj h1U)
  · refine Or.inr (hcontain V U hV hU ?_ ?_ h1V)
    · simpa only [Set.union_comm] using hcov
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hp, hpV⟩, hpU⟩
      exact Set.notMem_empty p (hdisj ▸ ⟨⟨hp, hpU⟩, hpV⟩)

/-- If `G` is connected reductive and `Z` is a connected reductive split torus over an
algebraically closed field of characteristic two, then `G × Z` is connected reductive. -/
theorem prodGroup_reductive [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A₁] [Algebra.FiniteType K A₂]
    {G : AffineGroup K A₁} {Z : AffineGroup K A₂}
    (redG : G.Reductive) (redZ : Z.Reductive) (hZ : Z.IsSplitTorus) :
    (prodGroup G Z).Reductive := by
  refine ⟨prodGroup_smooth (G₁ := G) (G₂ := Z) redG.smooth redZ.smooth,
    fun L _ _ _ => prodGroup_connected (G₁ := G) (G₂ := Z) (redG.connected L) (redZ.connected L), ?_⟩
  intro L _ _ _ U hU_norm hU_closed hU_conn hU_unip
  let e : (prodGroup G Z).Point L ≃* G.Point L × Z.Point L := (prodCoordinates G Z).points L
  have hsnd_one : ∀ u ∈ U, (e u).2 = 1 := by
    intro u hu
    obtain ⟨k, hk⟩ := hU_unip u hu
    have hk2 : (e u).2 ^ (2 ^ k) = 1 := by
      have h := congrArg (fun p : (prodGroup G Z).Point L => (e p).2) hk
      rw [map_pow e, map_one e] at h
      exact h
    exact hZ.unipotent_point_eq_one redZ.smooth hk2
  have hU_eq_incl : ∀ u ∈ U, (inclLeft G Z).point (e u).1 = u := by
    intro u hu
    apply e.injective
    have hpt (g : G.Point L) :
        e ((inclLeft G Z).point g) = (g, 1) := by
      refine Prod.ext (Point.ext (AlgHom.ext fun a => ?_)) (Point.ext (AlgHom.ext fun b => ?_))
      · change g.eval (Algebra.TensorProduct.productMap (AlgHom.id K A₁)
          ((Algebra.ofId K A₁).comp Z.ε) (a ⊗ₜ[K] (1 : A₂))) = g.eval a
        rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          map_one, map_one, mul_one]
      · change g.eval (Algebra.TensorProduct.productMap (AlgHom.id K A₁)
          ((Algebra.ofId K A₁).comp Z.ε) ((1 : A₁) ⊗ₜ[K] b)) = algebraMap K L (Z.ε b)
        rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          one_mul, Algebra.ofId_apply, AlgHom.commutes]
    rw [hpt]
    exact Prod.ext rfl (hsnd_one u hu).symm
  let U₁ : Subgroup (G.Point L) := U.map (fstHom G Z).point
  have hfst_eq (u : (prodGroup G Z).Point L) :
      (fstHom G Z).point u = (e u).1 := rfl
  have hU₁_norm : U₁.Normal := by
    constructor
    intro g hg x
    obtain ⟨u, hu, rfl⟩ := hg
    have hx : (inclLeft G Z).point x * u * ((inclLeft G Z).point x)⁻¹ ∈ U :=
      hU_norm.conj_mem u hu ((inclLeft G Z).point x)
    refine ⟨(inclLeft G Z).point x * u * ((inclLeft G Z).point x)⁻¹, hx, ?_⟩
    rw [map_mul, map_mul, map_inv]
    have hfi : (fstHom G Z).point ((inclLeft G Z).point x) = x := by
      change ((fstHom G Z).comp (inclLeft G Z)).point x = x
      rw [fstHom_comp_inclLeft]
      rfl
    rw [hfi]
  have hU₁_closed : G.Closed (U₁ : Set (G.Point L)) := by
    have hpre : (U₁ : Set (G.Point L)) = (inclLeft G Z).point ⁻¹' (U : Set _) := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Set.mem_preimage, hfst_eq, hU_eq_incl u hu]
        exact hu
      · intro hx
        refine ⟨(inclLeft G Z).point x, hx, ?_⟩
        change ((fstHom G Z).comp (inclLeft G Z)).point x = x
        rw [fstHom_comp_inclLeft]
        rfl
    rw [hpre]
    intro x hx
    obtain ⟨f, ⟨m, a, c, hf⟩, hfx, hfU⟩ := hU_closed ((inclLeft G Z).point x) hx
    refine ⟨fun z => f ((inclLeft G Z).point z),
      ⟨m, fun i => (inclLeft G Z).pull (a i), c, fun z => hf ((inclLeft G Z).point z)⟩,
      hfx, fun z hz => hfU ((inclLeft G Z).point z) hz⟩
  have hU₁_conn : G.Connected (U₁ : Set (G.Point L)) := by
    refine ⟨⟨1, U₁.one_mem⟩, fun V W hV hW hcov hdisj => ?_⟩
    have hpre_closed {S : Set (G.Point L)} (hS : G.Closed S) :
        (prodGroup G Z).Closed ((fstHom G Z).point ⁻¹' S) := by
      intro x hx
      obtain ⟨f, ⟨m, a, c, hf⟩, hfx, hfS⟩ := hS ((fstHom G Z).point x) hx
      refine ⟨fun z => f ((fstHom G Z).point z),
        ⟨m, fun i => (fstHom G Z).pull (a i), c, fun z => hf ((fstHom G Z).point z)⟩,
        hfx, fun z hz => hfS ((fstHom G Z).point z) hz⟩
    rcases hU_conn.2 _ _ (hpre_closed hV) (hpre_closed hW)
      (fun u hu => hcov ⟨u, hu, rfl⟩)
      (Set.eq_empty_of_forall_notMem fun u hu =>
        Set.notMem_empty ((fstHom G Z).point u) (hdisj ▸ ⟨⟨⟨u, hu.1.1, rfl⟩, hu.1.2⟩, hu.2⟩)) with h | h
    · left; rintro _ ⟨u, hu, rfl⟩; exact h hu
    · right; rintro _ ⟨u, hu, rfl⟩; exact h hu
  have hU₁_unip : ∀ g ∈ U₁, ∃ n : ℕ, g ^ (2 ^ n : ℕ) = 1 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨n, hn⟩ := hU_unip u hu
    exact ⟨n, by rw [← map_pow, hn, map_one]⟩
  have hU₁_bot : U₁ = ⊥ := redG.radical L U₁ hU₁_norm hU₁_closed hU₁_conn hU₁_unip
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  have hfst1 : (fstHom G Z).point u = 1 := Subgroup.mem_bot.mp (hU₁_bot ▸ ⟨u, hu, rfl⟩)
  rw [← hU_eq_incl u hu, ← hfst_eq, hfst1, map_one]

end ProductGroup

section ProductReduction
variable [IsAlgClosed K]
variable (G : AffineGroup K A₁) (Z : AffineGroup K A₂)

/-- Monomial `K`-basis of a smooth split torus coordinate algebra. -/
private def torusMonomialBasis {r : ℕ} (T : Z.Torus r) (full : Function.Surjective T.τ)
    (sep : Z.separating) : Module.Basis (Lattice r) K A₂ :=
  Module.Basis.mk (v := T.monomial)
    (by
      rw [linearIndependent_iff']
      intro S c hc i hi
      apply Lattice.coefficient_eq (K := K) S c (fun _ => 0) (fun t => ?_) i hi
      have h := congrArg (T.τ t).eval hc
      simp only [map_sum, map_smul, T.eval_monomial, map_zero, smul_eq_mul] at h
      simpa only [smul_eq_mul, mul_comm, zero_mul, Finset.sum_const_zero] using h)
    (by
      rw [top_le_iff, eq_top_iff]
      intro x _
      obtain ⟨S, c, rfl⟩ := T.monomials_span full sep x
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private theorem torusMonomialBasis_apply {r : ℕ} (T : Z.Torus r) (full : Function.Surjective T.τ)
    (sep : Z.separating) (i : Lattice r) :
    torusMonomialBasis Z T full sep i = T.monomial i := by
  simp [torusMonomialBasis]

section TateOrderReduction
variable [CharP K 2] [Algebra.FiniteType K A₂]

/-- Surjectivity of `(fstHom G Z).pullT` when `Z` is a smooth split torus. -/
theorem prod_pullT_surjective (sZ : Z.Smooth) (hZ : Z.IsSplitTorus) :
    Function.Surjective (fstHom G Z).pullT := by
  classical
  obtain ⟨r, T, full⟩ := hZ
  have sep : Z.separating := Z.separating_of_smooth sZ
  let b := torusMonomialBasis Z T full sep
  have hb (i : Lattice r) : b i = T.monomial i := torusMonomialBasis_apply Z T full sep i
  have hsum_repr (z : A₂) : z = ∑ i ∈ (b.repr z).support, (b.repr z i) • b i := by
    have h := b.linearCombination_repr z
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    exact h.symm
  let coeff (i : Lattice r) : A₁ ⊗[K] A₂ →ₗ[K] A₁ :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun z => (b.repr z i) • a
            map_add' := fun z₁ z₂ => by rw [map_add, Finsupp.add_apply, add_smul]
            map_smul' := fun k z => by rw [map_smul, Finsupp.smul_apply, smul_assoc]; rfl }
        map_add' := fun a₁ a₂ => LinearMap.ext fun z => smul_add _ _ _
        map_smul' := fun k a => LinearMap.ext fun z => by
          change (b.repr z i) • (k • a) = k • ((b.repr z i) • a)
          rw [smul_comm] }
  have hcoeff_tmul (i : Lattice r) (a : A₁) (z : A₂) :
      coeff i (a ⊗ₜ[K] z) = (b.repr z i) • a := rfl
  have hexpand (u : A₁ ⊗[K] A₂) :
      ∃ S : Finset (Lattice r), (∀ i ∉ S, coeff i u = 0) ∧
        u = ∑ i ∈ S, coeff i u ⊗ₜ[K] T.monomial i := by
    induction u using TensorProduct.inductionOn with
    | tmul a z =>
      refine ⟨(b.repr z).support, fun i hi => ?_, ?_⟩
      · rw [hcoeff_tmul, Finsupp.notMem_support_iff.mp hi, zero_smul]
      · conv_lhs => rw [hsum_repr z]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb i, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hcoeff_tmul]
    | add u₁ u₂ hu₁ hu₂ =>
      obtain ⟨S₁, h1, e1⟩ := hu₁
      obtain ⟨S₂, h2, e2⟩ := hu₂
      refine ⟨S₁ ∪ S₂, fun i hi => ?_, ?_⟩
      · rw [map_add, h1 i (fun h => hi (Finset.mem_union_left _ h)),
          h2 i (fun h => hi (Finset.mem_union_right _ h)), add_zero]
      · have h1' : u₁ = ∑ i ∈ S₁ ∪ S₂, coeff i u₁ ⊗ₜ[K] T.monomial i := by
          conv_lhs => rw [e1]
          refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
          rw [h1 i hi, TensorProduct.zero_tmul]
        have h2' : u₂ = ∑ i ∈ S₁ ∪ S₂, coeff i u₂ ⊗ₜ[K] T.monomial i := by
          conv_lhs => rw [e2]
          refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
          rw [h2 i hi, TensorProduct.zero_tmul]
        conv_lhs => rw [h1', h2']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, TensorProduct.add_tmul]
  have hrepr_sigma (z : A₂) (i : Lattice r) : b.repr (Z.σ z) i = b.repr z (-i) := by
    have hsum : Z.σ z = ∑ j ∈ (b.repr z).support, b.repr z j • b (-j) := by
      conv_lhs => rw [hsum_repr z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hb j, hb (-j), T.monomial_inverse full sep j]
    rw [hsum, map_sum]
    change Finsupp.applyAddHom i _ = _
    simp only [map_sum, Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
    by_cases hi : -i ∈ (b.repr z).support
    · rw [Finset.sum_eq_single (-i)]
      · simp
      · intro j _ hj
        rw [ite_eq_right (fun h => hj (by rw [← h, neg_neg])), mul_zero]
      · intro hni; exact (hni hi).elim
    · rw [Finsupp.notMem_support_iff.mp hi]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ite_eq_right (fun h => hi (by rw [← h, neg_neg]; exact hj)), mul_zero]
  have hcoeff_sigma (u : A₁ ⊗[K] A₂) (i : Lattice r) :
      coeff i ((prodGroup G Z).σ u) = G.σ (coeff (-i) u) := by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
    | tmul a z =>
      rw [prodGroup_sigma_tmul, hcoeff_tmul, hcoeff_tmul, hrepr_sigma, map_smul]
  intro y
  obtain ⟨u, rfl⟩ := Symbol.cls_surjective (prodGroup G Z).σ.toRingHom y
  obtain ⟨S₀, hS₀_zero, hS₀_eq⟩ := hexpand u.val
  let S : Finset (Lattice r) := insert 0 (S₀ ∪ S₀.image (-·))
  have h0S : (0 : Lattice r) ∈ S := Finset.mem_insert_self _ _
  have hS_sym : ∀ i ∈ S, -i ∈ S := by
    intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hi ⊢
    rcases hi with rfl | h | ⟨j, hj, rfl⟩
    · exact Or.inl neg_zero
    · exact Or.inr (Or.inr ⟨i, h, rfl⟩)
    · exact Or.inr (Or.inl (by simpa using hj))
  have hS_eq : u.val = ∑ i ∈ S, coeff i u.val ⊗ₜ[K] T.monomial i := by
    conv_lhs => rw [hS₀_eq]
    have hsub : S₀ ⊆ S := fun i hi => Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)
    refine Finset.sum_subset hsub fun i _ hi => ?_
    rw [hS₀_zero i hi, TensorProduct.zero_tmul]
  have hinv (i : Lattice r) : G.σ (coeff (-i) u.val) = coeff i u.val := by
    rw [← hcoeff_sigma u.val i]
    exact congrArg (coeff i) u.property
  have h0_fixed : G.σ (coeff 0 u.val) = coeff 0 u.val := by
    simpa only [neg_zero] using hinv 0
  let x₀ : Frontier.Tate.fixedRing G.σ.toRingHom := ⟨coeff 0 u.val, h0_fixed⟩
  refine ⟨Symbol.cls G.σ.toRingHom x₀, ?_⟩
  apply (Symbol.cls_eq_iff _ _).mpr
  let w : A₁ ⊗[K] A₂ :=
    ∑ i ∈ S.erase 0, (if WellOrderingRel i (-i) then coeff i u.val else 0) ⊗ₜ[K] T.monomial i
  refine ⟨w, ?_⟩
  have hSe_sym : ∀ i ∈ S.erase 0, -i ∈ S.erase 0 := fun i hi => by
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hne, hS_sym i hiS⟩
  have hσw : (prodGroup G Z).σ w =
      ∑ i ∈ S.erase 0,
        (if WellOrderingRel (-i) i then coeff i u.val else 0) ⊗ₜ[K] T.monomial i := by
    simp only [w, map_sum]
    refine Finset.sum_bij (fun i _ => -i) hSe_sym (fun _ _ _ _ h => neg_injective h)
      (fun i hi => ⟨-i, hSe_sym i hi, neg_neg i⟩) fun i _ => ?_
    rw [prodGroup_sigma_tmul, T.monomial_inverse full sep i, neg_neg]
    split_ifs
    · have hi' : G.σ (coeff i u.val) = coeff (-i) u.val := by
        simpa only [neg_neg] using hinv (-i)
      rw [hi']
    · rw [map_zero]
  have hsum_w : w + (prodGroup G Z).σ w =
      ∑ i ∈ S.erase 0, coeff i u.val ⊗ₜ[K] T.monomial i := by
    rw [hσw]
    simp only [w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hne, _⟩ := Finset.mem_erase.mp hi
    rw [← TensorProduct.add_tmul]
    rcases trichotomous (r := WellOrderingRel) i (-i) with hl | heq | hr
    · rw [ite_eq_left hl, ite_eq_right (asymm hl), add_zero]
    · exact (hne (neg_eq_self.mp heq.symm)).elim
    · rw [ite_eq_right (asymm hr), ite_eq_left hr, zero_add]
  have hu_split : u.val = coeff 0 u.val ⊗ₜ[K] (1 : A₂) +
      ∑ i ∈ S.erase 0, coeff i u.val ⊗ₜ[K] T.monomial i := by
    conv_lhs => rw [hS_eq]
    rw [← Finset.add_sum_erase S (fun i => coeff i u.val ⊗ₜ[K] T.monomial i) h0S,
      T.monomial_zero full sep]
  change w + (prodGroup G Z).σ w = coeff 0 u.val ⊗ₜ[K] (1 : A₂) - u.val
  rw [hsum_w]
  have h2 (v : A₁ ⊗[K] A₂) : -v = v := by
    have : v + v = 0 := by
      rw [← two_smul K v]
      have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
      rw [show (2 : K) • v = 0 by rw [h2K, zero_smul]]
    exact neg_eq_of_add_eq_zero_right this
  have hsub := congrArg (fun v => coeff 0 u.val ⊗ₜ[K] (1 : A₂) - v) hu_split
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, h2] at hsub
  exact hsub.symm

/-- Projection `G × Z → G` and inclusion `G → G × Z` at `1 ∈ Z` induce mutually inverse
`K`-algebra isomorphisms on Tate cohomology `T`. -/
def prod_pullTEquiv (sZ : Z.Smooth) (hZ : Z.IsSplitTorus) : G.T ≃ₐ[K] (prodGroup G Z).T :=
  AlgEquiv.ofAlgHom (fstHom G Z).pullT (inclLeft G Z).pullT
    (by
      apply AlgHom.ext
      intro y
      obtain ⟨x, rfl⟩ := prod_pullT_surjective G Z sZ hZ y
      change (fstHom G Z).pullT (((inclLeft G Z).pullT.comp (fstHom G Z).pullT) x) =
        (fstHom G Z).pullT x
      rw [← Hom.pullT_comp, fstHom_comp_inclLeft, Hom.pullT_id]
      rfl)
    (by
      rw [← Hom.pullT_comp, fstHom_comp_inclLeft, Hom.pullT_id])

theorem prod_pullTEquiv_apply (sZ : Z.Smooth) (hZ : Z.IsSplitTorus) (x : G.T) :
    prod_pullTEquiv G Z sZ hZ x = (fstHom G Z).pullT x := rfl

theorem prod_pullTEquiv_symm_apply (sZ : Z.Smooth) (hZ : Z.IsSplitTorus)
    (y : (prodGroup G Z).T) :
    (prod_pullTEquiv G Z sZ hZ).symm y = (inclLeft G Z).pullT y := rfl

/-- Order filtration preservation for projection `G × Z → G`:
`∀ q : ℤ, ∀ x : G.T, (fstHom G Z).pullT x ∈ (G × Z).orderAt q ↔ x ∈ G.orderAt q`. -/
theorem prod_orderAt_iff (sZ : Z.Smooth) (hZ : Z.IsSplitTorus) (q : ℤ) (x : G.T) :
    (fstHom G Z).pullT x ∈ (prodGroup G Z).orderAt q ↔ x ∈ G.orderAt q := by
  constructor
  · intro hx
    have h1 := (inclLeft G Z).pull_orderAt hx
    have hinv : (inclLeft G Z).pullT ((fstHom G Z).pullT x) = x :=
      (prod_pullTEquiv G Z sZ hZ).symm_apply_apply x
    rwa [hinv] at h1
  · exact (fstHom G Z).pull_orderAt

/-- Order filtration preservation for inclusion `G → G × Z` at `1 ∈ Z`. -/
theorem prod_inclLeft_orderAt_iff (sZ : Z.Smooth) (hZ : Z.IsSplitTorus)
    (q : ℤ) (y : (prodGroup G Z).T) :
    (inclLeft G Z).pullT y ∈ G.orderAt q ↔ y ∈ (prodGroup G Z).orderAt q := by
  constructor
  · intro hy
    have h1 := (fstHom G Z).pull_orderAt hy
    have hinv : (fstHom G Z).pullT ((inclLeft G Z).pullT y) = y :=
      (prod_pullTEquiv G Z sZ hZ).apply_symm_apply y
    rwa [hinv] at h1
  · exact (inclLeft G Z).pull_orderAt

/-- Projection and inclusion induce mutually inverse isomorphisms on `OrderSum`. -/
def prod_pullOrderSumEquiv (sZ : Z.Smooth) (hZ : Z.IsSplitTorus) :
    G.OrderSum ≃ₐ[K] (prodGroup G Z).OrderSum :=
  AlgEquiv.ofAlgHom (fstHom G Z).pullOrderSum (inclLeft G Z).pullOrderSum
    (by
      apply AlgHom.ext
      intro z
      induction z using DirectSum.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [map_add, AlgHom.comp_apply, AlgHom.id_apply] at hu hv ⊢
        rw [hu, hv]
      | of i w =>
        obtain ⟨y, hy, rfl⟩ := (prodGroup G Z).orderClass_surjective i w
        change (fstHom G Z).pullOrderSum ((inclLeft G Z).pullOrderSum
          ((prodGroup G Z).orderTerm i y hy)) = (prodGroup G Z).orderTerm i y hy
        rw [(inclLeft G Z).pullOrderSum_term, (fstHom G Z).pullOrderSum_term]
        exact (prodGroup G Z).orderTerm_congr ((prod_pullTEquiv G Z sZ hZ).apply_symm_apply y))
    (by
      rw [← Hom.pullOrderSum_comp, fstHom_comp_inclLeft, Hom.pullOrderSum_id])

/-- Projection and inclusion induce mutually inverse isomorphisms on `GrT`. -/
def prod_pullGrTEquiv (sZ : Z.Smooth) (hZ : Z.IsSplitTorus) :
    G.GrT ≃ₐ[K] (prodGroup G Z).GrT :=
  AlgEquiv.ofAlgHom (fstHom G Z).pullGrT (inclLeft G Z).pullGrT
    (by
      apply AlgHom.ext
      intro z
      have h' : (fstHom G Z).pullOrderSum ((inclLeft G Z).pullOrderSum
          ((prodGroup G Z).orderSumEquiv.symm z)) = (prodGroup G Z).orderSumEquiv.symm z :=
        (prod_pullOrderSumEquiv G Z sZ hZ).apply_symm_apply _
      have hnat := congrArg (prodGroup G Z).orderSumEquiv h'
      rw [(fstHom G Z).orderSum_natural, (inclLeft G Z).orderSum_natural,
        AlgEquiv.apply_symm_apply] at hnat
      exact hnat)
    (by
      rw [← Hom.pullGrT_comp, fstHom_comp_inclLeft, Hom.pullGrT_id])

attribute [local instance] tensor_finiteType

end TateOrderReduction

section ExtHReduction
variable [CharP K 2] [Algebra.FiniteType K A₁] [Algebra.FiniteType K A₂]
attribute [local instance] tensor_finiteType

/-- Projection and inclusion induce mutually inverse isomorphisms on `FirstExt` when
`G` is connected reductive and `Z` is a connected reductive split torus. -/
def prod_pullExtEquiv (redG : G.Reductive) (redZ : Z.Reductive) (hZ : Z.IsSplitTorus) :
    G.FirstExt ≃ₐ[K] (prodGroup G Z).FirstExt :=
  let redP : (prodGroup G Z).Reductive := prodGroup_reductive redG redZ hZ
  AlgEquiv.ofAlgHom (fstHom G Z).pullExt (inclLeft G Z).pullExt
    (by
      apply AlgHom.ext
      intro u
      obtain ⟨z, rfl⟩ := redP.orderSumSymbol.surjective u
      change (fstHom G Z).pullExt ((inclLeft G Z).pullExt (redP.orderSumSymbol z)) =
        redP.orderSumSymbol z
      rw [← redG.orderSumSymbol_natural redP (inclLeft G Z),
        ← redP.orderSumSymbol_natural redG (fstHom G Z)]
      exact congrArg redP.orderSumSymbol ((prod_pullOrderSumEquiv G Z redZ.smooth hZ).apply_symm_apply z))
    (by
      rw [← Hom.pullExt_comp, fstHom_comp_inclLeft, Hom.pullExt_id])

theorem prod_pullExtEquiv_apply (redG : G.Reductive) (redZ : Z.Reductive) (hZ : Z.IsSplitTorus)
    (x : G.FirstExt) :
    prod_pullExtEquiv G Z redG redZ hZ x = (fstHom G Z).pullExt x := rfl

theorem prod_pullExtEquiv_symm_apply (redG : G.Reductive) (redZ : Z.Reductive) (hZ : Z.IsSplitTorus)
    (y : (prodGroup G Z).FirstExt) :
    (prod_pullExtEquiv G Z redG redZ hZ).symm y = (inclLeft G Z).pullExt y := rfl

/-- Projection and inclusion induce mutually inverse isomorphisms on `H` when
`G` is connected reductive and `Z` is a connected reductive split torus. -/
def prod_pullHEquiv (redG : G.Reductive) (redZ : Z.Reductive) (hZ : Z.IsSplitTorus) :
    G.H ≃ₐ[K] (prodGroup G Z).H :=
  AlgEquiv.ofAlgHom (fstHom G Z).pullH (inclLeft G Z).pullH
    (by
      apply AlgHom.ext
      intro u
      apply (prodGroup G Z).barExt.injective
      change (prodGroup G Z).barExt ((fstHom G Z).pullH ((inclLeft G Z).pullH u)) =
        (prodGroup G Z).barExt u
      rw [← (fstHom G Z).pullExt_barExt, ← (inclLeft G Z).pullExt_barExt]
      exact (prod_pullExtEquiv G Z redG redZ hZ).apply_symm_apply ((prodGroup G Z).barExt u))
    (by
      rw [← Hom.pullH_comp, fstHom_comp_inclLeft, Hom.pullH_id])

theorem prod_pullHEquiv_apply (redG : G.Reductive) (redZ : Z.Reductive) (hZ : Z.IsSplitTorus)
    (x : G.H) :
    prod_pullHEquiv G Z redG redZ hZ x = (fstHom G Z).pullH x := rfl

theorem prod_pullHEquiv_symm_apply (redG : G.Reductive) (redZ : Z.Reductive) (hZ : Z.IsSplitTorus)
    (y : (prodGroup G Z).H) :
    (prod_pullHEquiv G Z redG redZ hZ).symm y = (inclLeft G Z).pullH y := rfl

end ExtHReduction

end ProductReduction
end
end CharTwo.AffineGroup
