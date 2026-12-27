import CharTwo.ExampleCoupledProduct
import CharTwo.SymbolSLReductive
import CharTwo.FunctorTheorems

/-!
# The product group SL₂ × SL₂

Coordinate algebra `SL2.Coord K ⊗[K] SL2.Coord K`, matrix-pair functor
of points on every commutative `K`-algebra, and proof of reductivity
over every characteristic-two field.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Algebra.TensorProduct Polynomial

variable (K : Type) [Field K]

abbrev A2 := SL2.Coord K ⊗[K] SL2.Coord K
abbrev S2 := prodGroup (SL2.group K) (SL2.group K)

abbrev GenIdx := Fin 2 × SL2.Index

def x1 (i : SL2.Index) : A2 K := SL2.entry K i.1 i.2 ⊗ₜ[K] (1 : SL2.Coord K)
def x2 (i : SL2.Index) : A2 K := (1 : SL2.Coord K) ⊗ₜ[K] SL2.entry K i.1 i.2

def gen (g : GenIdx) : A2 K :=
  if g.1 = 0 then x1 K g.2 else x2 K g.2

@[simp] theorem gen_zero (i : SL2.Index) : gen K (0, i) = x1 K i := rfl
@[simp] theorem gen_one (i : SL2.Index) : gen K (1, i) = x2 K i := rfl

abbrev a1 : A2 K := x1 K (0, 0)
abbrev b1 : A2 K := x1 K (0, 1)
abbrev c1 : A2 K := x1 K (1, 0)
abbrev e1 : A2 K := x1 K (1, 1)
abbrev a2 : A2 K := x2 K (0, 0)
abbrev b2 : A2 K := x2 K (0, 1)
abbrev c2 : A2 K := x2 K (1, 0)
abbrev e2 : A2 K := x2 K (1, 1)

theorem det1 : a1 K * e1 K - b1 K * c1 K = 1 := by
  change (SL2.a K ⊗ₜ[K] (1 : SL2.Coord K)) * (SL2.e K ⊗ₜ[K] 1) -
      (SL2.b K ⊗ₜ[K] 1) * (SL2.c K ⊗ₜ[K] 1) = 1 ⊗ₜ[K] 1
  rw [tmul_mul_tmul, tmul_mul_tmul, mul_one, ← TensorProduct.sub_tmul, SL2.det_relation]

theorem det2 : a2 K * e2 K - b2 K * c2 K = 1 := by
  change ((1 : SL2.Coord K) ⊗ₜ[K] SL2.a K) * (1 ⊗ₜ[K] SL2.e K) -
      (1 ⊗ₜ[K] SL2.b K) * (1 ⊗ₜ[K] SL2.c K) = 1 ⊗ₜ[K] 1
  rw [tmul_mul_tmul, tmul_mul_tmul, mul_one, ← TensorProduct.tmul_sub, SL2.det_relation]

theorem finite_type_S2 : Algebra.FiniteType K (A2 K) := by
  let := SL2.finite_type K
  exact prodFiniteType

theorem S2_char [CharP K 2] : CharP (A2 K) 2 := by
  have : Nontrivial (A2 K) := (S2 K).ε.toRingHom.domain_nontrivial
  exact charP_of_injective_algebraMap (algebraMap K (A2 K)).injective 2

def pointsS2 (R : Type) [CommRing R] [Algebra K R] :
    (S2 K).Point R ≃* SL2.Mat R × SL2.Mat R :=
  (prodPoints (SL2.group K) (SL2.group K) R).trans
    (MulEquiv.prodCongr (SL2.points K R) (SL2.points K R))

theorem pointsS2_fst {R : Type} [CommRing R] [Algebra K R]
    (x : (S2 K).Point R) (i j : Fin 2) :
    (pointsS2 K R x).1 i j = x.eval (x1 K (i, j)) := by
  change (SL2.points K R (prodPoints _ _ R x).1) i j = _
  rw [SL2.points_entry]
  exact ((prodPoints_eval_tmul _ _ x _ 1).trans (by rw [map_one, mul_one])).symm

theorem pointsS2_snd {R : Type} [CommRing R] [Algebra K R]
    (x : (S2 K).Point R) (i j : Fin 2) :
    (pointsS2 K R x).2 i j = x.eval (x2 K (i, j)) := by
  change (SL2.points K R (prodPoints _ _ R x).2) i j = _
  rw [SL2.points_entry]
  exact ((prodPoints_eval_tmul _ _ x 1 _).trans (by rw [map_one, one_mul])).symm

def evaluateS2 {R : Type} [CommRing R] [Algebra K R]
    (x y : SL2.Mat R) : A2 K →ₐ[K] R :=
  productMap (SL2.evaluate K x) (SL2.evaluate K y)

@[simp] theorem evalS2_x1 {R : Type} [CommRing R] [Algebra K R]
    (x y : SL2.Mat R) (i : SL2.Index) :
    evaluateS2 K x y (x1 K i) = x i.1 i.2 := by
  rw [evaluateS2, x1, productMap_apply_tmul, map_one, mul_one, SL2.eval_entry]

@[simp] theorem evalS2_x2 {R : Type} [CommRing R] [Algebra K R]
    (x y : SL2.Mat R) (i : SL2.Index) :
    evaluateS2 K x y (x2 K i) = y i.1 i.2 := by
  rw [evaluateS2, x2, productMap_apply_tmul, map_one, one_mul, SL2.eval_entry]

theorem hom_ext_S2 {R : Type} [CommRing R] [Algebra K R] {f g : A2 K →ₐ[K] R}
    (h1 : ∀ i, f (x1 K i) = g (x1 K i)) (h2 : ∀ i, f (x2 K i) = g (x2 K i)) : f = g := by
  apply AlgHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul a b =>
    have hf1 : f.comp (includeLeft (R := K) (S := K) (A := SL2.Coord K) (B := SL2.Coord K)) =
        g.comp includeLeft :=
      SL2.hom_ext K fun i j => h1 (i, j)
    have hf2 : f.comp (includeRight (R := K) (A := SL2.Coord K) (B := SL2.Coord K)) =
        g.comp includeRight :=
      SL2.hom_ext K fun i j => h2 (i, j)
    have hmul : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : SL2.Coord K)) * ((1 : SL2.Coord K) ⊗ₜ[K] b) := by
      rw [tmul_mul_tmul, mul_one, one_mul]
    rw [hmul, map_mul, map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hf1 a) (DFunLike.congr_fun hf2 b)

theorem evalGen_surjective :
    Function.Surjective (MvPolynomial.aeval (R := K) (gen K)) := by
  let f := MvPolynomial.aeval (R := K) (gen K)
  have h1 (a : SL2.Coord K) : a ⊗ₜ[K] (1 : SL2.Coord K) ∈ f.range := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (SL2.ideal K) a
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      exact f.range.algebraMap_mem r
    | add p q hp hq =>
      rw [map_add, TensorProduct.add_tmul]; exact f.range.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      change (SL2.quotient K p * SL2.entry K i.1 i.2) ⊗ₜ[K] (1 : SL2.Coord K) ∈ f.range
      have hm : (SL2.quotient K p * SL2.entry K i.1 i.2) ⊗ₜ[K] (1 : SL2.Coord K) =
          (SL2.quotient K p ⊗ₜ[K] (1 : SL2.Coord K)) * x1 K i := by
        rw [x1, tmul_mul_tmul, mul_one]
      rw [hm]
      exact f.range.mul_mem hp ⟨MvPolynomial.X (0, i), MvPolynomial.aeval_X _ _⟩
  have h2 (b : SL2.Coord K) : (1 : SL2.Coord K) ⊗ₜ[K] b ∈ f.range := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (SL2.ideal K) b
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      have he : (1 : SL2.Coord K) ⊗ₜ[K] algebraMap K (SL2.Coord K) r = Algebra.ofId K (A2 K) r :=
        (includeRight (R := K) (A := SL2.Coord K) (B := SL2.Coord K)).commutes r
      rw [he]
      exact f.range.algebraMap_mem r
    | add p q hp hq =>
      rw [map_add, TensorProduct.tmul_add]; exact f.range.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      change (1 : SL2.Coord K) ⊗ₜ[K] (SL2.quotient K p * SL2.entry K i.1 i.2) ∈ f.range
      have hm : (1 : SL2.Coord K) ⊗ₜ[K] (SL2.quotient K p * SL2.entry K i.1 i.2) =
          ((1 : SL2.Coord K) ⊗ₜ[K] SL2.quotient K p) * x2 K i := by
        rw [x2, tmul_mul_tmul, mul_one]
      rw [hm]
      exact f.range.mul_mem hp ⟨MvPolynomial.X (1, i), MvPolynomial.aeval_X _ _⟩
  intro t
  change t ∈ f.range
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => exact f.range.add_mem hu hv
  | tmul a b =>
    have hm : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : SL2.Coord K)) * ((1 : SL2.Coord K) ⊗ₜ[K] b) := by
      rw [tmul_mul_tmul, mul_one, one_mul]
    rw [hm]
    exact f.range.mul_mem (h1 a) (h2 b)

theorem gen_induction {p : A2 K → Prop}
    (scalar : ∀ r : K, p (Algebra.ofId K (A2 K) r))
    (add : ∀ u v, p u → p v → p (u + v))
    (mul : ∀ u g, p u → p (u * gen K g)) (t : A2 K) : p t := by
  obtain ⟨f, rfl⟩ := evalGen_surjective K t
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h : MvPolynomial.aeval (R := K) (gen K) (MvPolynomial.C r) = Algebra.ofId K (A2 K) r :=
      MvPolynomial.aeval_C _ r
    rw [h]
    exact scalar r
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | mul_X f g hf => rw [map_mul, MvPolynomial.aeval_X]; exact mul _ g hf

theorem noncommutativeS2 : ∃ x y : (S2 K).Point K, x * y ≠ y * x := by
  obtain ⟨x, y, h⟩ := SL2.noncommutative K
  let f := (prodPoints (SL2.group K) (SL2.group K) K).symm
  refine ⟨f (x, 1), f (y, 1), fun he => h ?_⟩
  have h' := congrArg (fun p => (prodPoints (SL2.group K) (SL2.group K) K p).1) he
  simpa only [f, map_mul, MulEquiv.apply_symm_apply, Prod.fst_mul] using h'

private theorem path_regular_S2 {L : Type} [Field L] [Algebra K L]
    {f : (prodFunctor (SL2.group K) (SL2.group K)).obj L → L}
    (hf : (prodFunctor (SL2.group K) (SL2.group K)).Regular f)
    (p : (prodFunctor (SL2.group K) (SL2.group K)).obj L[X]) :
    ∃ q : L[X], ∀ t : L,
      f ((prodFunctor (SL2.group K) (SL2.group K)).map (SL2.atScalar K t) p) = q.eval t := by
  obtain ⟨n, z, c, h⟩ := hf
  refine ⟨∑ i, C (c i) * (z i).app L[X] p, fun t => ?_⟩
  rw [h, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_mul, eval_C, (z i).natural, SL2.atScalar_apply]

theorem reductiveS2 [CharP K 2] : (S2 K).Reductive := by
  apply (prodCoordinates (SL2.group K) (SL2.group K)).reductive_iff.mp
  let F := prodFunctor (SL2.group K) (SL2.group K)
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ _ _ p hp hz x
    have hsm : (SL2.group K).Smooth := (SL2.reductive K).smooth
    obtain ⟨y₁, hy₁⟩ := hsm p hp hz x.1.eval
    obtain ⟨y₂, hy₂⟩ := hsm p hp hz x.2.eval
    exact ⟨(⟨y₁⟩, ⟨y₂⟩), Prod.ext (Point.ext hy₁) (Point.ext hy₂)⟩
  · intro L _ _ _
    have hpath (x : F.obj L) :
        ∃ p : F.obj L[X], F.map (SL2.atScalar K (0 : L)) p = 1 ∧
          F.map (SL2.atScalar K (1 : L)) p = x := by
      obtain ⟨p₁, hp₁0, hp₁1⟩ := SL2.path K (L := L) (SL2.points K L x.1)
      obtain ⟨p₂, hp₂0, hp₂1⟩ := SL2.path K (L := L) (SL2.points K L x.2)
      refine ⟨((SL2.points K L[X]).symm p₁, (SL2.points K L[X]).symm p₂), ?_, ?_⟩
      · apply Prod.ext <;> apply (SL2.points K L).injective
        · change SL2.points K L (Point.extend (SL2.atScalar K (0 : L))
              ((SL2.points K L[X]).symm p₁)) = SL2.points K L 1
          rw [map_one]; exact ((SL2.coordinates K).points_natural _ _).trans
            (by rw [show (SL2.coordinates K).points L[X] ((SL2.points K L[X]).symm p₁) = p₁ from
              (SL2.points K L[X]).apply_symm_apply p₁]; exact hp₁0)
        · change SL2.points K L (Point.extend (SL2.atScalar K (0 : L))
              ((SL2.points K L[X]).symm p₂)) = SL2.points K L 1
          rw [map_one]; exact ((SL2.coordinates K).points_natural _ _).trans
            (by rw [show (SL2.coordinates K).points L[X] ((SL2.points K L[X]).symm p₂) = p₂ from
              (SL2.points K L[X]).apply_symm_apply p₂]; exact hp₂0)
      · apply Prod.ext <;> apply (SL2.points K L).injective
        · change SL2.points K L (Point.extend (SL2.atScalar K (1 : L))
              ((SL2.points K L[X]).symm p₁)) = SL2.points K L x.1
          exact ((SL2.coordinates K).points_natural _ _).trans
            (by rw [show (SL2.coordinates K).points L[X] ((SL2.points K L[X]).symm p₁) = p₁ from
              (SL2.points K L[X]).apply_symm_apply p₁]; exact hp₁1)
        · change SL2.points K L (Point.extend (SL2.atScalar K (1 : L))
              ((SL2.points K L[X]).symm p₂)) = SL2.points K L x.2
          exact ((SL2.coordinates K).points_natural _ _).trans
            (by rw [show (SL2.coordinates K).points L[X] ((SL2.points K L[X]).symm p₂) = p₂ from
              (SL2.points K L[X]).apply_symm_apply p₂]; exact hp₂1)
    have side (U V : Set (F.obj L)) (hU : F.Closed U) (hV : F.Closed V)
        (cover : Set.univ ⊆ U ∪ V) (ho : (1 : F.obj L) ∉ V) : Set.univ ⊆ U := by
      intro x _
      by_contra hn
      obtain ⟨f, hf, hfx, hfu⟩ := hU x hn
      obtain ⟨g, hg, hgo, hgv⟩ := hV 1 ho
      obtain ⟨p, hp, hx⟩ := hpath x
      obtain ⟨r, hr⟩ := path_regular_S2 K hf p
      obtain ⟨s, hs⟩ := path_regular_S2 K hg p
      have hz : r * s = 0 := by
        apply Polynomial.funext
        intro t
        rw [eval_mul, eval_zero, ← hr, ← hs]
        rcases cover (Set.mem_univ (F.map (SL2.atScalar K t) p)) with h | h
        · rw [hfu _ h, zero_mul]
        · rw [hgv _ h, mul_zero]
      rcases mul_eq_zero.mp hz with h | h
      · exact hfx (by rw [← hx, hr, h, eval_zero])
      · exact hgo (by rw [← hp, hs, h, eval_zero])
    refine ⟨⟨1, Set.mem_univ _⟩, fun U V hU hV cover disj => ?_⟩
    by_cases h : (1 : F.obj L) ∈ V
    · right
      apply side V U hV hU (by rw [Set.union_comm]; exact cover)
      intro h'
      have he : (1 : F.obj L) ∈ Set.univ ∩ U ∩ V := ⟨⟨Set.mem_univ _, h'⟩, h⟩
      exact Set.notMem_empty _ (disj ▸ he)
    · exact Or.inl (side U V hU hV cover h)
  · intro L _ _ _ U hn _ _ hu
    let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
    let e₁ := SL2.points K L
    have h1 : (U.map (e₁.toMonoidHom.comp (MonoidHom.fst _ _))) = ⊥ := by
      apply SL2.trivial_radical
      · exact hn.map _ (e₁.surjective.comp Prod.fst_surjective)
      · rintro _ ⟨u, huU, rfl⟩
        obtain ⟨n, hn'⟩ := hu u huU
        exact ⟨n, by rw [← map_pow, hn', map_one]⟩
    have h2 : (U.map (e₁.toMonoidHom.comp (MonoidHom.snd _ _))) = ⊥ := by
      apply SL2.trivial_radical
      · exact hn.map _ (e₁.surjective.comp Prod.snd_surjective)
      · rintro _ ⟨u, huU, rfl⟩
        obtain ⟨n, hn'⟩ := hu u huU
        exact ⟨n, by rw [← map_pow, hn', map_one]⟩
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro u huU
    have hf : e₁ u.1 = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp h1 (e₁ u.1) ⟨u, huU, rfl⟩
    have hs : e₁ u.2 = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp h2 (e₁ u.2) ⟨u, huU, rfl⟩
    exact Prod.ext (e₁.injective (hf.trans (map_one e₁).symm))
      (e₁.injective (hs.trans (map_one e₁).symm))

attribute [local instance] finite_type_S2

theorem theoremA_S2 [CharP K 2] :
    (S2 K).EvaluationAndSymbols (reductiveS2 K).smooth :=
  (reductiveS2 K).evaluation_and_symbols

end
end CharTwo.Coupled
