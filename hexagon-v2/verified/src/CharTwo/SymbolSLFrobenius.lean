import CharTwo.SymbolSLCohomology

/-!
# A nontrivial naturality test

The K-morphism squaring the matrix entries fixes scalars in the
coordinate algebra. On the Tate algebra it squares the two variables.
The symbol comparison therefore forces its pullback on self-Ext to
vanish in every positive degree.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol Local Local.Pairs
variable (K : Type) [Field K] [CharP K 2]

def squareEntries (R : Type) [CommRing R] [Algebra K R] : R →+* R where
  toFun x := x^2
  map_zero' := zero_pow (by decide)
  map_one' := one_pow _
  map_add' := AffineGroup.add_sq K
  map_mul' _ _ := mul_pow _ _ _

def squareMap : (matrices K).Hom (matrices K) where
  app R _ _ := Matrix.SpecialLinearGroup.map (squareEntries K R)
  natural := by
    intro R S _ _ _ _ f x
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact map_pow f ((show Mat R from x) i j) 2

def φ : (group K).Hom (group K) := (coordinates K).induced (coordinates K) (squareMap K)

theorem square_point {R : Type} [CommRing R] [Algebra K R] (x : (group K).Point R) (i j : Fin 2) :
    points K R ((φ K).point x) i j = (points K R x i j)^2 :=
  congrArg (fun y : Mat R => y i j)
    ((coordinates K).induced_point (coordinates K) (squareMap K) x)

theorem pull_entry (i j : Fin 2) : (φ K).pull (entry K i j) = entry K i j ^ 2 :=
  square_point K (group K).generic i j

theorem pull_bc (p : P K) : (φ K).pull (bc K p) = bc K (double (Fin 2) K p) := by
  have e : (φ K).pull.comp (bc K) = (bc K).comp (double (Fin 2) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,bc_X,double_X,map_pow,bc_X]
    fin_cases i
    · exact pull_entry K 0 1
    · exact pull_entry K 1 0
  exact DFunLike.congr_fun e p

theorem pull_tate (p : P K) : (φ K).pullT (tate K p) = tate K (double (Fin 2) K p) := by
  rw [tate_apply,tate_apply]
  change mapTate (φ K).pull.toRingHom (φ K).inv _ = _
  rw [mapTate_cls]
  exact congrArg (cls _) (Subtype.ext (pull_bc K p))

theorem pull_graded_X (i : Fin 2) : (φ K).pullGrT (graded K (X i)) = 0 := by
  have hx := tate_raises K (homogeneous_origin (isHomogeneous_X K i))
  rw [graded_homogeneous K (isHomogeneous_X K i),(φ K).pullGrT_term hx,term_eq_zero_iff,
    pull_tate,double_X,map_pow,pow_two]
  exact Symbol.mul_mem (W := (group K).F) hx hx

theorem pull_ext_X (i : Fin 2) : (φ K).pullExt (cohomology K (X i)) = 0 := by
  let e := (reductive K).maps
  have he := ((reductive K).rational_natural (reductive K) (φ K) e e).squares.symbol (graded K (X i))
  rw [pull_graded_X,map_zero] at he
  exact he.symm

omit [CharP K 2] in
private theorem read_constant {R : Type} [CommRing R] [Algebra K R] (f : P K →ₐ[K] R)
    (hf : ∀ i, f (X i) = 0) (p : P K) :
    f p = algebraMap K R (constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [constantCoeff_C,C_eq_algebraMap,AlgHom.commutes]
  | add p q hp hq => rw [map_add,hp,hq,map_add,map_add]
  | mul_X p i _ =>
    rw [map_mul,hf,mul_zero,map_mul,constantCoeff_X,mul_zero,map_zero]

theorem pull_ext (p : P K) :
    (φ K).pullExt (cohomology K p) = algebraMap K (group K).FirstExt (constantCoeff p) :=
  read_constant K ((φ K).pullExt.comp (cohomology K).toAlgHom) (pull_ext_X K) p

theorem pull_positive {q : ℕ} (hq : 0 < q)
    {x : (group K).FirstExt} (hx : x ∈ (group K).FirstExtq q) : (φ K).pullExt x = 0 := by
  obtain ⟨p,rfl⟩ := (cohomology K).surjective x
  have hp := homogeneous_origin ((cohomology_degree K q p).mp hx)
  have hp' : p ∈ O K ^ 1 := Ideal.pow_le_pow_right hq hp
  rw [pow_one] at hp'
  rw [pull_ext,show constantCoeff p = 0 from hp',map_zero]

end
end CharTwo.SL2
