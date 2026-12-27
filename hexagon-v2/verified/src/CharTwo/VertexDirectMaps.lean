import CharTwo.VertexExtComplex
import CharTwo.CanonicalAction
import CharTwo.VertexGradedAssemble

/-!
# Homogeneous maps from the quotients by powers of the irrelevant ideal

The cochains are actual R-linear maps into the coinduced injective
resolution. The degree condition tests the image of every homogeneous
element in the quotient. Evaluation at one identifies these maps with
homogeneous vectors killed by a specified power of the ideal.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (U : IndexedAlgebra K R ℤ)

abbrev Source (m : ℕ) := R ⧸ (irrelevant U)^m

abbrev quotient (m : ℕ) : R →ₐ[K] Source U m := Ideal.Quotient.mkₐ K _

def grading (m : ℕ) : IndexedAlgebra K (Source U m) ℤ where
  space i := (U.space i).map (quotient U m).toLinearMap
  one := ⟨1,U.one,map_one (quotient U m)⟩
  mul := by
    rintro i j _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,U.mul ha hb,map_mul (quotient U m) a b⟩

abbrev Maps (m n : ℕ) := Source U m →ₗ[R] I K R n

def maps (m n : ℕ) (j : ℤ) : Submodule K (Maps U m n) where
  carrier := {z | ∀ (i : ℤ) (a : Source U m), a ∈ (grading U m).space i →
    z a ∈ homogeneous U n (i+j)}
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' := fun hx hy i a ha => Submodule.add_mem _ (hx i a ha) (hy i a ha)
  smul_mem' := fun c _ hx i a ha => Submodule.smul_mem _ c (hx i a ha)

variable {U} {m n : ℕ} {j : ℤ}

theorem apply_quotient (z : Maps U m n) (a : R) :
    z (quotient U m a) = a • z 1 := by
  change z (algebraMap R (Source U m) a) = _
  rw [Algebra.algebraMap_eq_smul_one,map_smul]

theorem maps_ext {z w : Maps U m n} (h : z 1 = w 1) : z = w := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ x
  exact (apply_quotient z a).trans ((congrArg (a • ·) h).trans (apply_quotient w a).symm)

theorem mem_maps (z : Maps U m n) :
    z ∈ maps U m n j ↔ z 1 ∈ homogeneous U n j := by
  constructor
  · intro hz
    simpa only [zero_add] using hz 0 1 (grading U m).one
  intro hz i x hx
  obtain ⟨a,ha,rfl⟩ := hx
  rw [AlgHom.toLinearMap_apply,apply_quotient]
  exact homogeneous_smul U ha hz

theorem killed (z : Maps U m n) (a : R) (ha : a ∈ (irrelevant U)^m) : a • z 1 = 0 := by
  have e : quotient U m a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  rw [← apply_quotient,e,map_zero]

def fromValue (x : I K R n) (hx : ∀ a ∈ (irrelevant U)^m, a • x = 0) : Maps U m n :=
  ((irrelevant U)^m).liftQ (LinearMap.toSpanSingleton R (I K R n) x) (fun a ha => hx a ha)

theorem fromValue_apply (x : I K R n) (hx : ∀ a ∈ (irrelevant U)^m, a • x = 0) (a : R) :
    fromValue x hx (quotient U m a) = a • x := rfl

@[simp] theorem fromValue_one (x : I K R n) (hx : ∀ a ∈ (irrelevant U)^m, a • x = 0) :
    fromValue x hx 1 = x := by
  simpa only [map_one,one_smul] using fromValue_apply x hx 1

theorem value_bijective (U : IndexedAlgebra K R ℤ) (m n : ℕ) (j : ℤ) :
    Function.Bijective (fun z : maps U m n j =>
      (⟨z.val 1,(mem_maps _).mp z.property,killed z.val⟩ :
        {x : I K R n // x ∈ homogeneous U n j ∧ ∀ a ∈ (irrelevant U)^m, a • x = 0})) := by
  refine ⟨fun _ _ he => Subtype.ext (maps_ext (congrArg Subtype.val he)),?_⟩
  rintro ⟨x,hx,hk⟩
  refine ⟨⟨fromValue x hk,(mem_maps _).mpr ?_⟩,Subtype.ext (fromValue_one x hk)⟩
  rwa [fromValue_one]

/-- Hom differential, postcomposition by the resolution differential. -/
def d (U : IndexedAlgebra K R ℤ) (m n : ℕ) : Maps U m n →ₗ[K] Maps U m (n+1) :=
  (homD K R (Source U m) n).restrictScalars K

theorem d_apply (z : Maps U m n) (a : Source U m) :
    d U m n z a = differential K R n (z a) := rfl

theorem d_mem {z : Maps U m n} (hz : z ∈ maps U m n j) :
    d U m n z ∈ maps U m (n+1) j :=
  (mem_maps _).mpr (homogeneous_d U ((mem_maps _).mp hz))

theorem d_d [CharP K 2] (z : Maps U m n) :
    d U m (n+1) (d U m n z) = 0 := LinearMap.ext fun a => square K R n (z a)

end
end CharTwo.Canonical.Direct
