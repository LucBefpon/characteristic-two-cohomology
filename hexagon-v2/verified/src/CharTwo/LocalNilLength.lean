import CharTwo.LocalDegeneration
import Mathlib.RingTheory.FiniteLength

/-!
# Nilradical supported at one rational point

Reducedness at the other closed points forces the support of the
nilradical to be finite. We prove finite dimension over the field and
finite length over the original algebra, with no grading assumption.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K R M : Type} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

def fromQuotient (I : Ideal R) (h : I ≤ Module.annihilator R M) (x : M) :
    (R ⧸ I) →ₗ[R] M :=
  I.liftQ (LinearMap.toSpanSingleton R M x) fun _ ha =>
    LinearMap.mem_ker.mpr (Module.mem_annihilator.mp (h ha) x)

theorem fromQuotient_mk (I : Ideal R) (h : I ≤ Module.annihilator R M) (x : M) (r : R) :
    fromQuotient I h x (Ideal.Quotient.mk I r) = r • x := rfl

theorem finite_by_annihilator [Module.Finite R M] (I : Ideal R)
    (h : I ≤ Module.annihilator R M) [Module.Finite K (R ⧸ I)] : Module.Finite K M := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let f : (Fin n → R ⧸ I) →ₗ[R] M :=
    ∑ i, (fromQuotient I h (v i)).comp (LinearMap.proj i)
  apply Module.Finite.of_surjective (f.restrictScalars K)
  intro x
  have hx : x ∈ Submodule.span R (Set.range v) := by rw [hv]; exact Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
  refine ⟨fun i => Ideal.Quotient.mk I (c i),?_⟩
  change f _ = x
  simp only [f,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,fromQuotient_mk,hc]

theorem finite_length [Module.Finite K M] : IsFiniteLength R M :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨isNoetherian_of_tower K inferInstance,
    isArtinian_of_tower K inferInstance⟩

variable [IsAlgClosed K] [Algebra.FiniteType K R] (p : R →ₐ[K] K)

/-- If at most one geometric point lies over an ideal, the quotient
is finite-dimensional. This includes the unit ideal. -/
theorem finite_by_support (I : Ideal R)
    (h : ∀ q : R →ₐ[K] K, I ≤ RingHom.ker q → q = p) : Module.Finite K (R ⧸ I) := by
  have hint : Algebra.IsIntegral K (R ⧸ I) := by
    constructor
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I z
    let c := algebraMap K R (p a)
    have hr : a-c ∈ I.radical := by
      apply (Vertex.vanishes_iff_radical K I _).mp
      intro q hq
      rw [h q hq,map_sub,show p c = p a from p.commutes _,sub_self]
    obtain ⟨n,hn⟩ := hr
    have hz : (Ideal.Quotient.mkₐ K I) (a-c) ^ n = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
    have hi : IsIntegral K (Ideal.Quotient.mkₐ K I (a-c)) := by
      apply IsIntegral.of_pow (Nat.succ_pos n)
      rw [pow_succ,hz,zero_mul]
      exact isIntegral_zero
    rw [map_sub] at hi
    have hc : IsIntegral K (Ideal.Quotient.mkₐ K I c) := by
      rw [show c = _ from rfl,AlgHom.commutes]
      exact isIntegral_algebraMap
    simpa only [sub_add_cancel] using hi.add hc
  exact Algebra.IsIntegral.finite

theorem nil_finite (h : ∀ q : R →ₐ[K] K, q ≠ p → IsReduced (At q)) :
    Module.Finite K ↥(nilradical R) := by
  let := Algebra.FiniteType.isNoetherianRing K R
  let I := Module.annihilator R ↥(nilradical R)
  have hf : Module.Finite K (R ⧸ I) := by
    apply finite_by_support p
    intro q hq
    by_contra hn
    let := h q hn
    obtain ⟨b,hb,hb'⟩ := nil_annihilator (maximal q)
    apply hb
    apply hq
    exact Module.mem_annihilator.mpr (fun z => Subtype.ext (hb' _ (mem_nilradical.mp z.property)))
  exact finite_by_annihilator I le_rfl

theorem nil_length (h : ∀ q : R →ₐ[K] K, q ≠ p → IsReduced (At q)) :
    IsFiniteLength R ↥(nilradical R) := by
  let := nil_finite p h
  exact finite_length (K := K)

end
end CharTwo.Local
