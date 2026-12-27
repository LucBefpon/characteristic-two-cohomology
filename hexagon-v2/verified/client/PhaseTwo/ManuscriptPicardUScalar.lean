import PhaseTwo.ManuscriptPicardTranslateTrace
import PhaseTwo.GaloisProjectionTrace

/-!
# The reduced unipotent variety and scalar extension

The comparison is an isomorphism as soon as the extended coordinate
ring is reduced. This condition holds for finite Galois extensions by
the trace pairing, with no perfection hypothesis on the base field.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

open GaloisProjection

theorem galois_reduced (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsReduced A] : IsReduced (L ⊗[K] A) := by
  constructor
  intro t ht
  apply CharTwo.slice_ext
  intro μ
  obtain ⟨a,ha⟩ := slice_trace (M := A) μ
  rw [ha,map_zero]
  apply IsNilpotent.eq_zero
  obtain ⟨n,hn⟩ := (show IsNilpotent (up (K := K) L (CharTwo.slice (Algebra.trace K L) (a • t))) from by
    change IsNilpotent ((1:L) ⊗ₜ[K] CharTwo.slice (Algebra.trace K L) (a • t))
    rw [trace_vector,← mem_nilradical]
    refine Ideal.sum_mem _ fun σ _ => ?_
    rw [mem_nilradical,tensor_permute]
    rw [Algebra.smul_def]
    exact ((Commute.all (algebraMap L (L ⊗[K] A) a) t).isNilpotent_mul_left ht).map _)
  exact ⟨n,up_injective (K := K) L (by rw [map_pow,hn,map_zero])⟩

theorem On.extend {x : G.Point T} (h : On p x) (j : T →ₐ[K] R) :
    On p (Point.extend j x) := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨j.comp g,rfl⟩

theorem On.reflect {x : G.Point T} {j : T →ₐ[K] R} (hj : Function.Injective j)
    (h : On p (Point.extend j x)) : On p x := by
  apply (on_iff p x).mpr
  intro a ha
  exact hj ((show j (x.eval a) = 0 from (on_iff p _).mp h ha).trans (map_zero _).symm)

theorem On.restrictField [Algebra L T] [IsScalarTower K L T] {x : (G.extendField L).Point T}
    (h : On p x) : On p (G.restrictPoint L T x) := by
  apply (on_iff p _).mpr
  intro a ha
  change x.eval ((1:L) ⊗ₜ[K] a) = 0
  apply (on_iff p _).mp h
  intro E _ _ y hy
  let : Algebra K E := Algebra.compHom E (algebraMap K L)
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ha E (G.restrictPoint L E y)
  obtain ⟨n,hn⟩ := hy
  exact ⟨n,by rw [← map_pow,hn,map_one]⟩

def geometric (p : ℕ) (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    (G.extendField L).Point (L ⊗[K] Coord p G) :=
  (G.restrictPoint L _).symm (point (up L))

theorem geometric_extend [Algebra L T] [IsScalarTower K L T] (g : Coord p G →ₐ[K] T) :
    Point.extend (Scalar.extend L g) (geometric p G L) = (G.restrictPoint L T).symm (point g) := by
  apply (G.restrictPoint L T).injective
  rw [G.restrictPoint_natural,geometric,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  apply Point.ext
  apply AlgHom.ext
  intro a
  exact Scalar.extend_one L g (restrict p G a)

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]

theorem geometric_power (L : Type) [Field L] [Algebra K L] :
    Power p (geometric p G L) := by
  obtain ⟨n,hn⟩ := point_power (G := G) (p := p) (up L)
  exact ⟨n,by rw [geometric,← map_pow,hn,map_one]⟩

variable [IsReduced (L ⊗[K] Coord p G)]

theorem scalar_points [Algebra L T] [IsScalarTower K L T] (x : (G.extendField L).Point T) :
    On p x ↔ On p (G.restrictPoint L T x) := by
  refine ⟨On.restrictField,?_⟩
  rintro ⟨g,hg⟩
  have h := ((geometric_power (p := p) (G := G) L).on).extend (Scalar.extend L g)
  rwa [geometric_extend,hg,MulEquiv.symm_apply_apply] at h

/-- The natural pullback on the extended reduced variety. -/
def rise (p : ℕ) (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    L ⊗[K] Coord p G →ₐ[L] Coord p (G.extendField L) :=
  Scalar.extend L (toPoint ((show On p (point (AlgHom.id L (Coord p (G.extendField L))))
    from ⟨_,rfl⟩).restrictField))

omit [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] in
theorem toPoint_eval {x : G.Point T} (h : On p x) (a : A) :
    toPoint h (restrict p G a) = x.eval a := congrArg (fun z => z.eval a) (point_toPoint h)

omit [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [IsReduced (L ⊗[K] Coord p G)] in
theorem rise_apply (a : A) :
    rise p G L ((1:L) ⊗ₜ[K] restrict p G a) =
      restrict p (G.extendField L) ((1:L) ⊗ₜ[K] a) := by
  rw [rise,Scalar.extend_one,toPoint_eval,G.restrictPoint_eval]
  rfl

def scalarEquiv : L ⊗[K] Coord p G ≃ₐ[L] Coord p (G.extendField L) :=
  let q := toPoint ((geometric_power (p := p) (G := G) L).on)
  AlgEquiv.ofAlgHom (rise p G L) q (by
    apply AlgHom.ext
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective L (ideal p (G.extendField L)) z
    change rise p G L (q (restrict _ _ a)) = restrict _ _ a
    dsimp only [q]
    rw [toPoint_eval]
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
    | tmul c a =>
      rw [← Scalar.smul_one,map_smul,map_smul,map_smul,geometric,
        G.restrictPoint_symm_one,point_eval]
      exact congrArg (c • ·) (rise_apply (p := p) (G := G) (L := L) a)) (by
    apply Scalar.ext L
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) z
    change q (rise p G L ((1:L) ⊗ₜ[K] restrict p G a)) = _
    dsimp only [q]
    rw [rise_apply,toPoint_eval,geometric,G.restrictPoint_symm_one]
    rfl)

end PhaseTwo.ManuscriptPicard.Unipotent
