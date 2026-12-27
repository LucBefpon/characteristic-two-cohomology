import PhaseTwo.RepDComposeBase
import CharTwo.VertexSchemeUnipotent

/-!
# A uniform exponent for a finite central kernel

The exponent of the finite group of geometric points kills the reduced
part. In the Laurent coordinates of a containing torus, one additional
power of the characteristic kills the nilpotent part.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

variable [IsAlgClosed K] [CharP K 2]
open CharTwo.ExtensionA204.IntegrationDischarge

theorem nil_units_exponent [Algebra.FiniteType K R] :
    ∃ k : ℕ, ∀ u : Rˣ, (∀ f : R →ₐ[K] K, f u = 1) → u^(2^k : ℕ) = 1 := by
  let I := (⊥ : Ideal R).radical
  let := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := ⊥) le_rfl
    (IsNoetherian.noetherian _)
  refine ⟨k,fun u hu => ?_⟩
  have hm : (u : R) - 1 ∈ I := by
    apply (Vertex.vanishes_iff_radical K ⊥ _).mp
    intro f _
    rw [map_sub,map_one,hu,sub_self]
  have hz : ((u : R) - 1) ^ k = 0 := hk (Ideal.pow_mem_pow hm k)
  have he := pow_eq_zero_of_le (Nat.lt_two_pow_self (n := k)).le hz
  rw [Representation.ring_diff_power (Vertex.twice (K := K))] at he
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_one]
  exact add_right_cancel (he.trans (Vertex.twice (K := K) (1 : R)).symm)

theorem torus_exponent [Algebra.FiniteType K R] {r : ℕ} (T : L.Torus r) :
    ∃ k : ℕ, ∀ z ∈ (T.splitMap.hom R).range,
      (∀ f : R →ₐ[K] K, Point.extend f z = 1) → z^(2^k : ℕ) = 1 := by
  obtain ⟨k,hk⟩ := nil_units_exponent (K := K) (R := R)
  refine ⟨k,?_⟩
  rintro _ ⟨t,rfl⟩ h
  have ht : t^(2^k : ℕ) = 1 := by
    funext i
    rw [Pi.pow_apply]
    apply hk
    intro f
    have he := h f
    rw [T.splitMap.natural] at he
    have h' := T.splitMap_closed.1 K (he.trans (map_one _).symm)
    exact congrArg Units.val (congrFun h' i)
  rw [← map_pow,ht,map_one]

variable [Algebra.FiniteType K B]

theorem kernel_exponent (redL : L.Reductive) (hπ : CentralIsogeny π) :
    ∃ n : ℕ, 0 < n ∧ ∀ (R : Type) [CommRing R] [Algebra K R]
      (x : L.Point R), π.point x = 1 → x ^ n = 1 := by
  obtain ⟨F⟩ := flag_existence K L redL
  let M := isoKernel π
  let z := kernelPoint π M (AlgHom.id K M)
  let : Module.Finite K M := isoKernel_finite hπ.finite
  let C := (π.point (R := K)).ker
  let : Finite C := hπ.ker_finite
  let n := Nat.card C
  have hn : 0 < n := Nat.card_pos
  obtain ⟨k,hk⟩ := torus_exponent (R := M) F.T
  have hz : z.val ∈ (F.T.splitMap.hom M).range :=
    centralizer_torus redL F.maximal
      (fun _ => (Subgroup.mem_center_iff.mp (hπ.central M z.val z.property) _).symm)
  have he : z.val ^ (n * 2^k : ℕ) = 1 := by
    rw [pow_mul]
    apply hk _ (Subgroup.pow_mem _ hz n)
    intro f
    rw [map_pow]
    have hc : Point.extend f z.val ∈ C := by
      change Point.extend f (π.point z.val) = 1
      rw [show π.point z.val = 1 from z.property,map_one]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_,hc⟩ : C)))
  refine ⟨n * 2^k,Nat.mul_pos hn (by positivity),?_⟩
  intro R _ _ x hx
  let f := (kernelPoint π R).symm ⟨x,hx⟩
  have hf : Point.extend f z.val = x :=
    congrArg Subtype.val ((kernelPoint π R).apply_symm_apply ⟨x,hx⟩)
  have h := congrArg (Point.extend f) he
  rwa [map_pow,hf,map_one] at h

end PhaseTwo.Rep
