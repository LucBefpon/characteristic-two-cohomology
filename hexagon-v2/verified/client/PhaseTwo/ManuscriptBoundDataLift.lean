import PhaseTwo.ManuscriptBoundDataField

/-! # Corollary 10.3, lifting jets in a connected subgroup -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

namespace BorelLift
open CharTwo.Symbol.Jets

variable [IsAlgClosed K] {B : Subgroup (G.Point K)} {n : ℕ}
  {L : Type} [Field L] [Algebra K L] {q : ℕ → A →ₗ[K] K}
  (l : ℕ) [Fact l.Prime] [CharP K l]
include l

/- Translate to the generic point, lift and translate back as in
SymbolSubgroupLift and SymbolSubgroupSmooth. -/
theorem lift_generic [hI : (vanishIdeal (B : Set (G.Point K))).IsPrime]
    (hn : 0 < n) {x : G.Point (Trunc L n)} (hx : InSubgroup B x)
    (he : ∀ a, origin K L hn (x.eval a) = 0 ↔ a ∈ vanishIdeal (B : Set (G.Point K))) :
    ∃ y : G.Point (Trunc L (n+1)), InSubgroup B y ∧ Point.extend (truncate K n) y = x := by
  let I := vanishIdeal (B : Set (G.Point K))
  let q := Ideal.Quotient.mkₐ K I
  let R := A ⧸ I
  let f : R →ₐ[K] Trunc L n := Ideal.Quotient.liftₐ I x.eval hx
  have hi : Function.Injective ((origin K L hn).comp f) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro r hr
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I r
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he a).mp hr)
  obtain ⟨g,hg⟩ := Jets.extend_generic hn f hi
  obtain ⟨w,hw⟩ := field_lift l (fun c : K => IsAlgClosed.exists_pow_nat_eq c
      (Fact.out : l.Prime).pos) (truncate_surjective (K := K) n) (truncate_kernel hn) g
  let j := (IsScalarTower.toAlgHom K R (FractionRing R)).comp q
  refine ⟨⟨w.comp j⟩,?_,?_⟩
  · intro a ha
    have hh : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    change w (algebraMap R (FractionRing R) (q a)) = 0
    rw [hh,map_zero,map_zero]
  · apply Point.ext
    apply AlgHom.ext
    intro a
    exact (DFunLike.congr_fun hw (j a)).trans (hg (q a))

theorem lift_at_one [hI : (vanishIdeal (B : Set (G.Point K))).IsPrime]
    (hn : 0 < n) (η : G.Point L)
    (hη : ∀ a, η.eval a = 0 ↔ a ∈ vanishIdeal (B : Set (G.Point K)))
    {x : G.Point (Trunc L n)} (hx : InSubgroup B x)
    (he : Point.extend (origin K L hn) x = 1) :
    ∃ y : G.Point (Trunc L (n+1)), InSubgroup B y ∧ Point.extend (truncate K n) y = x := by
  have hu : InSubgroup B η := fun a => (hη a).mpr
  let z (m : ℕ) := Point.extend (constant K L m) η
  have h₁ : Point.extend (origin K L hn) (z n * x) = η := by
    rw [map_mul,he,mul_one]
    exact Point.ext (AlgHom.ext fun _ => origin_constant _ hn _)
  have h₂ : Point.extend (truncate K n) (z (n+1)) = z n := rfl
  obtain ⟨y,hy,hy'⟩ := lift_generic l hn ((hu.extend (constant K L n)).mul hx) (fun a => by
    change (Point.extend (origin K L hn) (z n*x)).eval a = 0 ↔ _
    rw [h₁,hη])
  refine ⟨(z (n+1))⁻¹*y,(hu.extend (constant K L _)).inv.mul hy,?_⟩
  rw [map_mul,map_inv,h₂,hy']
  exact inv_mul_cancel_left _ _

variable [Algebra.FiniteType K A]

theorem subgroup_lift (h : SubgroupJet B n q) (hc : G.Connected (B : Set (G.Point K))) (hn : 0 < n) :
    ∃ p : ℕ → A →ₗ[K] K, SubgroupJet B (n+1) p ∧ ∀ i, i < n → p i = q i := by
  let _ := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (B : Set (G.Point K))
  let _ : I.IsPrime := hc.prime
  let R := A ⧸ I
  let L := FractionRing R
  let η : G.Point L := ⟨(IsScalarTower.toAlgHom K R L).comp (Ideal.Quotient.mkₐ K I)⟩
  have hη (a : A) : η.eval a = 0 ↔ a ∈ I := by
    change algebraMap R L (Ideal.Quotient.mk I a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective R L),Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨y,hy,he⟩ := lift_at_one l hn η hη (h.atField_in L) (h.atField_center L hn)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  have hs (c : K) : u (algebraMap K L c) = c := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hu,smul_eq_mul,mul_one]
  let p (i : ℕ) := u.comp ((read K L (n+1) i).comp y.eval.toLinearMap)
  have lower (i : ℕ) (hi : i < n) (a : A) :
      read K L (n+1) i (y.eval a) = algebraMap K L (q i a) := by
    rw [← read_truncate hi,← Point.extend_eval,he,h.read_atField L i hi]
  have hp (i : ℕ) (hi : i < n) : p i = q i := by
    apply LinearMap.ext
    intro a
    change u (read K L (n+1) i (y.eval a)) = q i a
    rw [lower i hi,hs]
  refine ⟨p,⟨fun a => by rw [hp 0 hn,h.zero],?_,?_,?_⟩,hp⟩
  · intro i hi
    change u (read K L (n+1) i (y.eval 1)) = _
    rw [map_one,read_one hi]
    split
    · exact hu
    · exact map_zero _
  · intro i hi a b
    change u (read K L (n+1) i (y.eval (a*b))) = _
    rw [map_mul,read_mul hi,map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_antidiagonal.mp hj
    rcases (show j.1 < n ∨ j.2 < n by omega) with h₁|h₂
    · rw [lower _ h₁,← Algebra.smul_def,map_smul,smul_eq_mul,hp _ h₁]
      rfl
    · rw [lower _ h₂,mul_comm _ (algebraMap K L _),← Algebra.smul_def,map_smul,
        smul_eq_mul,hp _ h₂,mul_comm]
      rfl
  · intro i _ a ha
    change u (read K L (n+1) i (y.eval a)) = 0
    rw [hy _ ha,map_zero,map_zero]

end BorelLift

end
end PhaseTwo.ManuscriptBound
