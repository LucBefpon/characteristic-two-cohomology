import EveCartierVolume

/-!
# Values on the original localization sheaf

Use the field-change square for JointEight.marked and clear a square
denominator in the coordinate ring. The statement works on every open
and in any presentation of the fraction field.
-/
noncomputable section
namespace EveCartier
open TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge FrobBridge.Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen CharTwo.AffineGroup.Flag
open PhaseTwo.ManuscriptEmbedding JointEight
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 180000

variable {K R A E : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {S T : R →+ R} {H : Further X}
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {D : E →+ E}

/-- Rational value of a section of the given open spectrum. -/
abbrev value (K E : Type) [Field K] [Algebra K R] [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] {U : Set R} (W : Opens (zariski U))
    (s : (openSpec K (zariski U)).obj W) (x : W) : E :=
  (openCompare K E (U := U) W s).val x

private theorem source_scalar (m : SourceAndTargets red d X j S H)
    (he : Extension T D) {b : K} (ht : ∀ r, T r = b • S r)
    (W : Opens (zariski (charts j))) (s : Sec (openRings K E (charts j)) W) (x : W) :
    D (s.val x) = algebraMap K E b * ((onSource m E).app W s).val x := by
  let := m.choose
  let U := charts j
  let ψ := onSource m E
  let i : W ≤ ⊤ := le_top
  let k := (restrict i).comp (openCoord K E U)
  have hc (r : R) : ψ.app W (k r) = k (S r) := by
    change ψ.app W (restrict i (openCoord K E U r)) = restrict i (openCoord K E U (S r))
    rw [← ψ.natural,onSource_coords]
  obtain ⟨a,t,ht₀,ha⟩ := Jacobson.clear_square R (s.val x)
  have sq : k t ^ (2^1) * s = k a := by
    let := (zariski U).isOpenEmbedding'.preirreducibleSpace
    apply sec_ext
    intro y
    change algebraMap R E t ^ 2 * s.val y = algebraMap R E a
    rw [constant_field s y x,←map_pow,mul_comm,ha]
  have h := hc a
  rw [←sq,ψ.linear] at h
  have hv : algebraMap R E t * (ψ.app W s).val x = algebraMap R E (S a) :=
    congrArg (fun u => u.val x) h
  apply mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr ht₀)
  rw [he.clear ha,ht,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply K R E,
    mul_left_comm (algebraMap R E t),hv]

theorem marked_scalar (m : SourceAndTargets red d X j S H)
    (he : Extension T D) {b : K} (ht : ∀ r, T r = b • S r)
    (W : Opens (zariski (charts j))) (s : (openSpec K (zariski (charts j))).obj W) (x : W) :
    D (value K E W s x) = algebraMap K E b * value K E W (sectionsOf (marked m) W s) x := by
  have a := (along_iff _ _ _).mp (marked_along E m) W s
  change openCompare K E (U := charts j) W (sectionsOf (marked m) W s) =
    (onSource m E).app W (openCompare K E (U := charts j) W s) at a
  unfold value
  rw [a]
  exact source_scalar m he ht W _ x

/-- This is the actual map of JointEight, with no scalar if C z = 1. -/
theorem marked_section {z : R} (m : SourceAndTargets red d X j (sectionMap T z) H)
    (he : Extension T D) (W : Opens (zariski (charts j)))
    (s : (openSpec K (zariski (charts j))).obj W) (x : W) :
    D (algebraMap R E z * value K E W s x) = value K E W (sectionsOf (marked m) W s) x := by
  have h := marked_scalar m (he.sectionMap z) (b := 1) (fun a => (one_smul K _).symm) W s x
  rw [map_one,one_mul] at h
  exact h

section Dense
variable [IsAlgClosed K] {p : d.RootGroups} {u : Untwist K G.T →ₐ[K] A}
    {C V : Untwist K G.T →+ Untwist K G.T} {v z : Untwist K G.T}
    [Algebra (Untwist K G.T) E] [IsScalarTower K (Untwist K G.T) E]
    [IsFractionRing (Untwist K G.T) E]

/-- The literal highest product works at any dense mark. Its value at
one is exactly the scalar in the all-open equality. -/
theorem marked_product (f : Frame p (G.tateUntwist red.smooth) u C v z)
    (q : d.RootGroups) (hn : q.n^2 = 1) (i : d.Λ) (hi : i.val + i.val = d.rootSum)
    (m : SourceAndTargets red d (G.tateUntwist red.smooth) (tateRoot red hn) (sectionMap C z)
      (splittingOnly (G.tateUntwist red.smooth)))
    (hV : PhaseTwo.Trace.Generator V) (he : Extension V D) :
    ∃ b : K, b ≠ 0 ∧ V (product red q i) = algebraMap K (Untwist K G.T) b ∧
      ∀ (W : Opens (zariski (charts (tateRoot red hn))))
        (s : (openSpec K (zariski (charts (tateRoot red hn)))).obj W) (x : W),
      D (algebraMap (Untwist K G.T) E (product red q i) * value K E W s x) =
        algebraMap K E b * value K E W (sectionsOf (marked m) W s) x := by
  obtain ⟨b,hb,hu,h⟩ := normalize (red := red) f hV (product_scalar (red := red) f q i hi)
  exact ⟨b,hb,hu,marked_scalar m (he.sectionMap (product red q i)) (b := b) h⟩

end Dense
#print axioms marked_scalar
#print axioms marked_section
#print axioms marked_product
end EveCartier
end
