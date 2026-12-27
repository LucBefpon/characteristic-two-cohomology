import PhaseTwo.NormalizeRestrict
import PhaseTwo.DefectGood

/-!
# Lifting normal tests from the moving Levi to the ambient normalization

A normal test may be supported on any smaller orbit. The normalization
of the full Levi involution variety first maps to the ambient normalized
closure. The companion deformation handles the second restriction.
-/
namespace PhaseTwo.Normalize
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B S R : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {i : B →ₐ[K] S}

open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Rep
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P}

open Polynomial
open _root_.PhaseTwo.DefectGood
open scoped TensorProduct

variable [Algebra.FiniteType K B] {L : AffineGroup K B} {FL : L.Flag}
    {dL : FL.Data} {z : L.Point K} {ι : L.Hom G}

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] [CharP K 2] [IsAlgClosed K] in
theorem involution_pull (ι : L.Hom G) (hz : z^2 = 1) (h : (ι.point z)^2 = 1) (a : G.Involutions) :
    involutionEval z hz (ι.pullI a) = involutionEval (ι.point z) h a := by
  obtain ⟨b,rfl⟩ := Inversion.restrict_surjective G.σ a
  rfl

theorem group_zero (red : G.Reductive) {x : Null G} {b : G.Involutions}
    (hb : b ∈ groupIdeal red x) {n : G.Point K} (hn : n^2 = 1)
    (hc : IsConj (expPoint red x).val n) : involutionEval n hn b = 0 := by
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  rw [ideal_is_kernel,orbitKernel_mem] at hb
  rw [involutionEval_translate red.smooth (expPoint red x).property hn g hg]
  exact hb g⁻¹

theorem levi_zero (red : G.Reductive) (redL : L.Reductive) (hd : Negative dL)
    (hz : FL.Implements z dL.w₀.toLinearMap) (hi : z⁻¹ = z)
    {x : Null G} (hc : IsConj (expPoint red x).val (ι.point z))
    {b : G.Involutions} (hb : b ∈ groupIdeal red x) : ι.pullI b = 0 := by
  have hz' : z^2 = 1 := by rw [sq]; exact inv_eq_iff_mul_eq_one.mp hi
  by_contra h
  obtain ⟨g,hg⟩ := longest_translates redL hd hz hi hz' (IsConj.refl z) _ h
  let k := g⁻¹ * z * (g⁻¹)⁻¹
  have hk : k^2 = 1 := by
    dsimp only [k]
    rw [inv_inv,← conjugate_at,← map_pow,hz',map_one]
  have hj : (ι.point k)^2 = 1 := by rw [← map_pow,hk,map_one]
  have hck : IsConj (ι.point z) (ι.point k) := by
    refine isConj_iff.mpr ⟨ι.point g⁻¹,?_⟩
    dsimp only [k]
    rw [map_mul,map_mul,map_inv ι.point g⁻¹]
  have he := group_zero red hb hj (hc.trans hck)
  rw [← involution_pull ι hk hj,involutionEval_translate redL.smooth hz' hk g⁻¹ rfl,inv_inv] at he
  exact hg he

theorem levi_model (red : G.Reductive) (redL : L.Reductive) (hd : Negative dL)
    (hz : FL.Implements z dL.w₀.toLinearMap) (hi : z⁻¹ = z)
    {x : Null G} (hc : IsConj (expPoint red x).val (ι.point z))
    {Y : L.AlgebraAction S} {j : L.Involutions →ₐ[K] S}
    (h : Normalizes (L.involutionAction redL.smooth) Y j) :
    ∃ f : orbit_normal red x →ₐ[K] S,
      f.comp ((group_inclusion red x).comp (groupRes red x)) = j.comp ι.pullI := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := h.target
  let := h.normal
  let p : GroupCoord red x →ₐ[K] L.Involutions :=
    Ideal.Quotient.liftₐ _ ι.pullI fun _ hb => levi_zero red redL hd hz hi hc hb
  have hp (b) : p (groupRes red x b) = ι.pullI b := rfl
  have hz' : z ^ 2 = 1 := by rw [sq]; exact inv_eq_iff_mul_eq_one.mp hi
  have hj : (ι.point z)^2 = 1 := by rw [← map_pow,hz',map_one]
  obtain ⟨k,hk⟩ := isConj_iff.mp hc
  have htr : ∀ b, b ≠ 0 → ∃ g, (j.comp p) ((groupAction red x).act g b) ≠ 0 := by
    intro c hb
    obtain ⟨b,rfl⟩ := (group_model red x).onto c
    by_contra! hzero
    apply hb
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change b ∈ groupIdeal red x
    rw [ideal_is_kernel,orbitKernel_mem]
    intro g
    have he := hzero (k*g)
    rw [Equivariant.on_act (group_model red x).equiv,AlgHom.comp_apply,hp,
      map_eq_zero_iff _ h.injective] at he
    have ht := involution_pull ι hz' hj ((G.involutionAction red.smooth).act (k*g) b)
    rw [he,map_zero,involutionEval_translate red.smooth (expPoint red x).property hj k hk,
      AlgHom.comp_apply,← AlgHom.comp_apply ((G.involutionAction red.smooth).act k⁻¹),
      ← act_mul,inv_mul_cancel_left] at ht
    exact ht.symm
  obtain ⟨f,hf⟩ := trans_lift (group_normalization red x) (j.comp p) htr
  exact ⟨f,by rw [← AlgHom.comp_assoc,hf]; rfl⟩

def to_normal (red : G.Reductive) (x : Null G) : A →ₐ[K] orbit_normal red x :=
  ((group_inclusion red x).comp (groupRes red x)).comp (Inversion.restrict G.σ)

theorem levi_tests [IsDomain R] [IsIntegrallyClosed R] (red : G.Reductive) (redL : L.Reductive)
    (hd : Negative dL) (hz : FL.Implements z dL.w₀.toLinearMap) (hi : z⁻¹ = z)
    {x : Null G} (hc : IsConj (expPoint red x).val (ι.point z)) (p : L.Point R) (hp : p ^ 2 = 1) :
    ∃ f : orbit_normal red x →ₐ[K] R, f.comp (to_normal red x) = (ι.point p).eval := by
  obtain ⟨S,_,_,Y,j,h,_⟩ := involution_normalization redL
  obtain ⟨q,hq⟩ := all_tests redL hd h (L.involutionPoints.symm ⟨p,hp⟩)
  obtain ⟨f,hf⟩ := levi_model red redL hd hz hi hc h
  refine ⟨q.comp f,?_⟩
  rw [to_normal,AlgHom.comp_assoc,← AlgHom.comp_assoc f,hf,← AlgHom.comp_assoc q,
    ← AlgHom.comp_assoc q,hq]
  rfl

end
end PhaseTwo.Normalize
