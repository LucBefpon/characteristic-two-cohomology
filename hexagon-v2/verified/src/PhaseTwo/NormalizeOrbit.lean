import PhaseTwo.NormalizeGeneric
import PhaseTwo.RepStationary

/-!
# The generic orbit of a test over a domain

Finite normalizer actions and conjugacy of involutory lifts give a
finite set of orbit ideals. This lets one choose the geometric orbit of
the generic value, with no field extension or rational conjugator.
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
    {X : G.AlgebraAction B} {Y : G.AlgebraAction S}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Rep
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbitKernel_translate (X : G.AlgebraAction B) (p : B →ₐ[K] R) (g : G.Point K) :
    orbitKernel X (p.comp (X.act g)) = orbitKernel X p := by
  ext b
  rw [orbitKernel_mem,orbitKernel_mem]
  constructor
  · intro h k
    have he := h (g⁻¹ * k)
    rwa [AlgHom.comp_apply,← AlgHom.comp_apply (X.act g),← act_mul,mul_inv_cancel_left] at he
  intro h k
  rw [AlgHom.comp_apply,← AlgHom.comp_apply (X.act g),← act_mul]
  exact h _

theorem ideal_is_kernel (red : G.Reductive) (x : Null G) :
    groupIdeal red x = orbitKernel (G.involutionAction red.smooth) (atE red x) := by
  ext b
  rw [orbitKernel_mem]
  change groupPull red x b = 0 ↔ _
  constructor
  · intro h g
    have he := congrArg g⁻¹.eval h
    rwa [groupPull,orbitAt_eval,inv_inv,map_zero] at he
  intro h
  apply G.separating_of_smooth red.smooth
  intro g
  rw [groupPull,orbitAt_eval,h,map_zero]

theorem ideal_conjugate (red : G.Reductive) {x y : Null G}
    (h : IsConj (expPoint red x).val (expPoint red y).val) :
    groupIdeal red x = groupIdeal red y := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have he : atE red y = (atE red x).comp ((G.involutionAction red.smooth).act g⁻¹) :=
    involutionEval_translate red.smooth (expPoint red x).property (expPoint red y).property g hg
  rw [ideal_is_kernel,ideal_is_kernel,he,orbitKernel_translate]

theorem ideal_rep (red : G.Reductive) (d : F.Data) (p : G.Involutions →ₐ[K] K) :
    ∃ (x : Null G) (w : F.P ≃ₗ[ℤ] F.P), F.Implements (expPoint red x).val w.toLinearMap ∧
      Omega d w = ∅ ∧ groupIdeal red x = orbitKernel (G.involutionAction red.smooth) p := by
  obtain ⟨u,hu⟩ := (expEquiv red).surjective (G.involutionPoints p)
  have he : atE red u = p := by
    change G.involutionPoints.symm (expEquiv red u) = _
    rw [hu,Equiv.symm_apply_apply]
  obtain ⟨g,_,w,hn,_,ho,_⟩ := exists_unobstructed red d u
  refine ⟨tr u g,w,hn,ho,?_⟩
  have hc : IsConj (expPoint red u).val (expPoint red (tr u g)).val :=
    isConj_iff.mpr ⟨g,(expPoint_equivariant red g u).symm⟩
  rw [← ideal_conjugate red hc,ideal_is_kernel,he]

theorem ideals_finite (red : G.Reductive) (d : F.Data) :
    (Set.range (fun y : G.Involutions →ₐ[K] K =>
      orbitKernel (G.involutionAction red.smooth) y)).Finite := by
  let I := Set.range (fun y : G.Involutions →ₐ[K] K =>
    orbitKernel (G.involutionAction red.smooth) y)
  have h (J : I) : ∃ (x : Null G) (w : F.P ≃ₗ[ℤ] F.P),
      F.Implements (expPoint red x).val w.toLinearMap ∧ groupIdeal red x = J.val := by
    obtain ⟨y,hy⟩ := J.property
    obtain ⟨x,w,hn,_,hx⟩ := ideal_rep red d y
    exact ⟨x,w,hn,hx.trans hy⟩
  choose x w hn hx using h
  let f : I → F.normalizerMaps := fun J => ⟨(w J).toLinearMap,_,hn J⟩
  let := F.normalizer_finite
  change Finite I
  apply Finite.of_injective f
  intro J D he
  have hw : w J = w D := LinearEquiv.ext fun a =>
    DFunLike.congr_fun (congrArg Subtype.val he) a
  apply Subtype.ext
  rw [← hx,← hx]
  have hj := hn J
  rw [hw] at hj
  have hi (y : Null G) : (expPoint red y).val⁻¹ = (expPoint red y).val :=
    inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (expPoint red y).property)
  exact ideal_conjugate red (conjugate_lifts red d hj (hn D) (hi _) (hi _))

theorem generic_orbit [IsDomain R] [IsIntegrallyClosed R] (red : G.Reductive) (d : F.Data)
    (p : G.Involutions →ₐ[K] R) :
    ∃ (x : Null G) (w : F.P ≃ₗ[ℤ] F.P), F.Implements (expPoint red x).val w.toLinearMap ∧
      Omega d w = ∅ ∧ ∃ q : orbit_normal red x →ₐ[K] R,
        q.comp ((group_inclusion red x).comp (groupRes red x)) = p := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨y,hy⟩ := generic_point _ p (ideals_finite red d)
  obtain ⟨x,w,hn,ho,hx⟩ := ideal_rep red d y
  rw [hy] at hx
  have hl : groupIdeal red x ≤ RingHom.ker p := hx.symm ▸ orbitKernel_le _ p
  let f : GroupCoord red x →ₐ[K] R := Ideal.Quotient.liftₐ _ p fun _ hb => hl hb
  have hf (b : G.Involutions) : f (groupRes red x b) = p b := rfl
  have hp : ∀ b, b ≠ 0 → ∃ g, f ((groupAction red x).act g b) ≠ 0 := by
    intro c hc
    obtain ⟨b,rfl⟩ := (group_model red x).onto c
    by_contra! he
    apply hc
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change b ∈ groupIdeal red x
    rw [hx,orbitKernel_mem]
    intro g
    rw [← hf,← Equivariant.on_act (group_model red x).equiv]
    exact he g
  obtain ⟨q,hq⟩ := trans_lift (group_normalization red x) f hp
  refine ⟨x,w,hn,ho,q,?_⟩
  rw [← AlgHom.comp_assoc,hq]
  rfl

end
end PhaseTwo.Normalize
