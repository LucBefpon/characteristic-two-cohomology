import CharTwo.LocalLawExtension
import CharTwo.Finite

/-!
# Domain and dimension under the elementary residual operations

The input of rank induction is stated directly for the given square
law, without freeness, semisimplicity or a special choice of basis.
-/

namespace CharTwo.Local.Law
noncomputable section
set_option autoImplicit false
open MvPolynomial
variable {K W U V I J : Type} [Field K]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {P : Law K W I} {S : Law K U J} {n : ℕ}

def Domain (P : Law K W I) (n : ℕ) : Prop :=
  IsDomain P.D.H ∧ ringKrullDim P.D.H = ↑n

theorem Domain.of_equiv (h : P.Domain n) (e : S.D.H ≃ₐ[K] P.D.H) : S.Domain n := by
  let := h.1
  exact ⟨Function.Injective.isDomain e e.injective,e.toRingEquiv.ringKrullDim.trans h.2⟩

/-- A central line whose distinguished generator squares to itself. -/
def Toral (P : Law K W I) (z : W) : Prop :=
  ∀ c : K, ∀ x : W, P.sq (c • z + x) = c^2 • z + P.sq x

theorem toral_splitting {u : W →ₗ[K] U} (h : P.Scaled S u 1)
    (hs : Function.Surjective u) {z : W} (hn : z ≠ 0) (hz : P.Toral z)
    (hk : ∀ w, u w = 0 ↔ ∃ c : K, w = c • z) :
    ∃ e : (K × U) ≃ₗ[K] W, P.CentralToral S e := by
  obtain ⟨s,hsec⟩ := u.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hs' (y : U) : u (s y) = y := LinearMap.congr_fun hsec y
  have hu : u z = 0 := (hk z).mpr ⟨1,(one_smul K z).symm⟩
  let t : (K × U) →ₗ[K] W := ((LinearMap.id (R := K) (M := K)).smulRight z).coprod s
  have ht (c : K) (y : U) : t (c,y) = c • z + s y := rfl
  have he (c : K) (y : U) : u (t (c,y)) = y := by
    rw [ht,map_add,map_smul,hu,smul_zero,hs',zero_add]
  have hb : Function.Bijective t := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨c,y⟩ hy
      have hy' := he c y
      rw [hy,map_zero] at hy'
      subst y
      rw [ht,map_zero,add_zero] at hy
      rw [(smul_eq_zero.mp hy).resolve_right hn]
      rfl
    intro w
    obtain ⟨c,hc⟩ := (hk (w - s (u w))).mp (by rw [map_sub,hs',sub_self])
    exact ⟨(c,u w),by rw [ht,← hc,sub_add_cancel]⟩
  let e := LinearEquiv.ofBijective t hb
  have he' : snd e = u := by
    apply LinearMap.ext
    intro w
    obtain ⟨⟨c,y⟩,rfl⟩ := e.surjective w
    rw [snd_apply]
    exact (he c y).symm
  refine ⟨e,he' ▸ h,?_⟩
  intro c y
  change P.sq (t (c,y)) = t (c^2,0) + P.sq (t (0,y))
  rw [ht,ht,ht,map_zero,add_zero,zero_smul,zero_add,hz]

variable [Fintype I] [Fintype J]

theorem Domain.map (h : P.Domain n) {u : W →ₗ[K] U} (hu : P.Scaled S u 1)
    (hb : Function.Bijective u) : S.Domain n :=
  h.of_equiv (Scaled.equiv (e := LinearEquiv.ofBijective u hb) one_ne_zero hu)

theorem Domain.zero_sum [CharP K 2] [Module.Finite K V] (h : S.Domain n)
    {e : (V × U) ≃ₗ[K] W} (he : P.ZeroExtension S e) : P.Domain (Module.finrank K V + n) := by
  let := S.D.cohomology_finiteType
  let := Algebra.FiniteType.isNoetherianRing K S.D.H
  let := isJacobsonRing_of_finiteType (A := K) (B := S.D.H)
  let := h.1
  let g := he.cohom (Module.finBasis K V)
  refine ⟨Function.Injective.isDomain g g.injective,g.toRingEquiv.ringKrullDim.trans ?_⟩
  have hd := mvpoly_dim (R := S.D.H) (Fin (Module.finrank K V)) h.2
  rw [Nat.card_fin] at hd
  exact hd

theorem Domain.toral [CharP K 2] (h : P.Domain n) {u : W →ₗ[K] U} (hu : P.Scaled S u 1)
    (hs : Function.Surjective u) {z : W} (hn : z ≠ 0) (hz : P.Toral z)
    (hk : ∀ w, u w = 0 ↔ ∃ c : K, w = c • z) : S.Domain n := by
  obtain ⟨e,he⟩ := toral_splitting hu hs hn hz hk
  exact h.of_equiv he.cohom

theorem trivial_diff (hs : ∀ w : W, P.sq w = 0) (p : Q I K) : P.D.d p = 0 := by
  have hX (i : I) : P.D.d (X i) = 0 := by
    apply P.ext (le_refl 2) (P.quadratic i) (isHomogeneous_zero _ _ _)
    intro w
    rw [map_zero,atVector,P.value,hs,map_zero,Finsupp.zero_apply]
  induction p using MvPolynomial.induction_on with
  | C c => exact P.D.d.map_algebraMap c
  | add p q hp hq => rw [map_add,hp,hq,add_zero]
  | mul_X p i hp => rw [Differential.product,hp,hX,mul_zero,mul_zero,zero_add]

theorem trivial_domain (hs : ∀ w : W, P.sq w = 0) : P.Domain (Module.finrank K W) := by
  let g := P.D.descend (AlgHom.id K _) (trivial_diff hs)
  have hb : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨z,rfl⟩ := P.D.cls_surjective x
      change z.val = 0 at hx
      exact P.D.cls_eq_zero_iff.mpr ⟨0,(map_zero _).trans hx.symm⟩
    intro p
    exact ⟨P.D.cls ⟨p,trivial_diff hs _⟩,rfl⟩
  let e := AlgEquiv.ofBijective g hb
  refine ⟨Function.Injective.isDomain e e.injective,e.toRingEquiv.ringKrullDim.trans ?_⟩
  have hd : ringKrullDim K = ↑(0:ℕ) := by
    rw [Nat.cast_zero,← ringKrullDimZero_iff_ringKrullDim_eq_zero]
    infer_instance
  rw [mvpoly_dim _ hd,add_zero,Module.finrank_eq_nat_card_basis P.basis]

end
end CharTwo.Local.Law
