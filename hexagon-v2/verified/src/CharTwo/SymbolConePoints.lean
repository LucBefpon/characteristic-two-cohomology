import CharTwo.SymbolProjectiveCone

/-!
# Intersecting dense parametrized sets in a cone

The vectors of a regular family with affine parameter space give a
map on polynomial functions. Two such families with the same ideal
of relations have a common value, even after excluding the zeros of
one nonzero parameter function.
-/
namespace CharTwo.Projective
open Symbol
noncomputable section
set_option autoImplicit false

variable {K R S T V : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [IsDomain R] [Algebra.FiniteType K R] [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    [CommRing T] [Algebra K T] [AddCommGroup V] [Module K V]

theorem test_zero (K : Type) [Field K] [IsAlgClosed K] [Algebra K R]
    [Algebra.FiniteType K R] {r : R} (h : ∀ u : R →ₐ[K] K, u r = 0) : r = 0 := by
  have hh := (Vertex.vanishes_iff_radical K ⊥ r).mp (fun u _ => h u)
  rw [(inferInstance : (⊥ : Ideal R).IsPrime).radical] at hh
  exact Ideal.mem_bot.mp hh

theorem test_eq (K : Type) [Field K] [IsAlgClosed K] [Algebra K R]
    [Algebra.FiniteType K R] {r s : R} (h : ∀ u : R →ₐ[K] K, u r = u s) : r = s :=
  sub_eq_zero.mp (test_zero K fun u => by rw [map_sub,h,sub_self])

theorem common_away [IsDomain T] (f : T →ₐ[K] R) (g : T →ₐ[K] S)
    (hf : Function.Injective f) (hg : Function.Injective g) {r : R} (hr : r ≠ 0) :
    ∃ (u : R →ₐ[K] K) (v : S →ₐ[K] K), u r ≠ 0 ∧ ∀ t, u (f t) = v (g t) := by
  let L := FractionRing R
  let y := (algebraMap R L r)⁻¹
  let B := Algebra.adjoin R ({y} : Set L)
  let : Algebra.FiniteType K B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K R)
    (Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton y))
  let i := IsScalarTower.toAlgHom K R B
  have hi : Function.Injective i := fun _ _ he =>
    IsFractionRing.injective R L (congrArg Subtype.val he)
  obtain ⟨u,v,huv⟩ := Vertex.common_point (i.comp f) g (hi.comp hf) hg
  refine ⟨u.comp i,v,?_,fun t => DFunLike.congr_fun huv t⟩
  have hy : i r * (⟨y,Algebra.subset_adjoin (Set.mem_singleton y)⟩ : B) = 1 :=
    Subtype.ext (mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hr))
  intro he
  have hh := congrArg u hy
  rw [map_mul,← AlgHom.comp_apply,he,zero_mul,map_one] at hh
  exact zero_ne_one hh

omit [IsAlgClosed K] [IsDomain R] [Algebra.FiniteType K R] in
theorem quotient_injective (f : T →ₐ[K] R) (I : Ideal T)
    (h : ∀ t, f t = 0 ↔ t ∈ I) :
    ∃ i : (T ⧸ I) →ₐ[K] R, Function.Injective i ∧ ∀ t, i (Ideal.Quotient.mk I t) = f t := by
  refine ⟨Ideal.Quotient.liftₐ I f (fun t => (h t).mpr),?_,fun _ => rfl⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h t).mp hx)

theorem common_kernel (f : T →ₐ[K] R) (g : T →ₐ[K] S)
    (h : RingHom.ker f = RingHom.ker g) {r : R} (hr : r ≠ 0) :
    ∃ (u : R →ₐ[K] K) (v : S →ₐ[K] K), u r ≠ 0 ∧ ∀ t, u (f t) = v (g t) := by
  let I := RingHom.ker f
  let : I.IsPrime := RingHom.ker_isPrime f
  obtain ⟨i,hi,hi'⟩ := quotient_injective f I (fun _ => Iff.rfl)
  obtain ⟨j,hj,hj'⟩ := quotient_injective g I (fun _ => by rw [show I = _ from h]; rfl)
  obtain ⟨u,v,hu,he⟩ := common_away i j hi hj hr
  exact ⟨u,v,hu,fun t => by rw [← hi',← hj',he]⟩

def Family (z : (R →ₐ[K] K) → V) : Prop :=
  ∀ e : V →ₗ[K] K, ∃ r : R, ∀ u, u r = e (z u)

namespace Family
variable {z : (R →ₐ[K] K) → V} (h : Family z)
include h

omit [IsAlgClosed K] [IsDomain R] [Algebra.FiniteType K R] in
theorem realize (f : pol K V) : ∃ r : R, ∀ u : R →ₐ[K] K, u r = f.val (z u) := by
  obtain ⟨f,hf⟩ := f
  change f ∈ Algebra.adjoin K _ at hf
  change ∃ r : R, ∀ u : R →ₐ[K] K, u r = f (z u)
  induction hf using Algebra.adjoin_induction with
  | mem _ h' =>
    obtain ⟨e,rfl⟩ := h'
    exact h e
  | algebraMap c => exact ⟨algebraMap K R c,fun u => u.commutes c⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := hy
    exact ⟨r+s,fun u => by rw [map_add,hr,hs,Pi.add_apply]⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := hy
    exact ⟨r*s,fun u => by rw [map_mul,hr,hs,Pi.mul_apply]⟩

def pull (h : Family z) : pol K V →ₐ[K] R where
  toFun f := (h.realize f).choose
  map_one' := test_eq K fun u => by rw [(h.realize _).choose_spec u,map_one];rfl
  map_mul' f g := test_eq K fun u => by
    rw [map_mul,(h.realize _).choose_spec u,(h.realize _).choose_spec u,(h.realize _).choose_spec u]
    rfl
  map_zero' := test_eq K fun u => by rw [(h.realize _).choose_spec u,map_zero];rfl
  map_add' f g := test_eq K fun u => by
    rw [map_add,(h.realize _).choose_spec u,(h.realize _).choose_spec u,(h.realize _).choose_spec u]
    rfl
  commutes' c := test_eq K fun u => by rw [(h.realize _).choose_spec u,AlgHom.commutes];rfl

theorem apply (u : R →ₐ[K] K) (f : pol K V) : u (h.pull f) = f.val (z u) :=
  (h.realize f).choose_spec u

theorem kernel : RingHom.ker h.pull = vanish K (Set.range z) := by
  ext f
  rw [RingHom.mem_ker,mem_vanish]
  constructor
  · rintro hf _ ⟨u,rfl⟩
    rw [← h.apply,hf,map_zero]
  · exact fun hf => test_zero K fun u => (h.apply u f).trans (hf _ ⟨u,rfl⟩)

theorem common {w : (R →ₐ[K] K) → V} (k : Family w)
    (he : vanish K (Set.range z) = vanish K (Set.range w)) {r : R} (hr : r ≠ 0) :
    ∃ u v : R →ₐ[K] K, u r ≠ 0 ∧ z u = w v := by
  obtain ⟨u,v,hu,huv⟩ := common_kernel h.pull k.pull (by rw [h.kernel,k.kernel,he]) hr
  refine ⟨u,v,hu,sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun e => ?_)⟩
  rw [map_sub,sub_eq_zero]
  exact ((h.apply u (coord e)).symm.trans (huv _)).trans (k.apply v (coord e))

end Family
end
end CharTwo.Projective
