import PhaseTwo.ParityOrigin
import PhaseTwo.ParityModules

/-!
# The two special fibers have opposite parity

Above 1 all the places are at infinity. Above 0 evaluation has a
one-dimensional quotient, and the kernel is supported at infinity.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo.ExtensionA204.ChowObstruction Module
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {F B : Type} [Field F] [CommRing B] [Algebra F B]

theorem fiber_annihilated (T : B) (x : B ⧸ Ideal.span {T}) : T • x = 0 := by
  rw [Algebra.smul_def]
  have h : algebraMap B (B ⧸ Ideal.span {T}) T = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [h,zero_mul]

theorem odd_of_evaluation (T : B) [Module.Finite F (B ⧸ Ideal.span {T})]
    (f : B →ₐ[F] F) (hT : f T = 0)
    (h : ∀ (P : Ideal B) [P.IsMaximal] [Module.Finite F (B ⧸ P)],
      T ∈ P → ∀ x : B, f x = 0 → (∀ d : B, T ∣ x * d → d ∈ P) →
        Even (finrank F (B ⧸ P))) :
    ∃ n : ℕ, Even n ∧ finrank F (B ⧸ Ideal.span {T}) = 1 + n := by
  let J := Ideal.span {T}
  let V := B ⧸ J
  have hj : J ≤ RingHom.ker f := (Ideal.span_singleton_le_iff_mem _).mpr hT
  let g : V →ₐ[F] F := Ideal.Quotient.liftₐ J f (fun _ hx => hj hx)
  let N : Submodule B V := (RingHom.ker g).restrictScalars B
  have hN : EvenSupport F B N := by
    intro P hP hm y hy
    have hp : T ∈ P := hy T (Subtype.ext (fiber_annihilated T y.val))
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective y.val
    apply h P hp x
    · change g (Ideal.Quotient.mk J x) = 0
      rw [hx]
      exact y.property
    intro d hd
    apply hy
    apply Subtype.ext
    change d • y.val = (0 : V)
    rw [← hx,Algebra.smul_def]
    change Ideal.Quotient.mk J d * Ideal.Quotient.mk J x = 0
    rw [← map_mul,mul_comm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  let : Module.Finite F N := Module.Finite.of_injective (N.subtype.restrictScalars F)
    Subtype.val_injective
  have hs : Function.Surjective g.toLinearMap := fun a => ⟨algebraMap F V a,g.commutes a⟩
  let e := g.toLinearMap.quotKerEquivOfSurjective hs
  refine ⟨finrank F N,hN.even,?_⟩
  have he := g.toLinearMap.ker.finrank_quotient_add_finrank
  rw [e.finrank_eq,Module.finrank_self] at he
  exact he.symm

namespace Curve
variable {A : Type} [CommRing A] [IsDomain A] [Algebra F A] {a b : F}
    (c : Curve a b A) (L : Type) [Field L] [Algebra A L] [IsFractionRing A L]
    [IsDedekindDomain B] [Algebra B L] [IsFractionRing B L]
    [Algebra F L] [IsScalarTower F A L] [IsScalarTower F B L]
    (T : B) (ht : algebraMap A L c.t = algebraMap B L T)

include ht in
omit [IsDomain A] [IsFractionRing A L] in
theorem pole_above_one (P : Ideal B) [P.IsMaximal] (hP : T - 1 ∈ P) :
    ¬ ∀ i, algebraMap A L (c.s i) ∈ Place L P := by
  intro h
  let O := Place L P
  obtain ⟨y,hy⟩ := c.empty.exists_right_inv
  have hry : algebraMap A L y ∈ O := c.local_coordinates O (ht.symm ▸ O.algebraMap_mem _) h y
  have hu : IsUnit (algebraMap B O (T - 1)) := by
    apply IsUnit.of_mul_eq_one (⟨_,hry⟩ : O)
    apply Subtype.ext
    change algebraMap B L (T - 1) * algebraMap A L y = 1
    rw [map_sub,← ht,map_one,← map_one (algebraMap A L),← map_sub,← map_mul,hy]
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff O P _).mp hu) hP

variable [CharP F 2] (ha : PurelyInsepQuadFormAniso a b)

include ht ha in
omit [IsDomain A] [IsFractionRing A L] in
theorem even_one [Module.Finite F (B ⧸ Ideal.span {T-1})] :
    Even (finrank F (B ⧸ Ideal.span {T-1})) := by
  apply EvenSupport.even (B := B)
  intro P hP hm x hx
  have hp := hx (T-1) (fiber_annihilated _ x)
  have hn : P ≠ ⊥ := by
    intro hz
    have hzero : T-1 = 0 := by rw [hz] at hp; exact hp
    have he : algebraMap A L (c.t-1) = 0 := by
      rw [map_sub,ht,map_one,sub_eq_zero.mp hzero,map_one,sub_self]
    exact (c.empty.map (algebraMap A L)).ne_zero he
  apply residue_even_of_pole ha P hn (algebraMap A L ∘ c.s) _
    (c.pole_above_one L T ht P hp)
  exact (threefold_map (IsScalarTower.toAlgHom F A L) a b c.s).symm.trans
    ((congrArg _ c.rel).trans (map_zero _))

include ht ha in
theorem odd_zero [IsNoetherianRing A] [Module.Finite F (B ⧸ Ideal.span {T})]
    (hB : ∀ x : B, IsIntegral A (algebraMap B L x)) :
    ∃ n : ℕ, Even n ∧ finrank F (B ⧸ Ideal.span {T}) = 1+n := by
  obtain ⟨f,hf,hg⟩ := c.evaluation L T ht hB
  apply odd_of_evaluation T f hf
  intro P hP hm hp x hx hd
  have hn : P ≠ ⊥ := by
    intro hz
    have hzero : T = 0 := by rw [hz] at hp; exact hp
    exact c.nonzero ((map_eq_zero_iff _ (IsFractionRing.injective A L)).mp
      (ht.trans (by rw [hzero,map_zero])))
  refine residue_even_of_pole ha P hn (algebraMap A L ∘ c.s) ?_ ?_
  · exact (threefold_map (IsScalarTower.toAlgHom F A L) a b c.s).symm.trans
      ((congrArg _ c.rel).trans (map_zero _))
  intro hs
  obtain ⟨d,hp,hmul⟩ := hg P hp hs x hx
  exact hp (hd d hmul)

end Curve
end
end PhaseTwo.Parity
