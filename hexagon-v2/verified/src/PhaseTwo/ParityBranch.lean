import PhaseTwo.ParityCut

/-!
# The incidence component of a singular-vector homotopy

On the component through the origin where the last three normal
coordinates vanish, the first normal coordinate vanishes too. Indeed
the norm identity factors and its other factor is a unit at the origin.
The resulting affine domain C has a principal rational point over 0
and an empty fiber over 1.
-/
namespace PhaseTwo.Parity
open MvPolynomial
noncomputable section
set_option autoImplicit false

variable {F A : Type} [Field F] [CommRing A] [Algebra F A]

def threefold (a b : F) (s : Fin 4 → A) : A :=
  s 0 ^ 2 + algebraMap F A a * s 1 ^ 2 + algebraMap F A b * s 2 ^ 2 +
    algebraMap F A (a * b) * s 3 ^ 2 + s 0

structure Curve (a b : F) (A : Type) [CommRing A] [Algebra F A] where
  t : A
  s : Fin 4 → A
  rel : threefold a b s = 0
  generate : ∀ R : Subalgebra F A, t ∈ R → (∀ i, s i ∈ R) → ∀ x, x ∈ R
  origin : A →ₐ[F] F
  zero : origin t = 0
  nonzero : t ≠ 0
  divisible : ∀ x, t ∣ x - algebraMap F A (origin x)
  empty : IsUnit (t - 1)

structure Incidence (F : Type) [Field F] {A : Type} [CommRing A] [Algebra F A]
    (t : A) (s : Fin 4 → A) where
  u : Fin 4 → A
  v : A
  start : ∀ i, t ∣ u i - s i
  regular : t ∣ v - 1
  stop : t - 1 ∣ u 0 - 1
  factor : ∀ (D : Type) [CommRing D] [Algebra F D] (f : A →ₐ[F] D),
    f (u 1) = 0 → f (u 2) = 0 → f (u 3) = 0 → f (u 0) * (f (u 0) + f v) = 0

theorem threefold_map {B : Type} [CommRing B] [Algebra F B] (f : A →ₐ[F] B)
    (a b : F) (s : Fin 4 → A) : f (threefold a b s) = threefold a b (f ∘ s) := by
  simp only [threefold,map_add,map_mul,map_pow,f.commutes,Function.comp_apply]

variable {t : A} {s : Fin 4 → A}

theorem Incidence.vanish (h : Incidence F t s)
    {B : Type} [CommRing B] [Algebra F B] [IsDomain B] (f : A →ₐ[F] B)
    (z : B →ₐ[F] F) (hz : z (f t) = 0) (hs : z (f (s 0)) = 0)
    (h₁ : f (h.u 1) = 0) (h₂ : f (h.u 2) = 0) (h₃ : f (h.u 3) = 0) :
    (∀ i, f t ∣ f (s i)) ∧ IsUnit (f t - 1) := by
  have hu : z (f (h.u 0)) = 0 := by
    have h' := map_dvd z (map_dvd f (h.start 0))
    rwa [map_sub,map_sub,hz,hs,sub_zero,zero_dvd_iff] at h'
  have hv : z (f h.v) = 1 := by
    have h' := map_dvd z (map_dvd f h.regular)
    rwa [map_sub,map_sub,hz,map_one,map_one,zero_dvd_iff,sub_eq_zero] at h'
  have h₀ := (mul_eq_zero.mp (h.factor B f h₁ h₂ h₃)).resolve_right (by
    intro he
    have he' := congrArg z he
    rw [map_add,hu,hv,zero_add,map_zero] at he'
    exact one_ne_zero he')
  constructor
  · intro i
    have h' := map_dvd f (h.start i)
    have hu' : f (h.u i) = 0 := by fin_cases i <;> assumption
    rwa [map_sub,hu',zero_sub,dvd_neg] at h'
  · have h' := map_dvd f h.stop
    rw [map_sub,map_sub,map_one,h₀,zero_sub,dvd_neg] at h'
    exact isUnit_of_dvd_one h'

abbrev Source (F : Type) [Field F] := MvPolynomial (Option (Fin 4)) F

def eqn (a b : F) : Source F := threefold a b (fun i => X (some i))

abbrev family (a b : F) := Ideal.span ({eqn a b} : Set (Source F))

abbrev base (a b : F) := Ideal.Quotient.mkₐ F (family a b)

abbrev Challenge (a b : F) :=
  Incidence F (base a b (X none)) (fun i => base a b (X (some i)))

theorem equation_origin (a b : F) : aeval (0 : Option (Fin 4) → F) (eqn a b) = 0 := by
  rw [eqn,threefold_map]
  simp [threefold]

theorem Challenge.prime {a b : F} (h : Challenge a b) :
    ∃ (P : Ideal (Source F)) (_ : P.IsPrime)
      (_ : P < RingHom.ker (aeval (R := F) (0 : Option (Fin 4) → F))) (le : family a b ≤ P),
      ∀ i : Fin 4, i ≠ 0 → Ideal.Quotient.factorₐ F le (h.u i) = 0 := by
  let z := aeval (R := F) (0 : Option (Fin 4) → F)
  choose g hg using h.start
  choose G hG using fun i => Ideal.Quotient.mkₐ_surjective F (family a b) (g i)
  let U : Fin 4 → Source F := fun i => X (some i) + X none * G i
  have hu (i : Fin 4) : h.u i = base a b (U i) := by
    have he := hg i
    unfold U base
    rw [map_add,map_mul,hG,add_comm]
    exact sub_eq_iff_eq_add.mp he
  have hu0 (i : Fin 4) : z (U i) = 0 := by simp [z,U]
  let l := [eqn a b,U 1,U 2,U 3]
  have hl : ∀ y ∈ l, z y = 0 := by
    intro y hy
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact equation_origin a b
    all_goals exact hu0 _
  obtain ⟨P,hP,hle,hmem⟩ := polynomial_cut (0 : Option (Fin 4) → F) l hl
    (by simp [l,Nat.card_eq_fintype_card])
  have hp : family a b ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr (hmem _ (by simp [l]))
  refine ⟨P,hP,hle,hp,?_⟩
  intro i hi
  rw [hu]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem _ (by fin_cases i <;> simp_all [l]))

theorem quotient_generate (P : Ideal (Source F)) (R : Subalgebra F (Source F ⧸ P))
    (ht : Ideal.Quotient.mkₐ F P (X none) ∈ R)
    (hs : ∀ i : Fin 4, Ideal.Quotient.mkₐ F P (X (some i)) ∈ R) :
    ∀ x, x ∈ R := by
  let q := Ideal.Quotient.mkₐ F P
  have hx (i : Option (Fin 4)) : q (X i) ∈ R := by cases i with
    | none => exact ht
    | some j => exact hs j
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective F P x
  change q p ∈ R
  induction p using MvPolynomial.induction_on with
  | C a => rw [C_eq_algebraMap,q.commutes]; exact R.algebraMap_mem a
  | add p r hp hr => rw [map_add]; exact R.add_mem hp hr
  | mul_X p i hp => rw [map_mul]; exact R.mul_mem hp (hx i)

theorem quotient_divisible (P : Ideal (Source F))
    (g : Source F ⧸ P →ₐ[F] F)
    (hg : g.comp (Ideal.Quotient.mkₐ F P) = aeval (0 : Option (Fin 4) → F))
    (hd : ∀ i : Fin 4, Ideal.Quotient.mkₐ F P (X none) ∣ Ideal.Quotient.mkₐ F P (X (some i))) :
    ∀ x, Ideal.Quotient.mkₐ F P (X none) ∣ x - algebraMap F _ (g x) := by
  let q := Ideal.Quotient.mkₐ F P
  let u := q (X none)
  let J := Ideal.span ({u} : Set (Source F ⧸ P))
  let f := Ideal.Quotient.mkₐ F J
  have he : f.comp q = ((Algebra.ofId F _).comp g).comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    have hxi : u ∣ q (X i) := by cases i with
      | none => exact dvd_refl _
      | some j => exact hd j
    have hz : g (q (X i)) = 0 := by
      rw [← AlgHom.comp_apply,show g.comp q = _ from hg,aeval_X]
      rfl
    simp only [AlgHom.comp_apply,hz,map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hxi)
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective F P x
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun he p

theorem Challenge.curve {a b : F} (h : Challenge a b) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra F B) (_ : Algebra.FiniteType F B)
      (_ : IsDomain B), Nonempty (Curve a b B) := by
  obtain ⟨P,hP,hlt,le,hu⟩ := h.prime
  let B := Source F ⧸ P
  let q := Ideal.Quotient.mkₐ F P
  let f := Ideal.Quotient.factorₐ F le
  let z := aeval (R := F) (0 : Option (Fin 4) → F)
  let g := Ideal.Quotient.liftₐ P z (fun x hx => hlt.le hx)
  have hg : g.comp q = z := Ideal.Quotient.liftₐ_comp _ _ _
  have hz (i : Option (Fin 4)) : g (q (X i)) = 0 := by
    rw [← AlgHom.comp_apply,hg,show z (X i) = _ from aeval_X _ _]
    rfl
  obtain ⟨hd,he⟩ := h.vanish f g (hz none) (hz (some 0))
    (hu 1 (by decide)) (hu 2 (by decide)) (hu 3 (by decide))
  have hdiv := quotient_divisible P g hg hd
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,⟨{
    t := q (X none)
    s := fun i => q (X (some i))
    rel := ?_
    generate := quotient_generate P
    origin := g
    zero := hz none
    nonzero := ?_
    divisible := hdiv
    empty := he }⟩⟩
  · have hq : q (eqn a b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span (Set.mem_singleton _)))
    rw [eqn,threefold_map] at hq
    exact hq
  · intro ht
    apply hlt.not_ge
    intro x hx
    have he' := hdiv (q x)
    have hx' : g (q x) = 0 := (DFunLike.congr_fun hg x).trans hx
    change q (X none) ∣ q x - _ at he'
    rw [ht,hx',map_zero,sub_zero,zero_dvd_iff] at he'
    exact Ideal.Quotient.eq_zero_iff_mem.mp he'

end
end PhaseTwo.Parity
