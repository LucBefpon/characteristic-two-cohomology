import CharTwo.SymbolPGLEven

/-!
# A two-generator field calculation

If a domain T is spanned over S by 1 and m and squares land in S,
these generators still span on fraction fields by clearing denominators
with their squares. Independence is checked in the domains themselves.
-/
namespace CharTwo.PGL2.Fraction
noncomputable section
set_option autoImplicit false

variable {S T F L : Type} [CommRing S] [IsDomain S] [CommRing T] [IsDomain T]
  [Field F] [Algebra S F] [IsFractionRing S F]
  [Field L] [Algebra T L] [IsFractionRing T L] [Algebra F L]
  (f : S →+* T)
  (h : ∀ a : S, algebraMap F L (algebraMap S F a) = algebraMap T L (f a))

include h in
omit [IsDomain S] [IsDomain T] [IsFractionRing S F] in
theorem square (hsq : ∀ x : T, ∃ a : S, f a = x^2) (x : L) :
    ∃ a : F, algebraMap F L a = x^2 := by
  obtain ⟨y,z,_,rfl⟩ := IsFractionRing.div_surjective T x
  obtain ⟨a,ha⟩ := hsq y
  obtain ⟨b,hb⟩ := hsq z
  refine ⟨algebraMap S F a / algebraMap S F b,?_⟩
  rw [map_div₀,h,h,ha,hb,map_pow,map_pow,div_pow]

include h in
omit [IsDomain S] [IsFractionRing S F] in
theorem span (hsq : ∀ x : T, ∃ a : S, f a = x^2) (m : T)
    (hgen : ∀ x : T, ∃ a b : S, f a + f b * m = x) (x : L) :
    ∃ a b : F, algebraMap F L a + algebraMap F L b * algebraMap T L m = x := by
  obtain ⟨y,z,hz,rfl⟩ := IsFractionRing.div_surjective T x
  have hz' : algebraMap T L z ≠ 0 := fun he =>
    nonZeroDivisors.ne_zero hz (IsFractionRing.to_map_eq_zero_iff.mp he)
  obtain ⟨a,b,he⟩ := hgen (y*z)
  obtain ⟨c,hc⟩ := hsq z
  refine ⟨algebraMap S F a / algebraMap S F c,algebraMap S F b / algebraMap S F c,?_⟩
  rw [map_div₀,map_div₀,h,h,h,div_mul_eq_mul_div,←add_div,←map_mul,←map_add,he,hc,
    map_mul,map_pow,pow_two,mul_div_mul_right _ _ hz']

include h in
omit [IsDomain T] in
theorem independent (m : T) (hindep : ∀ b a : S, f b * m = f a → b = 0)
    (a : F) : algebraMap F L a ≠ algebraMap T L m := by
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective S a
  have hy' : algebraMap S F y ≠ 0 := fun he =>
    nonZeroDivisors.ne_zero hy (IsFractionRing.to_map_eq_zero_iff.mp he)
  intro he
  rw [map_div₀,div_eq_iff ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hy')] at he
  rw [h,h,mul_comm,←map_mul] at he
  exact nonZeroDivisors.ne_zero hy (hindep y x (IsFractionRing.injective T L he.symm))

theorem finrank (m : L) (hindep : ∀ a : F, algebraMap F L a ≠ m)
    (hgen : ∀ x : L, ∃ a b : F, algebraMap F L a + algebraMap F L b * m = x) :
    Module.finrank F L = 2 := by
  let g := algebraMap F L
  let φ : (F × F) →ₗ[F] L :=
    { toFun := fun x => g x.1 + g x.2 * m
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]
        ring
      map_smul' := by
        intro a x
        change g (a * x.1) + g (a * x.2) * m = a • (g x.1 + g x.2 * m)
        rw [map_mul,map_mul,mul_assoc,←mul_add,Algebra.smul_def] }
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ he
    change g a + g b * m = 0 at he
    by_cases hb : b = 0
    · rw [hb,map_zero,zero_mul,add_zero] at he
      exact Prod.ext (g.injective (he.trans (map_zero g).symm)) hb
    exfalso
    apply hindep (-a/b)
    change g (-a / b) = m
    rw [map_div₀,map_neg,div_eq_iff ((map_ne_zero_iff g g.injective).mpr hb),mul_comm]
    exact (eq_neg_of_add_eq_zero_right he).symm
  have hs : Function.Surjective φ := by
    intro x
    obtain ⟨a,b,e⟩ := hgen x
    exact ⟨(a,b),e⟩
  rw [←(LinearEquiv.ofBijective φ ⟨hi,hs⟩).finrank_eq,Module.finrank_prod,
    Module.finrank_self]

end
end CharTwo.PGL2.Fraction
