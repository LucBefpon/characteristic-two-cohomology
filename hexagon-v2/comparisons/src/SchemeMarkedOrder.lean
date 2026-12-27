import SchemeMarkedGraded
import PhaseTwo.OrbitGraded
import CharTwo.LocalGradeEquiv

/-!
# Localizing the order induced on a subalgebra

For a subalgebra U of R and a K-point x, localize U at the restricted
mark. The localized ideals of the filtration U ∩ I^q are the inverse
images of powers of the maximal ideal on the stalk of R. We compute
the comparison on fractions and on all homogeneous symbols.
-/
namespace SchemeMarked
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Extension.TangentAndRees
open PhaseTwo.Orbit PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (x : R →ₐ[K] K) (U : Subalgebra K R) {I : Ideal R}

local instance subPrime (p : R →ₐ[K] K) : (RingHom.ker p).IsPrime :=
  RingHom.ker_isPrime p

abbrev orderGerm : Stalk (x.comp U.val) →ₐ[K] Stalk x :=
  germMap U.val (q := x) rfl

abbrev inducedOrder (I : Ideal R) : ℕ → Ideal (Stalk (x.comp U.val)) :=
  CharTwo.Local.loc (subFilt I U) (RingHom.ker (x.comp U.val))

variable (h : RingHom.ker x = I)
include h

theorem order_fraction_iff (q : ℕ) (z : Stalk (x.comp U.val))
    {a d : U} (hd : x d.val ≠ 0) (hz : η (x.comp U.val) d * z = η (x.comp U.val) a) :
    orderGerm x U z ∈ maximalIdeal (Stalk x) ^ q ↔ a.val ∈ I ^ q := by
  have he := congrArg (orderGerm x U) hz
  rw [map_mul, orderGerm, germMap_base, germMap_base] at he
  change η x d.val * orderGerm x U z = η x a.val at he
  rw [← Ideal.unit_mul_mem_iff_mem _ (η_unit x hd), he, eta_power, h]

theorem inducedOrder_eq (q : ℕ) :
    inducedOrder x U I q = (maximalIdeal (Stalk x) ^ q).comap (orderGerm x U) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change orderGerm x U (η (x.comp U.val) a) ∈ maximalIdeal (Stalk x) ^ q
    rw [orderGerm, germMap_base, eta_power, h]
    exact ha
  · intro z hz
    obtain ⟨d, a, hd, he⟩ := numerator (x.comp U.val) z
    have hd' : x (d ^ 2).val ≠ 0 := by
      change (x.comp U.val) (d ^ 2) ≠ 0
      rw [map_pow, hd, one_pow]
      exact one_ne_zero
    rw [← map_pow] at he
    have ha := (order_fraction_iff x U h q z hd' he).mp hz
    apply (Ideal.unit_mul_mem_iff_mem _ (η_unit (x.comp U.val) (a := d ^ 2) hd')).mp
    rw [he]
    exact CharTwo.Local.loc_mem (subFilt I U) _ q a ha

theorem order_first : RingHom.ker (x.comp U.val) = subFilt I U 1 := by
  rw [subFilt, pow_one, ← h]
  rfl

omit h in
theorem order_maximal : (RingHom.ker (x.comp U.val)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (PhaseTwo.Multiplicity.point_surj _)

def localizeOrder (h : RingHom.ker x = I) :
    Gr (subFilt I U) ≃ₐ[K] Gr (inducedOrder x U I) :=
  CharTwo.Local.locGrAlgEquiv K _ _ (order_first x U h) (order_maximal x U)

omit h in
theorem localizeOrder_mem {q : ℕ} {a : U} (ha : a ∈ subFilt I U q) :
    η (x.comp U.val) a ∈ inducedOrder x U I q :=
  CharTwo.Local.loc_mem _ _ q a ha

theorem localizeOrder_term {q : ℕ} {a : U} (ha : a ∈ subFilt I U q) :
    localizeOrder x U h (term (subFilt I U) q a ha) =
      term (inducedOrder x U I) q (η (x.comp U.val) a)
        (localizeOrder_mem x U ha) :=
  CharTwo.Local.locGr_term _ _ ha

theorem localizeOrder_degree (q : ℕ) (b : Gr (subFilt I U)) :
    localizeOrder x U h b ∈ grade K (inducedOrder x U I) q ↔
    b ∈ grade K (subFilt I U) q :=
  CharTwo.Local.locGr_homogeneous _ _ (order_first x U h) (order_maximal x U) q b

theorem orderGerm_filtered (q : ℕ) (z : Stalk (x.comp U.val)) (hz : z ∈ inducedOrder x U I q) :
    orderGerm x U z ∈ adic (maximalIdeal (Stalk x)) q := by
  rw [inducedOrder_eq x U h] at hz
  exact hz

def orderInCone (h : RingHom.ker x = I) :
    Gr (inducedOrder x U I) →ₐ[K] Gr (adic (maximalIdeal (Stalk x))) :=
  mapGrAlg (orderGerm x U) (orderGerm_filtered x U h)

theorem orderInCone_term {q : ℕ} {z : Stalk (x.comp U.val)} (hz : z ∈ inducedOrder x U I q) :
    orderInCone x U h (term _ q z hz) =
      term (adic (maximalIdeal (Stalk x))) q (orderGerm x U z) (orderGerm_filtered x U h q z hz) :=
  mapGrAlg_term (orderGerm x U) (orderGerm_filtered x U h) hz

theorem orderInCone_square (b : Gr (subFilt I U)) :
    orderInCone x U h (localizeOrder x U h b) =
      coneAt x (changeGr K (congrArg adic h.symm) (grIncl I U b)) := by
  induction b using gr_induction _ with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | hom q a ha =>
    erw [localizeOrder_term, orderInCone_term, grIncl_term, changeGr_term, coneAt_term]
    exact term_congr _ (germMap_base U.val (q := x) rfl a)

theorem orderInCone_injective : Function.Injective (orderInCone x U h) := by
  intro a b he
  obtain ⟨a,rfl⟩ := (localizeOrder x U h).surjective a
  obtain ⟨b,rfl⟩ := (localizeOrder x U h).surjective b
  rw [orderInCone_square, orderInCone_square] at he
  exact congrArg _ (grIncl_injective I U ((changeGr K (congrArg adic h.symm)).injective
    ((coneAt x).injective he)))

end
end SchemeMarked

#print axioms SchemeMarked.order_fraction_iff
#print axioms SchemeMarked.inducedOrder_eq
#print axioms SchemeMarked.localizeOrder_term
#print axioms SchemeMarked.localizeOrder_degree
#print axioms SchemeMarked.orderInCone_term
#print axioms SchemeMarked.orderInCone_square
#print axioms SchemeMarked.orderInCone_injective
