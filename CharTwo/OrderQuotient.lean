import CharTwo.SymbolNaturality

/-!
# Integer indexing and the successive quotients of the order filtration

The convention at indices at most zero contributes zero summands at
strictly negative indices. The concrete Rees model of each nonnegative
component is identified with the actual quotient of subspaces.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup Symbol Frontier.Tate

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {J : AffineGroup K B}


namespace AffineGroup
variable (G)

def orderAt (j : ℤ) : Ideal G.T := G.F j.toNat

theorem orderAt_nat (q : ℕ) : G.orderAt q = G.F q := by rw [orderAt,Int.toNat_natCast]

theorem orderAt_nonpos {j : ℤ} (hj : j ≤ 0) : G.orderAt j = ⊤ := by
  rw [orderAt,Int.toNat_of_nonpos hj,Filtration.zero (W := G.F)]

theorem orderAt_mem (j : ℤ) (x : G.T) :
    x ∈ G.orderAt j ↔ ∃ a : fixedRing G.σ.toRingHom,
      a.val ∈ G.m ^ j.toNat ∧ Symbol.cls G.σ.toRingHom a = x := mem_F

theorem orderAt_mono : Antitone G.orderAt :=
  fun _ _ h => Filtration.down (W := G.F) (by omega)

theorem orderAt_mul (i j : ℤ) : G.orderAt i * G.orderAt j ≤ G.orderAt (i+j) :=
  (G.F_mul i.toNat j.toNat).trans (Filtration.down (W := G.F) (by omega))

def orderSpace (j : ℤ) : Submodule K G.T := (G.orderAt j).restrictScalars K

def higherOrder (j : ℤ) : Submodule K (G.orderSpace j) :=
  (G.orderSpace (j+1)).comap (G.orderSpace j).subtype

abbrev orderQuotient (j : ℤ) := G.orderSpace j ⧸ G.higherOrder j

def orderClass (j : ℤ) (x : G.T) (hx : x ∈ G.orderAt j) : G.orderQuotient j :=
  Submodule.Quotient.mk (⟨x,hx⟩ : G.orderSpace j)

theorem orderClass_zero_iff (j : ℤ) (x : G.T) (hx : x ∈ G.orderAt j) :
    G.orderClass j x hx = 0 ↔ x ∈ G.orderAt (j+1) :=
  Submodule.Quotient.mk_eq_zero _

theorem orderQuotient_negative {j : ℤ} (hj : j < 0) : Subsingleton (G.orderQuotient j) := by
  suffices ∀ x : G.orderQuotient j, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (G.higherOrder j) x
  apply (G.orderClass_zero_iff j x.val x.property).mpr
  rw [G.orderAt_nonpos (by omega)]
  exact Submodule.mem_top

theorem orderSpace_mem {q : ℕ} {x : G.T} : x ∈ G.orderSpace q ↔ x ∈ G.F q := by
  change x ∈ G.orderAt q ↔ _
  rw [orderAt_nat]

def toGrade (q : ℕ) : G.orderSpace q →ₗ[K] grade K G.F q where
  toFun x := ⟨term G.F q x.val (G.orderSpace_mem.mp x.property),
    (mem_grade K G.F).mpr ⟨_,_,rfl⟩⟩
  map_add' x y := Subtype.ext (term_add G.F (G.orderSpace_mem.mp x.property)
    (G.orderSpace_mem.mp y.property)).symm
  map_smul' c x := Subtype.ext (term_smul (G.orderSpace_mem.mp x.property) c
    (G.orderSpace_mem.mp (c • x).property)).symm

theorem toGrade_surjective (q : ℕ) : Function.Surjective (G.toGrade q) := by
  intro y
  obtain ⟨x,hx,he⟩ := (mem_grade K G.F).mp y.property
  exact ⟨⟨x,G.orderSpace_mem.mpr hx⟩,Subtype.ext he⟩

theorem higherOrder_eq (q : ℕ) : G.higherOrder q = LinearMap.ker (G.toGrade q) := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker,Subtype.ext_iff]
  change x.val ∈ G.orderAt (q+1) ↔ term G.F q _ (G.orderSpace_mem.mp x.property) = 0
  rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,G.orderAt_nat,term_eq_zero_iff]

def orderEquiv (q : ℕ) : G.orderQuotient q ≃ₗ[K] grade K G.F q :=
  (Submodule.quotEquivOfEq _ _ (G.higherOrder_eq q)).trans
    (LinearMap.quotKerEquivOfSurjective (G.toGrade q) (G.toGrade_surjective q))

theorem orderEquiv_class (q : ℕ) (x : G.T) (hx : x ∈ G.F q) :
    (G.orderEquiv q (G.orderClass q x (G.orderSpace_mem.mpr hx))).val = term G.F q x hx := by
  rfl

end AffineGroup
end
end CharTwo
