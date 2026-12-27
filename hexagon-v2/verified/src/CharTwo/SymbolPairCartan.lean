import CharTwo.SymbolPairSections

/-!
# The monoid algebra and the algebra of sections

The direct sum is reindexed by the additive equivalence on self-dual
dominant weights. Pullback on functions gives the coefficient map.
This transports multiplication and both gradings at once.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

def restrictAlg {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (e : R ≃ₐ[K] S) (U : Subalgebra K R) (V : Subalgebra K S)
    (h : ∀ x, e x ∈ V ↔ x ∈ U) : U ≃ₐ[K] V where
  toFun x := ⟨e x.val,(h _).mpr x.property⟩
  invFun y := ⟨e.symm y.val,(h _).mp (by rw [e.apply_symm_apply];exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  commutes' a := Subtype.ext (e.commutes a)

namespace Alignment

variable {i} {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (b : F.Data) (d : J.Data) (s : G.Reductive) (t : H.Reductive)

def monoidAlgebra : AddMonoidAlgebra K d.Λ ≃ₐ[K] AddMonoidAlgebra K b.Λ :=
  AddMonoidAlgebra.domCongr K K (c.lambdaEquiv b d t)

omit [Algebra.FiniteType K A] in
theorem monoid_coeff (x : AddMonoidAlgebra K d.Λ) (l : d.Λ) :
    (c.monoidAlgebra b d t x).coeff (c.lambdaEquiv b d t l) = x.coeff l := by
  rw [monoidAlgebra,AddMonoidAlgebra.coeff_domCongr,AddEquiv.symm_apply_apply]

omit [Algebra.FiniteType K A] in
theorem monoid_single (l : d.Λ) (r : K) :
    c.monoidAlgebra b d t (AddMonoidAlgebra.single l r) =
      AddMonoidAlgebra.single (c.lambdaEquiv b d t l) r :=
  by rw [monoidAlgebra,AddMonoidAlgebra.domCongr_single]

def reindex : AddMonoidAlgebra (H.Point K → K) d.Λ ≃ₐ[K] AddMonoidAlgebra (G.Point K → K) b.Λ :=
  (AddMonoidAlgebra.mapAlgEquiv K d.Λ i.pullFunction).trans
    (AddMonoidAlgebra.domCongr K _ (c.lambdaEquiv b d t))

omit [Algebra.FiniteType K A] in
theorem reindex_coeff (x : AddMonoidAlgebra (H.Point K → K) d.Λ) (l : d.Λ) :
    (c.reindex b d t x).coeff (c.lambdaEquiv b d t l) = i.pullFunction (x.coeff l) := by
  rw [reindex,AlgEquiv.trans_apply,AddMonoidAlgebra.coeff_domCongr,AddEquiv.symm_apply_apply]
  exact AddMonoidAlgebra.coeff_mapAlgHom i.pullFunction.toAlgHom _ _

include s in
theorem reindex_iff (x : AddMonoidAlgebra (H.Point K → K) d.Λ) :
    c.reindex b d t x ∈ b.cartanFamily.sums ↔ x ∈ d.cartanFamily.sums := by
  change (∀ k : b.Λ, (c.reindex b d t x).coeff k ∈ b.nabla k.val) ↔
    (∀ l : d.Λ, x.coeff l ∈ d.nabla l.val)
  rw [(c.lambdaEquiv b d t).surjective.forall]
  exact forall_congr' fun l => by rw [c.reindex_coeff,c.lambdaEquiv_val,c.section_iff b d s t]

def cartan : d.Cartan ≃ₐ[K] b.Cartan :=
  restrictAlg (c.reindex b d t) _ _ (c.reindex_iff b d s t)

theorem cartan_coeff (x : d.Cartan) (l : d.Λ) :
    (c.cartan b d s t x).val.coeff (c.lambdaEquiv b d t l) = i.pullFunction (x.val.coeff l) :=
  c.reindex_coeff b d t _ _

theorem cartan_incl (l : d.Λ) (x : d.nabla l.val) :
    c.cartan b d s t (d.cartanFamily.incl l x) =
      b.cartanFamily.incl (c.lambdaEquiv b d t l) (c.sections b d s t l.val x) := by
  apply Subtype.ext
  change c.reindex b d t (AddMonoidAlgebra.single l x.val) =
    AddMonoidAlgebra.single _ (i.pullFunction x.val)
  change AddMonoidAlgebra.domCongr K (G.Point K → K) (c.lambdaEquiv b d t)
    (AddMonoidAlgebra.mapAlgHom d.Λ i.pullFunction.toAlgHom
      (AddMonoidAlgebra.single l x.val)) = _
  rw [AddMonoidAlgebra.mapAlgHom_single,AddMonoidAlgebra.domCongr_single]
  rfl

theorem cartan_piece (f : F.P → ℤ) (g : J.P → ℤ) (h : ∀ a, f (c.e a) = g a)
    (q : ℤ) (x : d.Cartan) :
    c.cartan b d s t x ∈ b.cartanPiece f q ↔ x ∈ d.cartanPiece g q := by
  change (∀ k : b.Λ, f k.val ≠ q → (c.cartan b d s t x).val.coeff k = 0) ↔
    (∀ l : d.Λ, g l.val ≠ q → x.val.coeff l = 0)
  rw [(c.lambdaEquiv b d t).surjective.forall]
  exact forall_congr' fun l => by
    rw [c.cartan_coeff,c.lambdaEquiv_val,h,← map_zero i.pullFunction,i.pullFunction.injective.eq_iff]

theorem cartan_height (q : ℤ) (x : d.Cartan) :
    c.cartan b d s t x ∈ b.cartanPiece b.height q ↔ x ∈ d.cartanPiece d.height q :=
  c.cartan_piece b d s t _ _ (c.height b d) q x

theorem cartan_degree (q : ℤ) (x : d.Cartan) :
    c.cartan b d s t x ∈ b.cartanPiece b.degree q ↔ x ∈ d.cartanPiece d.degree q :=
  c.cartan_piece b d s t _ _ (c.degree b d t) q x

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
