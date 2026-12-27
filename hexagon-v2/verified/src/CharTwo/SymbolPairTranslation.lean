import CharTwo.SymbolPairIntrinsic

/-!
# Right translation on the Cartan algebra

For an arbitrary isomorphism and a transporter g matching the pairs,
the right-translation formula f(x) ↦ f(i(x) g) intertwines the action
of the original group. It transports the actual algebra of sections
with both integer gradings.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction S} {Y : H.AlgebraAction R} {u : R ≃ₐ[K] S}

def actEquiv (Y : H.AlgebraAction R) (g : H.Point K) : R ≃ₐ[K] R :=
  AlgEquiv.ofAlgHom (Y.act g) (Y.act g⁻¹)
    (by rw [←Y.act_mul,mul_inv_cancel,Y.act_one])
    (by rw [←Y.act_mul,inv_mul_cancel,Y.act_one])

theorem act_comp (Y : H.AlgebraAction R) (g h : H.Point K) (x : R) :
    Y.act g (Y.act h x) = Y.act (g*h) x :=
  (DFunLike.congr_fun (Y.act_mul g h) x).symm

variable {i}

theorem Intertwines.adjust_alg (h : i.Intertwines X.rep Y.rep u.toLinearEquiv)
    (g : H.Point K) : (i.thenIso (inner g)).Intertwines X.rep Y.rep
      ((actEquiv Y g).trans u).toLinearEquiv := by
  intro x v
  rw [X.act_rep,Y.act_rep]
  change X.act x (u (Y.act g v)) =
    u (Y.act g (Y.act ((conjugate g).point (i.hom.point x)) v))
  rw [h.act,conjugate_at,act_comp,act_comp,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

namespace Alignment
variable {F : G.Flag} {J : H.Flag} {g : H.Point K} (c : (i.thenIso (inner g)).Alignment F J)
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (b : F.Data) (d : J.Data) (s : G.Reductive) (t : H.Reductive)
    (D : H.AlgebraAction d.Cartan) (hd : d.Translates D)

def rightCartan : d.Cartan ≃ₐ[K] b.Cartan :=
  (actEquiv D g⁻¹).trans (c.cartan b d s t)

include hd in
theorem rightCartan_coeff (x : d.Cartan) (l : d.Λ) (y : G.Point K) :
    (c.rightCartan b d s t D x).val.coeff (c.lambdaEquiv b d t l) y =
      x.val.coeff l (i.hom.point y*g) := by
  change (c.cartan b d s t (D.act g⁻¹ x)).val.coeff _ _ = _
  rw [c.cartan_coeff,pullFunction_apply,hd]
  change x.val.coeff l ((g⁻¹)⁻¹*(conjugate g).point (i.hom.point y)) = _
  rw [conjugate_at,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

include hd in
theorem rightCartan_intertwines {Z : G.AlgebraAction b.Cartan} (hb : b.Translates Z) :
    i.Intertwines Z.rep D.rep (c.rightCartan b d s t D).toLinearEquiv := by
  intro y x
  rw [Z.act_rep,D.act_rep]
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  obtain ⟨l,rfl⟩ := (c.lambdaEquiv b d t).surjective l
  funext z
  change (Z.act y (c.rightCartan b d s t D x)).val.coeff (c.lambdaEquiv b d t l) z =
    (c.rightCartan b d s t D (D.act (i.hom.point y) x)).val.coeff (c.lambdaEquiv b d t l) z
  rw [hb,c.rightCartan_coeff b d s t D hd,c.rightCartan_coeff b d s t D hd,hd,
    map_mul,map_inv,mul_assoc]

include hd in
theorem rightCartan_piece (f : F.P → ℤ) (k : J.P → ℤ) (h : ∀ a, f (c.e a) = k a)
    (q : ℤ) (x : d.Cartan) :
    c.rightCartan b d s t D x ∈ b.cartanPiece f q ↔ x ∈ d.cartanPiece k q := by
  change c.cartan b d s t (D.act g⁻¹ x) ∈ _ ↔ _
  rw [c.cartan_piece b d s t f k h]
  have hm (g : H.Point K) (x : d.Cartan) (hx : x ∈ d.cartanPiece k q) :
      D.act g x ∈ d.cartanPiece k q := by
    intro l hl
    funext y
    rw [hd,hx l hl]
    rfl
  refine ⟨fun hx => ?_,hm _ _⟩
  have he := hm g _ hx
  rw [act_comp,mul_inv_cancel,D.act_one,AlgHom.id_apply] at he
  exact he

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
