import PhaseTwo.ManuscriptEmbeddingLiftAverage

/-!
# A regular family of lifts on the covering group
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


open CharTwo.Bar.FiniteGroup
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : G.Point K → V}

variable {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Regular.pull (hf : Regular f) (π : H.Hom G) :
    Regular (fun g => f (π.point g)) := by
  obtain ⟨S,hS⟩ := hf.expand
  refine Regular.of_sum S Prod.fst (fun i => π.pull i.2) (fun g => ?_)
  rw [hS]
  exact Finset.sum_congr rfl fun i _ => rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Regular.moving (hf : Regular f) (X : G.Representation V) :
    Regular (fun g => X.onPoints g (f g⁻¹)) := by
  obtain ⟨S,hS⟩ := hf.expand
  simp_rw [hS,map_sum,map_smul,Point.inv_eval]
  exact Regular.sum S _ (fun i => (Regular.orbit X i.1).smul (G.σ i.2))

def lift (X : G.AlgebraAction R) (Y : G.AlgebraAction S) (l : S →ₗ[K] R)
    (z : S) (g : G.Point K) : R := X.act g (l (Y.act g⁻¹ z))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem family (X : G.AlgebraAction R) (Y : G.AlgebraAction S) (l : S →ₗ[K] R) (z : S) :
    Regular (lift X Y l z) := by
  have hf := ((Regular.orbit Y.rep z).map l).moving X.rep
  simp_rw [AlgebraAction.act_rep] at hf
  exact hf

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem lift_image {p : R →ₐ[K] S} (he : X.Equivariant Y p) {l : S →ₗ[K] R}
    (hl : ∀ x, p (l x) = x) (z : S) (g : G.Point K) : p (lift X Y l z g) = z := by
  rw [lift,←he.on_act,hl,←AlgHom.comp_apply,←Y.act_mul,mul_inv_cancel,Y.act_one,AlgHom.id_apply]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem lift_translate (X : G.AlgebraAction R) (l : S →ₗ[K] R) {z : S}
    {t : G.Point K} (ht : Y.act t z = z) (g : G.Point K) :
    lift X Y l z (t*g) = X.act t (lift X Y l z g) := by
  have hv : Y.act t⁻¹ z = z := by
    have hh := congrArg (Y.act t⁻¹) ht
    rw [←AlgHom.comp_apply,←Y.act_mul,inv_mul_cancel,Y.act_one,AlgHom.id_apply] at hh
    exact hh.symm
  rw [lift,lift,mul_inv_rev,Y.act_mul,AlgHom.comp_apply,hv,X.act_mul,AlgHom.comp_apply]

end
end PhaseTwo.ManuscriptEmbedding.Lift
