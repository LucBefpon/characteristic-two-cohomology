import PhaseTwo.UpperFieldParam

/-!
# Split charts on the relative twist

Every ordinary split torus chart induces a chart on the relative twist.
The relation is proved on points over every test algebra before taking
a geometric flag. No square roots over the ground field are needed.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ} {σ : K ≃+* K}
variable [CharP K 2] {R : Type} [CommRing R] [Algebra K R]

def twistMap (f : G.SplitMap r) : G.frobeniusTwist.SplitMap r where
  hom S _ _ := (G.untwistPoint S).symm.toMonoidHom.comp (f.hom (Untwist K S))
  natural := by
    intro R S _ _ _ _ p t
    apply (G.untwistPoint S).injective
    change G.untwistPoint S (Point.extend p ((G.untwistPoint R).symm _)) =
      G.untwistPoint S ((G.untwistPoint S).symm _)
    rw [G.untwistPoint_natural,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact f.natural (Untwist.forward p) t

def twistChart (σ₀ : (splitTorus K r).Hom G) :
    (splitTorus K r).Hom G.frobeniusTwist := ofSplit (twistMap (asSplit σ₀))

theorem twistMap_frobenius (f : G.SplitMap r) (t : Fin r → Rˣ) :
    (twistMap f).hom R (t*t) = G.relativeFrobenius.point (f.hom R t) := by
  apply (G.untwistPoint R).injective
  change G.untwistPoint R ((G.untwistPoint R).symm (f.hom (Untwist K R) (t*t))) = _
  rw [MulEquiv.apply_symm_apply]
  let p : R →ₐ[K] Untwist K R := Relative.square K R
  have ht : (fun i => Units.map p.toRingHom.toMonoidHom (t i)) = t*t :=
    funext fun i => Units.ext (pow_two (t i : R))
  have h := f.natural p t
  rw [ht] at h
  rw [← h]
  exact Point.ext (AlgHom.ext fun a => (G.untwistPoint_frobenius _ a).symm)

theorem twistChart_frobenius (σ₀ : (splitTorus K r).Hom G) (t : Fin r → Rˣ) :
    (twistChart σ₀).point ⟨SplitMap.eval K (t*t)⟩ =
      G.relativeFrobenius.point (σ₀.point ⟨SplitMap.eval K t⟩) := by
  rw [twistChart,ofSplit_point,twistMap_frobenius,asSplit_point]

variable {L : Type} [Field L] [Algebra K L] {F : (G.extendField L).Flag}

theorem matches_twist {σ₀ : (splitTorus K F.rank).Hom G}
    (h : ∀ t, (σ₀.scalarExtension L).point (parameter K t) = F.T.τ t) :
    Matches F (twistChart σ₀) := by
  intro t
  apply (G.frobeniusTwist.restrictPoint L L).injective
  rw [← h,(twistChart σ₀).scalarExtension_point L,G.relativeFrobenius.scalarExtension_point L,
    σ₀.scalarExtension_point L,squared,parameter,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact twistChart_frobenius σ₀ t

end PhaseTwo.UpperField
