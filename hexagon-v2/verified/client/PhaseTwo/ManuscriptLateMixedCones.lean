import PhaseTwo.ManuscriptLateMixedTensor

/-! # Corollary 12.5, the reduced restricted cone of a direct product -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

attribute [local instance] tensor_finiteType
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem cones_domain (red : G.Reductive) (rh : H.Reductive) :
    IsDomain (G.Cone ⊗[K] H.Cone) := by
  obtain ⟨_,hp,_⟩ := reference_line red
  obtain ⟨_,hq,_⟩ := reference_line rh
  let := (Blocks.reductive red rh).domain
  exact Function.Injective.isDomain _ (tensor_injection hp hq)

theorem cones (red : G.Reductive) (rh : H.Reductive) :
    Nonempty ((prodGroup G H).Cone ≃ₐ[K] (G.Cone ⊗[K] H.Cone)) := by
  let := cones_domain red rh
  let P := prodGroup G H
  let l := fstHom G H
  let r := sndHom G H
  let f := (includeLeft : G.Cone →ₐ[K] G.Cone ⊗[K] H.Cone).comp G.polyD.restrict
  let g := (includeRight : H.Cone →ₐ[K] G.Cone ⊗[K] H.Cone).comp H.polyD.restrict
  let q := productMap l.pullN r.pullN
  obtain ⟨u,⟨hl,hr⟩,_⟩ := Product.tangent_pair G H f g
  have hu : P.polyD.equations ≤ RingHom.ker u := by
    rw [Product.lie_test,hl,hr]
    constructor
    · intro x hx
      change (includeLeft : G.Cone →ₐ[K] G.Cone ⊗[K] H.Cone) (G.polyD.restrict x) = (0 : G.Cone ⊗[K] H.Cone)
      rw [show G.polyD.restrict x = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hx),map_zero]
    intro x hx
    change (includeRight : H.Cone →ₐ[K] G.Cone ⊗[K] H.Cone) (H.polyD.restrict x) = (0 : G.Cone ⊗[K] H.Cone)
    rw [show H.polyD.restrict x = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hx),map_zero]
  let p : P.Cone →ₐ[K] G.Cone ⊗[K] H.Cone := Ideal.Quotient.liftₐ _ u fun x h => by
    obtain ⟨m,hm⟩ := h
    exact IsNilpotent.eq_zero ⟨m,(map_pow u x m).symm.trans (hu hm)⟩
  have ha (x : G.Q) : u (l.pullQ x) = G.polyD.restrict x ⊗ₜ[K] (1 : H.Cone) :=
    DFunLike.congr_fun hl x
  have hb (x : H.Q) : u (r.pullQ x) = (1 : G.Cone) ⊗ₜ[K] H.polyD.restrict x :=
    DFunLike.congr_fun hr x
  have ht : q.comp u = P.polyD.restrict := by
    apply (Product.tangent_pair G H (P.polyD.restrict.comp l.pullQ)
      (P.polyD.restrict.comp r.pullQ)).unique
    · constructor
      · apply AlgHom.ext
        intro x
        change productMap l.pullN r.pullN (u (l.pullQ x)) = _
        rw [ha,productMap_apply_tmul,map_one,mul_one]
        rfl
      apply AlgHom.ext
      intro x
      change productMap l.pullN r.pullN (u (r.pullQ x)) = _
      rw [hb,productMap_apply_tmul,map_one,one_mul]
      rfl
    exact ⟨rfl,rfl⟩
  have ht' : p.comp q = AlgHom.id K _ := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      obtain ⟨x,rfl⟩ := G.polyD.restrict_surjective a
      change p (productMap l.pullN r.pullN (G.polyD.restrict x ⊗ₜ[K] 1)) = _
      rw [productMap_apply_tmul,map_one,mul_one]
      exact ha x
    apply AlgHom.ext
    intro b
    obtain ⟨x,rfl⟩ := H.polyD.restrict_surjective b
    change p (productMap l.pullN r.pullN (1 ⊗ₜ[K] H.polyD.restrict x)) = _
    rw [productMap_apply_tmul,map_one,one_mul]
    exact hb x
  have hleft : Function.LeftInverse q p := by
    intro y
    obtain ⟨x,rfl⟩ := P.polyD.restrict_surjective y
    exact DFunLike.congr_fun ht x
  exact ⟨AlgEquiv.ofBijective p ⟨hleft.injective,fun y => ⟨q y,DFunLike.congr_fun ht' y⟩⟩⟩

end
end PhaseTwo.ManuscriptLate.Mixed
