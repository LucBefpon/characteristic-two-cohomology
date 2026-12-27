import QuotAtlasImage

/-! On the original marking the untwist represents the same open functor
as the release's upper orbit at a shifted point. The map out of G is
smooth in the square-zero lifting convention, even for positive defect. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K A B C S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem shift_forward (s : G.Smooth) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (x : G.Point S) :
    (x.eval.comp (Y.orbitRoot y f s)).comp (row.squareRoot s).symm.toAlgHom =
      (x * (base S u)⁻¹).eval.comp (Y.reducedRight z).val := by
  apply AlgHom.ext
  intro a
  obtain ⟨b,rfl⟩ := (row.squareRoot s).surjective a
  rw [AlgHom.comp_apply,AlgEquiv.toAlgHom_apply,AlgEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (root_shift (f := f) s e x).symm b

theorem shift_back (s : G.Smooth) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (x : G.Point S) :
    (x.eval.comp (Y.reducedRight z).val).comp (row.squareRoot s).toAlgHom =
      (x * base S u).eval.comp (Y.orbitRoot y f s) := by
  have ht := root_shift (f := f) s e (x * base S u)
  rw [mul_inv_cancel_right] at ht
  exact ht

variable [Algebra.FiniteType K B] (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D)
    (Z : G.AlgebraAction C) (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))

include e Z hf he in
theorem test_shift (p : Untwist K C →ₐ[K] S) :
    Covers p (charts (Y.orbitRoot y f red.smooth)) ↔
      Covers (p.comp (row.squareRoot red.smooth).symm.toAlgHom)
        (charts (Y.reducedRight z).val) := by
  constructor
  · intro hp
    obtain ⟨T,_,_,l,x,hl,hx,_⟩ := (root_quotient red e row Z hf he).cover ⟨p,hp⟩
    apply hl.detect
    have hx' : l.comp p = x.eval.comp (Y.orbitRoot y f red.smooth) := congrArg Subtype.val hx
    rw [←AlgHom.comp_assoc,hx',shift_forward red.smooth e row]
    exact (Y.upper_charts z red).comp _
  · intro hp
    obtain ⟨T,_,_,l,x,hl,hx,_⟩ := (row.upper_quotient red).cover ⟨_,hp⟩
    apply hl.detect
    have hx' : l.comp (p.comp (row.squareRoot red.smooth).symm.toAlgHom) =
        x.eval.comp (Y.reducedRight z).val := congrArg Subtype.val hx
    have ht := shift_back red.smooth e row x
    rw [←hx',AlgHom.comp_assoc,AlgHom.comp_assoc,AlgEquiv.symm_comp] at ht
    rw [show l.comp p = _ from ht]
    exact (root_charts red e row Z hf he).comp _

include e Z hf he in
theorem same_open :
    ∃ k : ∀ (S : Type) [CommRing S] [Algebra K S],
      Test K (charts (Y.orbitRoot y f red.smooth)) S ≃ (Y.upperOpen z).obj S,
      (∀ {S : Type} [CommRing S] [Algebra K S] p,
        (k S p).val = p.val.comp (row.squareRoot red.smooth).symm.toAlgHom) ∧
      (∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
        (l : S →ₐ[K] T) p, k T (push l p) = (Y.upperOpen z).map l (k S p)) ∧
      ∀ {S : Type} [CommRing S] [Algebra K S] (x : G.Point S),
        k S ((parameter G (root_charts red e row Z hf he)).app x) =
          (Y.upperProjection z red).app (x * (base S u)⁻¹) := by
  let k (S : Type) [CommRing S] [Algebra K S] :
      Test K (charts (Y.orbitRoot y f red.smooth)) S ≃ (Y.upperOpen z).obj S := {
    toFun p := ⟨_, (test_shift red e row Z hf he p.val).mp p.property⟩
    invFun q := ⟨q.val.comp (row.squareRoot red.smooth).toAlgHom,by
      apply (test_shift red e row Z hf he _).mpr
      rw [AlgHom.comp_assoc,AlgEquiv.comp_symm]
      exact q.property⟩
    left_inv p := Subtype.ext (AlgHom.ext fun a => congrArg p.val
      ((row.squareRoot red.smooth).symm_apply_apply a))
    right_inv q := Subtype.ext (AlgHom.ext fun a => congrArg q.val
      ((row.squareRoot red.smooth).apply_symm_apply a)) }
  exact ⟨k,fun _ => rfl,fun _ _ => rfl,fun x => Subtype.ext (shift_forward red.smooth e row x)⟩

include e Z hf he in
theorem projection_smooth :
    (parameter G (root_charts red e row Z hf he)).Smooth := by
  obtain ⟨k,_,nat,km⟩ := same_open red e row Z hf he
  intro S T _ _ _ _ l hl hz x p h
  have hk := nat l p
  rw [show push l p = _ from h,km] at hk
  obtain ⟨w,hw,hw'⟩ := row.upperProjection_smooth red l hl hz
    (x * (base T u)⁻¹) (k S p) hk.symm
  refine ⟨w * base S u,?_,(k S).injective ?_⟩
  · change Point.extend l (w * base S u) = x
    change Point.extend l w = _ at hw
    rw [map_mul,hw,extend_base,inv_mul_cancel_right]
  rw [km,mul_inv_cancel_right]
  exact hw'

include e row Z hf he in
theorem target_smooth :
    (represented K (charts (Y.orbitRoot y f red.smooth))).Smooth := by
  obtain ⟨k,_,nat,_⟩ := same_open red e row Z hf he
  intro S T _ _ _ _ l hl hz p
  obtain ⟨q,hq⟩ := row.upper_smooth red l hl hz (k T p)
  refine ⟨(k S).symm q,(k T).injective ?_⟩
  change k T (push l _) = _
  rw [nat,Equiv.apply_symm_apply,hq]

#print axioms same_open
#print axioms projection_smooth
#print axioms target_smooth

end
end QuotAtlas
