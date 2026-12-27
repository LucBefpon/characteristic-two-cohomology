import CharTwo.VertexOrbitOpenSupport
import CharTwo.VertexOrbitTranslate

/-!
Change the Borel-open representative back to the prescribed base point.
Only the identity of *functions on the reduced group* is obtained by
cancelling squares. The fibre calculation itself works over arbitrary rings.
-/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K A B C S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing S] [Algebra K S] {G : AffineGroup K A}
    {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}

abbrev reduced (Y : G.AlgebraAction B) (y : B →ₐ[K] K) : G.SubgroupEquations :=
  (Hull.immersion (Y.stabilizer y)).equations

theorem reduced_ideal (Y : G.AlgebraAction B) (y : B →ₐ[K] K) :
    (reduced Y y).ideal = Hull.ideal (Y.stabilizer y) :=
  Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem

theorem reduced_radical [IsAlgClosed K] [Algebra.FiniteType K A]
    (Y : G.AlgebraAction B) (y : B →ₐ[K] K) :
    (reduced Y y).ideal = (Y.schemeStabilizer y).ideal.radical :=
  (reduced_ideal Y y).trans (Y.stabilizer_radical y).symm

theorem reduced_translate (e : z = y.comp (Y.act u⁻¹)) {x : G.Point S}
    (h : x ∈ (reduced Y y).points S) :
    base S u * x * (base S u)⁻¹ ∈ (reduced Y z).points S := by
  rw [SubgroupEquations.test,reduced_ideal] at h ⊢
  intro a ha
  have hc : (conjugate u⁻¹).pull a ∈ Hull.ideal (Y.stabilizer y) := by
    intro t ht
    change ((conjugate u⁻¹).point t).eval a = 0
    rw [conjugate_point,base_inv,inv_inv]
    exact ha _ (stabilizer_translate e ht)
  have hv : ((conjugate u⁻¹).point x).eval a = 0 := h hc
  rwa [conjugate_point,base_inv,inv_inv] at hv

theorem reduced_conjugate (e : z = y.comp (Y.act u⁻¹)) (x : G.Point S) :
    base S u * x * (base S u)⁻¹ ∈ (reduced Y z).points S ↔ x ∈ (reduced Y y).points S := by
  refine ⟨fun h => ?_, reduced_translate e⟩
  have k : y = z.comp (Y.act (u⁻¹)⁻¹) := by
    rw [e,inv_inv,AlgHom.comp_assoc,←Y.act_mul,inv_mul_cancel,Y.act_one]
    rfl
  have ht := reduced_translate k h
  rwa [base_inv,inv_inv,←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul,
    inv_mul_cancel_right] at ht

theorem right_eval (u : G.Point K) (x : G.Point S) (a : A) :
    x.eval (G.rightPull u a) = (x * base S u).eval a := by
  change (Point.extend x.eval (G.generic * base A u)).eval a = _
  rw [map_mul,extend_generic,extend_base]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem root_translate (s : G.Smooth) (e : z = y.comp (Y.act u⁻¹)) (a : Untwist K C) :
    Y.orbitRoot z f s a = G.rightPull u (Y.orbitRoot y f s a) := by
  let := G.coordinate_char
  let := s.reduced
  apply frobenius_inj A 2
  rw [frobenius_def,frobenius_def,←map_pow (G.rightPull u),orbitRoot_sq,orbitRoot_sq]
  exact orbitAt_translate e _

theorem root_shift (s : G.Smooth) (e : z = y.comp (Y.act u⁻¹)) (x : G.Point S) :
    (x * (base S u)⁻¹).eval.comp (Y.orbitRoot z f s) = x.eval.comp (Y.orbitRoot y f s) := by
  apply AlgHom.ext
  intro a
  rw [AlgHom.comp_apply,root_translate s e,right_eval,inv_mul_cancel_right]
  rfl

variable [Algebra.FiniteType K B]

theorem row_fibres (red : G.Reductive) (row : Y.OrbitRow z f F D) (x t : G.Point S) :
    x.eval.comp (Y.orbitRoot z f red.smooth) = t.eval.comp (Y.orbitRoot z f red.smooth) ↔
      x⁻¹ * t ∈ (reduced Y z).points S := by
  unfold reduced
  rw [←row.quotient_reduction red,←relation,cover_orbit]
  constructor
  · intro h
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := (row.squareRoot red.smooth).surjective a
    exact DFunLike.congr_fun h b
  · intro h
    exact congrArg (fun p => AlgHom.comp p (row.squareRoot red.smooth).toAlgHom) h

/-- The coset relation for the original orbit map, including nilpotent tests. -/
theorem fibres (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (x t : G.Point S) :
    x.eval.comp (Y.orbitRoot y f red.smooth) = t.eval.comp (Y.orbitRoot y f red.smooth) ↔
      x⁻¹ * t ∈ (reduced Y y).points S := by
  rw [←root_shift red.smooth e x,←root_shift red.smooth e t,row_fibres red row,
    mul_inv_rev,inv_inv,←mul_assoc,mul_assoc (base S u) x⁻¹ t,reduced_conjugate e]

#print axioms reduced_radical
#print axioms fibres

end
end QuotAtlas
