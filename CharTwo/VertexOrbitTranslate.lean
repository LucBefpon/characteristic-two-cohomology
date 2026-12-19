import CharTwo.VertexOrbitGeometry

/-!
# Moving the orbit base point inside the chosen Borel

A change by u on the left of y precomposes the orbit with right
translation by u on G. This transfers the lower bound on squares even
though the two right stabilizers are conjugate subgroups.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B C S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing S] [Algebra K S] {G : AffineGroup K A}

namespace AlgebraAction
variable {X : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] X.firstInvariants} {F : G.Flag}

theorem orbitAt_translate (e : z = y.comp (X.act u⁻¹)) (b : B) :
    X.orbitAt z b = G.rightPull u (X.orbitAt y b) := by
  have h := X.orbitAt_comp y (G.generic * base A u)
  rw [mul_inv_rev,←base_inv,point_mul,point_at,←e] at h
  exact (DFunLike.congr_fun h b).symm

theorem BorelDetects.translate (h : X.BorelDetects y F)
    (hu : u ∈ F.plus) (e : z = y.comp (X.act u⁻¹)) : X.BorelDetects z F := by
  intro b hb
  apply h b
  intro g hg
  have hv := hb _ (F.plus.mul_mem hg (F.plus.inv_mem hu))
  rw [orbitAt_translate e] at hv
  change G.regular (G.regularR u (X.orbitAt y b)) (g*u⁻¹) = 0 at hv
  rw [G.regular_right,inv_mul_cancel_right] at hv
  exact hv

theorem stabilizer_translate (e : z = y.comp (X.act u⁻¹))
    {g : G.Point K} (hg : g ∈ X.stabilizer y) : u*g*u⁻¹ ∈ X.stabilizer z := by
  rw [X.mem_stabilizer,e,AlgHom.comp_assoc,←X.act_mul,←mul_assoc,inv_mul_cancel_left,
    X.act_mul,←AlgHom.comp_assoc,(X.mem_stabilizer _ _).mp hg]

theorem rightInvariant_translate (e : z = y.comp (X.act u⁻¹))
    {a : A} (ha : a ∈ G.rightInvariants (X.stabilizer z)) :
    G.rightPull u⁻¹ a ∈ G.rightInvariants (X.stabilizer y) := by
  intro g hg
  have he := congrArg (G.rightPull u⁻¹) (ha _ (stabilizer_translate e hg))
  rw [←AlgHom.comp_apply,←G.rightPull_mul,←mul_assoc,inv_mul_cancel_left,G.rightPull_mul] at he
  exact he

theorem OrbitBounds.translate (h : X.OrbitBounds y f)
    (e : z = y.comp (X.act u⁻¹)) : X.OrbitBounds z f := by
  have cancel (v : G.Point K) (a : A) : G.rightPull v (G.rightPull v⁻¹ a) = a := by
    rw [←AlgHom.comp_apply,←G.rightPull_mul,mul_inv_cancel,G.rightPull_one]; rfl
  have move (x : C) : X.pullOrbit z f x = G.rightPull u (X.pullOrbit y f x) :=
    orbitAt_translate e _
  constructor
  · intro x x' he
    apply h.detect
    rw [move,move] at he
    have undo (a : A) : G.rightPull u⁻¹ (G.rightPull u a) = a := by
      simpa only [inv_inv] using cancel u⁻¹ a
    exact (undo _).symm.trans ((congrArg (G.rightPull u⁻¹) he).trans (undo _))
  intro a ha
  obtain ⟨x,hx⟩ := (AlgHom.mem_range _).mp (h.lower _ (rightInvariant_translate e ha))
  apply (AlgHom.mem_range _).mpr
  exact ⟨x,by rw [move,hx,map_pow,cancel]⟩

/-- Change from any one realization of the source algebra to an isomorphic one. -/
theorem OrbitBounds.precompose {R : Type} [CommRing R] [Algebra K R]
    (h : X.OrbitBounds y f) (e : R ≃ₐ[K] C) :
    X.OrbitBounds y (f.comp e.toAlgHom) := by
  constructor
  · exact h.detect.comp e.injective
  intro a ha
  obtain ⟨x,hx⟩ := (AlgHom.mem_range _).mp (h.lower _ ha)
  obtain ⟨w,rfl⟩ := e.surjective x
  exact ⟨w,hx⟩

end AlgebraAction
end
end CharTwo.AffineGroup
