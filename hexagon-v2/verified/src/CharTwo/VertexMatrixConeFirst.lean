import CharTwo.VertexMatrixConeRing

/-!
# The first Frobenius kernel in a faithful matrix representation

Vanishing of all entrywise squares of g - 1 is equivalent to the
relative first-kernel condition. The test algebra need not be reduced
or nontrivial.
-/
namespace CharTwo.AffineGroup.Representation
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S] {G : AffineGroup K A}

def squareKernel (K S : Type) [Field K] [CharP K 2] [CommRing S] [Algebra K S] : Ideal S where
  carrier := {x | x^2 = 0}
  zero_mem' := by change (0 : S)^2 = 0; rw [sq,zero_mul]
  add_mem' := by
    intro x y hx hy
    change (x+y)^2 = 0
    rw [add_sq K,show x^2 = 0 from hx,show y^2 = 0 from hy,zero_add]
  smul_mem' := by
    intro a x hx
    change (a*x)^2 = 0
    rw [mul_pow,show x^2 = 0 from hx,mul_zero]

theorem squareKernel_eq (x y : S) :
    Ideal.Quotient.mkₐ K (squareKernel K S) x = Ideal.Quotient.mkₐ K (squareKernel K S) y ↔
      x^2 = y^2 := by
  rw [←sub_eq_zero,←map_sub]
  change Ideal.Quotient.mk _ (x-y) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change (x-y)^2 = 0 ↔ _
  rw [sub_sq K,sub_eq_zero]

theorem inFirst_mod_squares (g : G.Point S) :
    G.InFirst g ↔ Point.extend (Ideal.Quotient.mkₐ K (squareKernel K S)) g = 1 := by
  let p := Ideal.Quotient.mkₐ K (squareKernel K S)
  change _ ↔ Point.extend p g = 1
  rw [←map_one (Point.extend (G := G) p)]
  constructor
  · intro h
    exact Point.ext (AlgHom.ext fun a => (squareKernel_eq _ _).mpr (h a))
  intro h a
  exact (squareKernel_eq _ _).mp
    (congrArg (fun y : G.Point (S ⧸ squareKernel K S) => y.eval a) h)

variable (V : G.Representation M) (b : Module.Basis ι K M) [Fintype ι] [DecidableEq ι]

theorem FaithfulOnTests.inFirst_iff {V : G.Representation M} (h : V.FaithfulOnTests)
    (g : G.Point S) :
    G.InFirst g ↔ (V.pointMatrix b S g).map (fun x => x^2) = 1 := by
  let p := Ideal.Quotient.mkₐ K (squareKernel K S)
  rw [inFirst_mod_squares,←(h.point_injective b).eq_iff,pointMatrix_extend,map_one]
  have e : (1 : Matrix ι ι S).map (fun x => x^2) = 1 :=
    Matrix.map_one _ (by rw [sq,zero_mul]) (one_pow _)
  rw [←e,←Matrix.map_one (n := ι) p (map_zero _) (map_one _)]
  rw [←Matrix.ext_iff,←Matrix.ext_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => squareKernel_eq _ _

def inMatrixFirst (u : Matrix.GeneralLinearGroup ι S) : Prop :=
  RingHom.ker (V.glCoordinates b).toRingHom ≤
      RingHom.ker (evalGL (K := K) u.val u.inv).toRingHom ∧
    u.val.map (fun x => x^2) = 1

theorem ClosedInGL.first_criterion {V : G.Representation M} {b : Module.Basis ι K M}
    (h : V.ClosedInGL b) (u : Matrix.GeneralLinearGroup ι S) :
    V.inMatrixFirst b u ↔ ∃ g : G.Point S, V.pointGL b S g = u ∧ G.InFirst g := by
  rw [inMatrixFirst,←h.gl_equations]
  constructor
  · rintro ⟨⟨g,rfl⟩,he⟩
    exact ⟨g,rfl,(h.faithful.inFirst_iff b _).mpr he⟩
  rintro ⟨g,rfl,hg⟩
  exact ⟨⟨g,rfl⟩,(h.faithful.inFirst_iff b _).mp hg⟩

end
end CharTwo.AffineGroup.Representation
