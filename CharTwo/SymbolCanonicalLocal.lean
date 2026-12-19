import CharTwo.SymbolCanonicalGrading

/-!
# Local cohomology is functorial for graded algebra isomorphisms

The comparison works in every local cohomological degree and every
internal degree. It intertwines multiplication by homogeneous elements
and the actions induced by automorphisms of the base algebras.
-/
namespace CharTwo.Canonical.GradingEquiv
noncomputable section
set_option autoImplicit false
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K S ℤ}
  {W : IndexedAlgebra K T ℤ} (d : GradingEquiv U V)

def cycleMap (n : ℕ) (j : ℤ) : cycles U n j →ₗ[K] cycles V n j :=
  (transport d.e (n+1)).restrict (fun _ hx => d.cycle_map hx)

def localMap (n : ℕ) (j : ℤ) : LocalCohomology U n j →ₗ[K] LocalCohomology V n j :=
  (boundaries U n j).liftQ ((cls V n j).comp (d.cycleMap n j)) (by
    intro x hx
    obtain ⟨y,hy,he⟩ := (mem_boundaries U x).mp hx
    apply (cls_zero_iff V _).mpr
    exact ⟨transport d.e n y, d.incoming_map hy, by rw [← transport_d, he]; rfl⟩)

theorem localMap_cls (n : ℕ) (j : ℤ) (x : cycles U n j) :
    d.localMap n j (cls U n j x) = cls V n j (d.cycleMap n j x) := rfl

theorem localMap_refl (n : ℕ) (j : ℤ) (x : LocalCohomology U n j) :
    (refl U).localMap n j x = x := by
  obtain ⟨x,rfl⟩ := cls_surjective U n j x
  exact congrArg (cls U n j) (Subtype.ext (transport_refl (n+1) x.val))

theorem localMap_trans (f : GradingEquiv V W) (n : ℕ) (j : ℤ) (x : LocalCohomology U n j) :
    (d.trans f).localMap n j x = f.localMap n j (d.localMap n j x) := by
  obtain ⟨x,rfl⟩ := cls_surjective U n j x
  exact congrArg (cls W n j) (Subtype.ext (transport_trans d.e f.e (n+1) x.val))

theorem localMap_left_inv (n : ℕ) (j : ℤ) (x : LocalCohomology U n j) :
    d.symm.localMap n j (d.localMap n j x) = x := by
  obtain ⟨x,rfl⟩ := cls_surjective U n j x
  exact congrArg (cls U n j) (Subtype.ext (transport_left_inv d.e (n+1) x.val))

def localEquiv (n : ℕ) (j : ℤ) : LocalCohomology U n j ≃ₗ[K] LocalCohomology V n j where
  __ := d.localMap n j
  invFun := d.symm.localMap n j
  left_inv := d.localMap_left_inv n j
  right_inv := d.symm.localMap_left_inv n j

theorem localMap_mul (n : ℕ) {i j p : ℤ} (a : U.space i) (h : i+j = p)
    (x : LocalCohomology U n j) :
    d.localMap n p (localMul n a h x) = localMul n (d.pieceEquiv i a) h (d.localMap n j x) := by
  obtain ⟨x,rfl⟩ := cls_surjective U n j x
  exact congrArg (cls V n p) (Subtype.ext (transport_smul d.e (n+1) a.val x.val))

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : G.AlgebraAction S}

theorem localMap_action (hx : Graded U X) (hy : Graded V Y)
    (h : ∀ g a, Y.act g (d.e a) = d.e (X.act g a)) (g : G.Point K)
    (n : ℕ) (j : ℤ) (x : LocalCohomology U n j) :
    d.localMap n j (hx.localAction g n j x) = hy.localAction g n j (d.localMap n j x) := by
  obtain ⟨x,rfl⟩ := cls_surjective U n j x
  exact congrArg (cls V n j) (Subtype.ext (transport_action d.e h g (n+1) x.val))

end
end CharTwo.Canonical.GradingEquiv
