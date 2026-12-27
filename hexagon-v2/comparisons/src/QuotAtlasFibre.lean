import QuotAtlasFibreRing

/-! Representability of the pointed fibre in the untwisted coordinates.
The lower open criterion forces membership in the upper open. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {j : R →ₐ[K] A} {σ : B →ₐ[K] R} {n : ℕ}
    {hc : Covers j (charts j)} {hd : Covers (Y.orbitAt y) (charts (Y.orbitAt y))}
    {q : Morphism (represented K (charts j)) (orbit Y y)}

theorem projection_unit (hd : Covers (Y.orbitAt y) (charts (Y.orbitAt y))) :
    ((projection Y y hd).app (1 : G.Point S)).val = (Algebra.ofId K S).comp y := by
  rw [←map_one (Point.extend (Algebra.ofId K S))]
  exact congrArg (fun p => (Algebra.ofId K S).comp p) (show G.ε.comp (Y.orbitAt y) = y from
    AlgHom.ext (Y.orbit_counit y))

def fibreAsMaps (hd : Covers (Y.orbitAt y) (charts (Y.orbitAt y))) (h : FiniteCover q σ n)
    (S : Type) [CommRing S] [Algebra K S] :
    (fiber q (projection Y y hd)).obj S ≃
      {p : R →ₐ[K] S // p.comp σ = (Algebra.ofId K S).comp y} where
  toFun x := ⟨x.val.val,(h.pull x.val).symm.trans
    ((congrArg Subtype.val x.property).trans (projection_unit hd))⟩
  invFun p := by
    have hh := p.property.trans (projection_unit (S := S) hd).symm
    have hp : Covers p.val (charts j) := (h.opens p.val).mp (by
      rw [hh]
      exact ((projection Y y hd).app (1 : G.Point S)).property)
    exact ⟨⟨p.val,hp⟩,Subtype.ext ((h.pull ⟨p.val,hp⟩).trans hh)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fibreSpec (hd : Covers (Y.orbitAt y) (charts (Y.orbitAt y))) (h : FiniteCover q σ n)
    (S : Type) [CommRing S] [Algebra K S] :
    (fiberRing σ y →ₐ[K] S) ≃ (fiber q (projection Y y hd)).obj S :=
  ((fiberCartesian σ y).fiberPoints S).trans (fibreAsMaps hd h S).symm

theorem fibreSpec_natural (hd : Covers (Y.orbitAt y) (charts (Y.orbitAt y)))
    (h : FiniteCover q σ n) (p : fiberRing σ y →ₐ[K] S) (l : S →ₐ[K] T) :
    fibreSpec hd h T (l.comp p) = (fiber q (projection Y y hd)).map l (fibreSpec hd h S p) := rfl

theorem fibreSpec_origin (e : q.comp (parameter G hc) = projection Y y hd)
    (hj : j.comp σ = Y.orbitAt y) (h : FiniteCover q σ n) :
    fibreSpec hd h S ((Algebra.ofId K S).comp (augmentation hj)) = fiberPoint e S := by
  apply Subtype.ext
  apply Subtype.ext
  change (Algebra.ofId K S).comp ((augmentation hj).comp (fiberQuot σ y)) =
    (1 : G.Point S).eval.comp j
  rw [augmentation_comp,←map_one (Point.extend (Algebra.ofId K S))]
  rfl

def fibresAsTuples (hd : Covers (Y.orbitAt y) (charts (Y.orbitAt y)))
    (h : FiniteCover q σ (2^n)) (v : Truncated.Model K n ≃ₐ[K] fiberRing σ y)
    (S : Type) [CommRing S] [Algebra K S] :
    (fiber q (projection Y y hd)).obj S ≃ Truncated.Tuple S n :=
  (fibreSpec hd h S).symm.trans (Truncated.fiberPoints v S)

theorem fibreTuple_natural (hd : Covers (Y.orbitAt y) (charts (Y.orbitAt y)))
    (h : FiniteCover q σ (2^n)) (v : Truncated.Model K n ≃ₐ[K] fiberRing σ y)
    (l : S →ₐ[K] T) (x : (fiber q (projection Y y hd)).obj S) :
    fibresAsTuples hd h v T ((fiber q (projection Y y hd)).map l x) =
      Truncated.mapTuple l (fibresAsTuples hd h v S x) := by
  obtain ⟨p,rfl⟩ := (fibreSpec hd h S).surjective x
  rw [←fibreSpec_natural]
  simp only [fibresAsTuples,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact Truncated.fiberPoints_natural v l p

theorem fibreTuple_origin (e : q.comp (parameter G hc) = projection Y y hd)
    (hj : j.comp σ = Y.orbitAt y) (h : FiniteCover q σ (2^n))
    {v : Truncated.Model K n ≃ₐ[K] fiberRing σ y}
    (hv : (augmentation hj).comp v.toAlgHom = Truncated.origin K n) :
    fibresAsTuples hd h v S (fiberPoint e S) = Truncated.zeroTuple S n := by
  rw [←fibreSpec_origin e hj h]
  simp only [fibresAsTuples,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact Truncated.fiberPoints_origin hv

#print axioms fibreSpec_natural
#print axioms fibreSpec_origin
#print axioms fibreTuple_natural
#print axioms fibreTuple_origin

end
end QuotAtlas
