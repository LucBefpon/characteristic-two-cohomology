import CharTwo.VertexOrbitOpenCartesian

/-!
# A concrete coordinate ring for the affine fibre

The fibre ring is the quotient by the extension of the base point's
maximal ideal. Its universal property also compares it with the actual
tensor product and any other chosen affine pullback.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

variable (i : B →ₐ[K] A) (y : B →ₐ[K] K)

abbrev fiberIdeal := (RingHom.ker y.toRingHom).map i.toRingHom
abbrev fiberRing := A ⧸ fiberIdeal i y
abbrev fiberQuot := Ideal.Quotient.mkₐ K (fiberIdeal i y)

theorem fiberQuot_surjective : Function.Surjective (fiberQuot i y) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem fiberQuot_apply (b : B) :
    fiberQuot i y (i b) = algebraMap K (fiberRing i y) (y b) := by
  rw [←(fiberQuot i y).commutes,←i.commutes,←sub_eq_zero,←map_sub,←map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_map_of_mem
  change y (b - algebraMap K B (y b)) = 0
  rw [map_sub,y.commutes]
  exact sub_self _

theorem fieldMap (u v : K →ₐ[K] S) : u = v :=
  AlgHom.ext fun k => (u.commutes k).trans (v.commutes k).symm

theorem fiberCartesian :
    Cartesian i y (Algebra.ofId K (fiberRing i y)) (fiberQuot i y) := by
  refine ⟨AlgHom.ext fun b => (fiberQuot_apply i y b).symm,?_⟩
  intro W _ _ u v he
  have hk : fiberIdeal i y ≤ RingHom.ker v.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change v (i b) = 0
    exact (DFunLike.congr_fun he.symm b).trans
      ((congrArg u (show y b = 0 from hb)).trans (map_zero u))
  let g := Ideal.Quotient.liftₐ _ v (fun a ha => hk ha)
  exact ⟨g,⟨fieldMap _ _,rfl⟩,fun f hf => Ideal.Quotient.algHom_ext K hf.2⟩

variable {i y} {u : K →ₐ[K] S} {v : A →ₐ[K] S}

def Cartesian.fiberPoints (h : Cartesian i y u v) (T : Type) [CommRing T] [Algebra K T] :
    (S →ₐ[K] T) ≃ {p : A →ₐ[K] T // p.comp i = (Algebra.ofId K T).comp y} where
  toFun p := ⟨p.comp v,by
    change p.comp (v.comp i) = _
    rw [←h.square]
    exact congrArg (fun f => f.comp y) (fieldMap (p.comp u) (Algebra.ofId K T))⟩
  invFun q := (h.lift _ q.val q.property.symm).choose
  left_inv p := by
    symm
    have he : (Algebra.ofId K T).comp y = (p.comp v).comp i := by
      rw [←fieldMap (p.comp u) (Algebra.ofId K T)]
      exact congrArg (fun f => p.comp f) h.square
    exact (h.lift _ _ he).choose_spec.2 p ⟨fieldMap _ _,rfl⟩
  right_inv q := Subtype.ext (h.lift _ q.val q.property.symm).choose_spec.1.2

theorem Cartesian.fiberPoints_apply (h : Cartesian i y u v) (p : S →ₐ[K] T) :
    (h.fiberPoints T p).val = p.comp v := rfl

theorem Cartesian.fiberPoints_natural {W : Type} [CommRing W] [Algebra K W]
    (h : Cartesian i y u v) (p : S →ₐ[K] T) (f : T →ₐ[K] W) :
    (h.fiberPoints W (f.comp p)).val = f.comp (h.fiberPoints T p).val := rfl

theorem Cartesian.fiber_ext (h : Cartesian i y u v) {p q : S →ₐ[K] T}
    (e : p.comp v = q.comp v) : p = q :=
  (h.fiberPoints T).injective (Subtype.ext e)

def Cartesian.equiv {u' : K →ₐ[K] T} {v' : A →ₐ[K] T}
    (h : Cartesian i y u v) (k : Cartesian i y u' v') : S ≃ₐ[K] T := by
  let f := (h.lift _ _ k.square).choose
  let g := (k.lift _ _ h.square).choose
  have hf : f.comp v = v' := (h.lift _ _ k.square).choose_spec.1.2
  have hg : g.comp v' = v := (k.lift _ _ h.square).choose_spec.1.2
  apply AlgEquiv.ofAlgHom f g
  · apply k.fiber_ext
    change f.comp (g.comp v') = v'
    rw [hg,hf]
  apply h.fiber_ext
  change g.comp (f.comp v) = v
  rw [hf,hg]

end
end CharTwo.OrbitOpen
