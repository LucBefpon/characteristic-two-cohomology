import CharTwo.ExampleG2SL4Cone
import CharTwo.VertexOrbitOpenFlat

/-! # Example 11.5, the translation action on a free quadratic cone extension

For all test algebras the points of α₂ are the square-zero elements under
addition. The coordinate determines the action, including over nonreduced
tests. Faithful flatness and finite presentation give the covering condition.
-/

namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false

variable {K R S T D : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] [CommRing D] [Algebra K D]

/-- The fppf map, its displayed free basis and the two unique lifting
properties for translation by α₂. -/
structure AlphaTwoTorsor (p : R →ₐ[K] S) (u : S) : Prop where
  cover : OrbitOpen.Fppf p.toRingHom
  basis : letI := p.toRingHom.toAlgebra
          ∃ b : Module.Basis (Fin 2) R S, b 0 = 1 ∧ b 1 = u
  translate : ∀ {T : Type} [CommRing T] [Algebra K T] (q : S →ₐ[K] T) (t : T), t^2 = 0 →
    ∃! r : S →ₐ[K] T, r.comp p = q.comp p ∧ r u = q u + t
  difference : ∀ {T : Type} [CommRing T] [Algebra K T] (q r : S →ₐ[K] T),
    r.comp p = q.comp p → (r u - q u)^2 = 0

namespace AlphaTwoTorsor

variable {p : R →ₐ[K] S} {u : S} (h : AlphaTwoTorsor p u)

/-- Translation by a test point of α₂. -/
def act (q : S →ₐ[K] T) (t : T) (ht : t^2 = 0) : S →ₐ[K] T :=
  (h.translate q t ht).choose

theorem over (q : S →ₐ[K] T) (t : T) (ht : t^2 = 0) :
    (h.act q t ht).comp p = q.comp p :=
  (h.translate q t ht).choose_spec.1.1

theorem coord (q : S →ₐ[K] T) (t : T) (ht : t^2 = 0) :
    h.act q t ht u = q u + t :=
  (h.translate q t ht).choose_spec.1.2

theorem unique (q r : S →ₐ[K] T) (t : T) (ht : t^2 = 0)
    (hp : r.comp p = q.comp p) (hu : r u = q u + t) : r = h.act q t ht :=
  (h.translate q t ht).choose_spec.2 r ⟨hp,hu⟩

theorem act_zero (q : S →ₐ[K] T) : h.act q 0 (by simp) = q :=
  (h.unique q q _ _ rfl (add_zero _).symm).symm

theorem act_add [CharP K 2] (q : S →ₐ[K] T) (s t : T) (hs : s^2 = 0) (ht : t^2 = 0) :
    h.act (h.act q s hs) t ht =
      h.act q (s+t) (by rw [AffineGroup.add_sq K,hs,ht,zero_add]) :=
  h.unique _ _ _ _ ((h.over _ _ _).trans (h.over _ _ _)) (by rw [h.coord,h.coord,add_assoc])

theorem natural (f : T →ₐ[K] D) (q : S →ₐ[K] T) (t : T) (ht : t^2 = 0) :
    f.comp (h.act q t ht) = h.act (f.comp q) (f t) (by rw [← map_pow,ht,map_zero]) := by
  apply h.unique
  · exact congrArg f.comp (h.over q t ht)
  · rw [AlgHom.comp_apply,h.coord,map_add,AlgHom.comp_apply]

/-- The comparison map is a bijection on every test fibre. -/
theorem comparison (q r : S →ₐ[K] T) (hr : r.comp p = q.comp p) :
    ∃! t : {t : T // t^2 = 0}, h.act q t.val t.property = r := by
  refine ⟨⟨r u - q u,h.difference q r hr⟩,(h.unique q r _ _ hr (add_sub_cancel _ _).symm).symm,?_⟩
  intro t ht
  apply Subtype.ext
  change t.val = r u - q u
  rw [← ht,h.coord,add_sub_cancel_left]

end AlphaTwoTorsor

variable [CharP K 2]

private theorem translation_lift (p : R →ₐ[K] S) (u : S) (c : R) (hu : u^2 = p c)
    (span : ∀ x : S, ∃ a b : R, x = p a + p b * u)
    (indep : ∀ a b : R, p a + p b * u = 0 → a = 0 ∧ b = 0)
    (q : S →ₐ[K] T) (t : T) (ht : t^2 = 0) :
    ∃! r : S →ₐ[K] T, r.comp p = q.comp p ∧ r u = q u + t := by
  have hex := span
  choose a b hab using hex
  let v := q u + t
  let f (x : S) := q (p (a x)) + q (p (b x)) * v
  have hf (i j : R) : f (p i + p j * u) = q (p i) + q (p j) * v := by
    let x := p i + p j * u
    have hz : p (a x - i) + p (b x - j) * u = 0 := by
      rw [map_sub,map_sub,sub_mul]
      exact (show p (a x) - p i + (p (b x) * u - p j * u) =
        p (a x) + p (b x) * u - x by dsimp only [x]; ring).trans (sub_eq_zero.mpr (hab x).symm)
    obtain ⟨ha,hb⟩ := indep _ _ hz
    change q (p (a x)) + q (p (b x)) * v = _
    rw [sub_eq_zero.mp ha,sub_eq_zero.mp hb]
  have hp (i : R) : f (p i) = q (p i) := by
    simpa only [map_zero,zero_mul,add_zero] using hf i 0
  have hv : q (p c) = v^2 := by
    rw [← hu,map_pow,show v = q u + t from rfl,AffineGroup.add_sq K,ht,add_zero]
  let r : S →ₐ[K] T :=
    { toFun := f
      map_zero' := by simpa only [map_zero] using hp 0
      map_one' := by simpa only [map_one] using hp 1
      commutes' := fun k => by simpa only [AlgHom.commutes] using hp (algebraMap K R k)
      map_add' := by
        intro x y
        obtain ⟨i,j,rfl⟩ := span x
        obtain ⟨k,l,rfl⟩ := span y
        have e : p i + p j * u + (p k + p l * u) = p (i+k) + p (j+l) * u := by
          rw [map_add,map_add,add_mul]; ring
        rw [e,hf,hf,hf]
        simp only [map_add]
        ring
      map_mul' := by
        intro x y
        obtain ⟨i,j,rfl⟩ := span x
        obtain ⟨k,l,rfl⟩ := span y
        have e : (p i + p j * u) * (p k + p l * u) =
            p (i*k + j*l*c) + p (i*l+j*k) * u := by
          simp only [map_add,map_mul,← hu]
          ring
        rw [e,hf,hf,hf]
        simp only [map_add,map_mul,hv]
        ring }
  have hbase : r.comp p = q.comp p := AlgHom.ext hp
  have hcoord : r u = q u + t := by
    change f u = v
    simpa only [map_zero,map_one,one_mul,zero_add] using hf 0 1
  refine ⟨r,⟨hbase,hcoord⟩,?_⟩
  rintro r' ⟨hbase',hcoord'⟩
  have he (i : R) : r' (p i) = r (p i) := DFunLike.congr_fun (hbase'.trans hbase.symm) i
  apply AlgHom.ext
  intro x
  obtain ⟨i,j,rfl⟩ := span x
  rw [map_add,map_mul,map_add,map_mul,hcoord,hcoord',he,he]

theorem alphaTwo_of_quadratic [IsNoetherianRing R] [Nontrivial S]
    (p : R →ₐ[K] S) (u : S) (c : R) (hu : u^2 = p c)
    (span : ∀ x : S, ∃ a b : R, x = p a + p b * u)
    (indep : ∀ a b : R, p a + p b * u = 0 → a = 0 ∧ b = 0) :
    AlphaTwoTorsor p u := by
  let := p.toRingHom.toAlgebra
  let b := freeBasisFin2 p.toRingHom u span indep
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  refine ⟨⟨OrbitOpen.faithful_of_free,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩,
    ⟨b,freeBasisFin2_zero _ _ _ _,freeBasisFin2_one _ _ _ _⟩,
    fun q t ht => translation_lift p u c hu span indep q t ht,?_⟩
  intro T _ _ q r hr
  rw [AffineGroup.sub_sq K,← map_pow,← map_pow,hu,sub_eq_zero]
  exact DFunLike.congr_fun hr c

end
end PhaseTwo.ManuscriptLate
