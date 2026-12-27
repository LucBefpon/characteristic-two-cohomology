import PhaseTwo.MultiplicityIdeals
import PhaseTwo.MultiplicityLeading

/-!
# The degreewise Hilbert recurrence for a homogeneous equation

Multiplication by a form of degree i compares the quotient by the
equation with the quotient by its annihilator, shifted by i.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

theorem finrank_sup_range {U V : Type} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Module.Finite K U] [Module.Finite K V]
    (p : Submodule K V) (f : U →ₗ[K] V) :
    finrank K (p ⊔ f.range : Submodule K V) + finrank K (p.comap f) =
      finrank K p + finrank K U := by
  let q := p ⊔ f.range
  have hr : (p.mkQ.domRestrict q).range = (p.mkQ.comp f).range := by
    ext y
    constructor
    · rintro ⟨⟨v,hv⟩,rfl⟩
      obtain ⟨u,hu,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
      refine ⟨x,?_⟩
      change p.mkQ (f x) = p.mkQ (u + f x)
      have hz : p.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
      rw [map_add,hz,zero_add]
    rintro ⟨x,rfl⟩
    exact ⟨⟨f x,Submodule.mem_sup_right ⟨x,rfl⟩⟩,rfl⟩
  have h₁ := (p.mkQ.domRestrict q).finrank_range_add_finrank_ker
  have h₂ := (p.mkQ.comp f).finrank_range_add_finrank_ker
  rw [hr,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe (show p ≤ q from le_sup_left)).finrank_eq] at h₁
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at h₂
  change finrank K q + _ = _
  omega

variable {m : Ideal R} {i j : ℕ} {x : Tangent m} {I J : Ideal (Tangent m)}

def relations (K : Type) [Field K] [Algebra K R] (I : Ideal (Tangent m)) (j : ℕ) :
    Submodule K (piece K m j) :=
  (I.restrictScalars K).comap (piece K m j).subtype

theorem mem_relations (y : piece K m j) : y ∈ relations K I j ↔ y.val ∈ I := Iff.rfl

def layer (K : Type) [Field K] [Algebra K R] (I : Ideal (Tangent m)) : Sequence :=
  fun j => (finrank K (piece K m j) : ℤ) - finrank K (relations K I j)

def times (hx : x ∈ piece K m i) (j : ℕ) : piece K m j →ₗ[K] piece K m (i+j) :=
  ((LinearMap.mulLeft K x).domRestrict (piece K m j)).codRestrict _
    (fun y => mul_piece hx y.property)

theorem times_comap (I : Ideal (Tangent m)) (hx : x ∈ piece K m i) (j : ℕ) :
    (relations K I (i+j)).comap (times hx j) = relations K (colon I x) j := by
  ext y
  rw [Submodule.mem_comap,mem_relations,mem_relations,mem_colon]
  rfl

theorem times_range (hI : Graded I) (hx : x ∈ piece K m i) (j : ℕ) :
    relations K (plus I x) (i+j) = relations K I (i+j) ⊔ (times hx j).range := by
  ext y
  rw [mem_relations,mem_plus,Submodule.mem_sup]
  constructor
  · rintro ⟨b,hb,z,hbz⟩
    refine ⟨⟨_,project_piece (i+j) b⟩,hI _ hb _,_,
      ⟨⟨_,project_piece j z⟩,rfl⟩,Subtype.ext ?_⟩
    change proj (adic m) (i+j) b + x * proj (adic m) j z = y.val
    rw [← project_mul hx,← map_add,hbz,project_eq y.property]
  rintro ⟨b,hb,_,⟨z,rfl⟩,rfl⟩
  exact ⟨b.val,hb,z.val,rfl⟩

theorem layer_low (hI : Graded I) (hx : x ∈ piece K m i) (hj : j < i) :
    layer K (plus I x) j = layer K I j := by
  have hr : relations K (plus I x) j = relations K I j := by
    ext y
    rw [mem_relations,mem_relations]
    constructor
    · intro hy
      obtain ⟨b,hb,z,h⟩ := mem_plus.mp hy
      have he := congrArg (proj (adic m) j) h
      rw [map_add,project_mul_low hx z hj,add_zero,project_eq y.property] at he
      exact he ▸ hI _ hb j
    exact fun hy => Submodule.mem_sup_left hy
  rw [layer,layer,hr]

theorem layer_add (hfin : ∀ n, Module.Finite K (piece K m n))
    (hI : Graded I) (hx : x ∈ piece K m i) (j : ℕ) :
    layer K I (i+j) = layer K (plus I x) (i+j) + layer K (colon I x) j := by
  have hr := finrank_sup_range (relations K I (i+j)) (times hx j)
  rw [← times_range hI hx,times_comap] at hr
  unfold layer
  omega

end
end PhaseTwo.Multiplicity
