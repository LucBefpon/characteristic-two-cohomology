import PhaseTwo.ManuscriptEarlySpecialRows

/-! # Lifting products of sections and equivariant images -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open PhaseTwo.Manuscript.Hull
open scoped TensorProduct DirectSum
variable {A B C : Type} [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {S : Subalgebra K B}
    {a b : F.P} {m l : ℤ} {x y z w : B}

open CharTwo.ExtensionA204.OrbitAndOrdinary

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem produces_product (ha : x ∈ Highest d X.rep a) (hb : y ∈ Highest d X.rep b)
    {f : d.nabla a} {g : d.nabla b}
    (hx : Single X.rep (d := d) ⟨a,rfl⟩ x f z) (hy : Single X.rep (d := d) ⟨b,rfl⟩ y g w) :
    Single X.rep (d := d) ⟨a+b,rfl⟩ (x*y) (sectionProduct f g) (z*w) := by
  have he := single_mul red (d := d) (X := X) ⟨a,rfl⟩ ⟨b,rfl⟩
    ⟨x,ha⟩ ⟨y,hb⟩ (f := f) (g := g) hx hy
  refine ⟨by rw [height_add];exact he.1,fun i t => ?_⟩
  exact he.2 ⟨i.val,i.property.trans (d.height_add _ _)⟩ t

theorem Produces.mul (ha : d.Dominant a) (hb : d.Dominant b)
    (hx : x ∈ Highest d X.rep a) (hy : y ∈ Highest d X.rep b)
    (hp : Produces d X S a x) (hq : Produces d X S b y) :
    Produces d X S (a+b) (x*y) := by
  intro f
  obtain ⟨p,hp'⟩ := f.property.1
  have h : p ∈ d.inducedSpace (a+b) := d.mem_inducedSpace.mpr (hp'.symm ▸ f.property)
  rw [← ManuscriptProduct.multiplication red d ha hb] at h
  suffices H : ∃ z ∈ S, z ∈ d.W X.rep (d.height (a+b)) ∧
      ∀ (j : Label d (d.height (a+b))) (g : G.Point K),
        value d X.rep j.val g z = if j.val = a+b then G.regular p g • (x*y) else 0 by
    change G.regular p = f.val at hp'
    rw [hp'] at H
    exact H
  refine Submodule.mul_induction_on h ?_ ?_
  · intro u hu v hv
    obtain ⟨z,hz,hz'⟩ := hp ⟨_,d.mem_inducedSpace.mp hu⟩
    obtain ⟨w,hw,hw'⟩ := hq ⟨_,d.mem_inducedSpace.mp hv⟩
    have hl := produces_product red hx hy hz' hw'
    rw [map_mul]
    exact ⟨z*w,S.mul_mem hz hw,hl⟩
  intro u v hu hv
  obtain ⟨z,hz,hz',he⟩ := hu
  obtain ⟨w,hw,hw',hf⟩ := hv
  refine ⟨z+w,S.add_mem hz hw,Submodule.add_mem _ hz' hw',fun i g => ?_⟩
  rw [map_add,map_add,he,hf]
  split <;> simp only [Pi.add_apply,add_smul,add_zero]

theorem produces_image {f : C →ₐ[K] B} (he : Equivariant Y.rep X.rep f.toLinearMap)
    (hf : ∀ c, f c ∈ S) (hg : GoodFiltrationSub d Y.rep ⊤) {v : C}
    (hv : v ∈ Highest d Y.rep a) : Produces d X S a (f v) := by
  intro u
  obtain ⟨z,_,hz⟩ := good_full red hg _ ⟨a,rfl⟩ v Submodule.mem_top hv u
  exact ⟨f z,hf _,single_map he hz⟩

end
end PhaseTwo.Manuscript.Special
