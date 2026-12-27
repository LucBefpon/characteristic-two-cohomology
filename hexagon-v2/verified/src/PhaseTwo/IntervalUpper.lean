import PhaseTwo.IntervalPoints
import PhaseTwo.ChartUpper
import PhaseTwo.ResidualRootBorel

/-!
# Detecting residual labels by Borel orbits
-/
namespace PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {D : M.Flag} {dM : D.Data}
    {e : M.Hom G} {ρ : F.P →ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {m m' : M.Point K} {u : D.P ≃ₗ[ℤ] D.P}

def UpperConj (F : G.Flag) (y z : G.Point K) : Prop := ∃ b ∈ F.plus, b*y*b⁻¹ = z

section Upper
omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2]

theorem UpperConj.refl (y : G.Point K) : UpperConj F y y :=
  ⟨1,F.plus.one_mem,by rw [one_mul,inv_one,mul_one]⟩

theorem UpperConj.symm (h : UpperConj F y n) : UpperConj F n y := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨b⁻¹,F.plus.inv_mem hb,by group⟩

theorem UpperConj.trans {a : G.Point K} (h : UpperConj F y n) (k : UpperConj F n a) :
    UpperConj F y a := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := k
  exact ⟨c*b,F.plus.mul_mem hc hb,by group⟩

theorem UpperConj.conj (h : UpperConj F y n) : IsConj y n := by
  obtain ⟨b,_,he⟩ := h
  exact isConj_iff.mpr ⟨b,he⟩

theorem UpperConj.cell (h : UpperConj F y n) (ho : OpenAt F y) : OpenCell F y n := by
  obtain ⟨b,hb,he⟩ := h.symm
  exact ⟨b,hb,b⁻¹,F.plus.inv_mem hb,by rw [he]; exact ⟨IsConj.refl _,ho⟩⟩

theorem UpperConj.openAt (h : UpperConj F y n) (ho : OpenAt F y) : OpenAt F n := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨a,ha,h'⟩ := ho
  have he (z : G.Point K) : z.eval ((conjugate b).pull a) = (b⁻¹*z*b).eval a := by
    rw [← Hom.point_eval,conjugate_point]
    rfl
  refine ⟨(conjugate b).pull a,by rw [he,show b⁻¹*(b*y*b⁻¹)*b = y by group];exact ha,?_⟩
  intro z hz ha'
  rw [he] at ha'
  have hz' : IsConj y (b⁻¹*z*b) := (isConj_iff.mpr ⟨b,rfl⟩).trans
    (hz.trans (isConj_iff.mpr ⟨b⁻¹,by rw [inv_inv]⟩))
  obtain ⟨c,hc,he'⟩ := h' _ hz' ha'
  exact ⟨b*c*b⁻¹,F.plus.mul_mem (F.plus.mul_mem hb hc) (F.plus.inv_mem hb),
    by calc
      _ = b * (c*y*c⁻¹) * b⁻¹ := by group
      _ = z := by rw [he']; group⟩

end Upper

structure Placement (F : G.Flag) (D : M.Flag) (e : M.Hom G) (n : G.Point K)
    (ρ : F.P →ₗ[ℤ] D.P) : Prop where
  commutes : ∀ m : M.Point K, Commute (e.point m) n
  positive : ∀ g ∈ D.plus, e.point g ∈ F.plus
  onto : Function.Surjective ρ
  lift : ∀ (m : M.Point K) (u : D.P ≃ₗ[ℤ] D.P), D.Implements m u.toLinearMap →
    ∃ v : F.P ≃ₗ[ℤ] F.P, F.Implements (e.point m*n) v.toLinearMap ∧
      ∀ a, ρ (v a) = u (ρ a)

section Place
variable (h : Placement F D e n ρ)
include h
omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsAlgClosed K] [CharP K 2]

theorem Placement.along (b m : M.Point K) :
    e.point (b*m*b⁻¹) * n = e.point b * (e.point m*n) * (e.point b)⁻¹ := by
  rw [map_mul,map_mul,map_inv,mul_assoc _ (e.point b)⁻¹,(h.commutes b).inv_left.eq]
  group

theorem Placement.upper (hb : UpperConj D m m') :
    UpperConj F (e.point m*n) (e.point m'*n) := by
  obtain ⟨b,hb,rfl⟩ := hb
  exact ⟨_,h.positive b hb,(h.along b m).symm⟩

theorem Placement.conj (hc : IsConj m m') : IsConj (e.point m*n) (e.point m'*n) := by
  obtain ⟨b,rfl⟩ := isConj_iff.mp hc
  exact isConj_iff.mpr ⟨_,(h.along b m).symm⟩

end Place

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] [Algebra.FiniteType K B] in
theorem times_regular (e : M.Hom G) (n : G.Point K) (a : A) :
    ∃ b : B, ∀ z : M.Point K, z.eval b = (e.point z * n).eval a := by
  refine ⟨(e.point M.generic * base B n).eval a,fun z => ?_⟩
  rw [← Point.extend_eval,map_mul,Hom.point_extend,extend_base]
  rfl

omit [Algebra.FiniteType K A] in
theorem Placement.open_pull (h : Placement F D e n ρ) (redM : M.Reductive)
    (ho : OpenAt F y) (ht : UpperConj F y (e.point m*n))
    (hc : IsConj m m') (ho' : OpenAt D m') :
    UpperConj F y (e.point m'*n) := by
  obtain ⟨a,ha,ha'⟩ := ht.openAt ho
  obtain ⟨f,hf⟩ := times_regular e n a
  have hh : ¬ ∀ b ∈ D.plus, (b*m'*b⁻¹).eval f = 0 := by
    intro hh
    obtain ⟨b,hb⟩ := isConj_iff.mp hc.symm
    have hz := group_borel_dense redM ho' f hh b
    rw [hb,hf] at hz
    exact ha hz
  push Not at hh
  obtain ⟨b,hb,hb'⟩ := hh
  rw [hf] at hb'
  have hu : UpperConj D m' (b*m'*b⁻¹) := ⟨b,hb,rfl⟩
  have hv : UpperConj F (e.point m*n) (e.point (b*m'*b⁻¹)*n) :=
    ha' _ (h.conj (hc.trans hu.conj)) hb'
  exact (ht.trans hv).trans (h.upper hu).symm

omit [Algebra.FiniteType K B] in
theorem Placement.restrict (h : Placement F D e n ρ) (red : G.Reductive) (d : F.Data)
    (ho : OpenAt F y) (hy : F.Implements y v.toLinearMap)
    (hm : D.Implements m u.toLinearMap) (ht : UpperConj F y (e.point m*n)) :
    ∀ a, ρ (v a) = u (ρ a) := by
  obtain ⟨w,hw,h'⟩ := h.lift m u hm
  rw [open_cell_unique red d hy hw (open_cell_self ho) (ht.cell ho)]
  exact h'

end
end PhaseTwo.Interval
