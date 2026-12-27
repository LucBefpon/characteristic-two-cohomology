import PhaseTwo.ManuscriptNormalPure

/-!
# Surjectivity from the ordinary weight criterion

Use the multiplication theorem to fill every induced summand of each
height. Subtracting the lifted row reduces height by at least one.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Manuscript.PeterWeyl
open scoped Classical Pointwise TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {q : d.SectionData} {a b : F.P} {x y z : A} {m : ℕ}
    [AddCommGroup C] [Module K C] {V : G.Representation C} {f : A →ₗ[K] C}
    {e : C →ₗ[K] K}

open _root_.PhaseTwo.Manuscript.Hull (value Highest Single Lifts lift_row rows read_rows value_highest
  highest_iff prev_iff negative)

def Paired (d : F.Data) (V : G.Representation C) : Prop :=
  ∀ (a : F.P) (v : C), d.weights.Highest V.onPoints a v → v ≠ 0 →
    ∃ b, d.Dominant b ∧ a = -d.w₀ b + b

namespace Restricts
variable (r : Restricts q V f e)
include r

theorem product (red : G.Reductive) (h : q.parameters.RootSpaces) (hr : d.NoDouble)
    (hc : F.T.SelfCentralizing) (i : Label d m) {w : A}
    (hw : w ∈ d.inducedSpace ((label i).1+(label i).2)) :
    ∃ x ∈ f.range, x ∈ d.W V (2*(m:ℤ)) ∧
      ∀ j : F.P, d.height j = 2*(m:ℤ) → ∀ g : G.Point K,
      e (value d V j g x) = if j = (label i).1+(label i).2 then g.eval w else 0 := by
  have hl : d.Dominant (label i).1 := q.opposes.dominant q.representative i.property.1
  have hu : d.Dominant (label i).2 := i.property.1
  rw [← ManuscriptProduct.multiplication red d hl hu] at hw
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro l hl u hu
    obtain ⟨x,hx,hx',he⟩ := r.pure red h hr hc i
      ⟨_,d.mem_inducedSpace.mp hl⟩ ⟨_,d.mem_inducedSpace.mp hu⟩
    exact ⟨x,hx,hx',fun j hj g => by rw [he j hj g,map_mul]; rfl⟩
  intro l u hl hu
  obtain ⟨x,hx,hx',he⟩ := hl
  obtain ⟨y,hy,hy',he'⟩ := hu
  refine ⟨x+y,Submodule.add_mem _ hx hy,Submodule.add_mem _ hx' hy',fun j hj g => ?_⟩
  rw [map_add,map_add,he _ hj g,he' _ hj g,map_add]
  split <;> simp only [add_zero]

theorem single (red : G.Reductive) (h : q.parameters.RootSpaces) (hr : d.NoDouble)
    (hc : F.T.SelfCentralizing) (b : F.P) (hb : d.Dominant b) {l : ℤ}
    (i : Manuscript.Hull.Label d l) (he : i.val = -d.w₀ b + b)
    {v : C} (hv : d.weights.Highest V.onPoints i.val v) (u : d.nabla i.val) :
    ∃ x ∈ f.range, Single V i v u x := by
  let m := (d.height b).toNat
  have hm : d.height b = (m:ℤ) := (Int.toNat_of_nonneg hb.nonneg).symm
  let k : Label d m := ⟨b,hb,hm⟩
  have ht : l = 2*(m:ℤ) := by
    rw [← i.property,he,d.height_add,opposite_height q,hm,two_mul]
  obtain ⟨w,hw⟩ := u.property.1
  change G.regular w = u.val at hw
  have hu : w ∈ d.inducedSpace ((label k).1+(label k).2) := by
    change w ∈ d.inducedSpace (-d.w₀ b + b)
    rw [← he,d.mem_inducedSpace,hw]
    exact u.property
  obtain ⟨y,hy,hy',hyv⟩ := r.product red h hr hc k hu
  rw [← ht] at hy' hyv
  have eq : (label k).1+(label k).2 = i.val := he.symm
  refine ⟨e v • y,Submodule.smul_mem _ _ hy,Submodule.smul_mem _ _ hy',fun j g => ?_⟩
  have hh : d.weights.Highest V.onPoints j.val (value d V j.val g (e v • y)) :=
    (highest_iff red).mp (value_highest (by rw [j.property];exact Submodule.smul_mem _ _ hy') g)
  apply r.test_injective hh
  · split
    · next hji =>
      rw [hji]
      exact ⟨Submodule.smul_mem _ _ hv.1,fun t ht => by rw [map_smul,hv.2 _ ht]⟩
    exact ⟨Submodule.zero_mem _,fun _ _ => map_zero _⟩
  rw [map_smul,map_smul,hyv _ j.property,eq,← G.regular_apply,hw]
  split <;> simp only [smul_eq_mul,zero_mul,map_zero,map_smul,mul_comm]

theorem lifts (red : G.Reductive) (h : q.parameters.RootSpaces) (hr : d.NoDouble)
    (hc : F.T.SelfCentralizing) (hp : Paired d V) (l : ℤ) : Lifts d V l ⊤ f.range := by
  intro i v _ hv u
  by_cases hz : v = 0
  · subst v
    exact ⟨0,Submodule.zero_mem _,Manuscript.Hull.single_zero V i u⟩
  obtain ⟨b,hb,he⟩ := hp _ v ((highest_iff red).mp hv) hz
  exact r.single red h hr hc b hb i he ((highest_iff red).mp hv) u

theorem onto (red : G.Reductive) (h : q.parameters.RootSpaces) (hr : d.NoDouble)
    (hc : F.T.SelfCentralizing) (hp : Paired d V) : Function.Surjective f := by
  suffices H : ∀ n : ℕ, ∀ l : ℤ, l < n → d.W V l ≤ f.range by
    intro v
    obtain ⟨l,hl⟩ := d.W_exhaustive V v
    exact H (l.toNat+1) l (by omega) hl
  intro n
  induction n with
  | zero =>
    intro l hl
    rw [negative red d V (show l < 0 by omega)]
    exact bot_le
  | succ n ih =>
    intro l hl y hy
    obtain ⟨z,hz,heq⟩ := lift_row red (r.lifts red h hr hc hp l)
      (Manuscript.Hull.rows red d V l ⟨y,hy⟩) (fun _ _ => Submodule.mem_top)
    have hlow : y - z.val ∈ d.W V (l-1) := by
      apply (prev_iff (Submodule.sub_mem _ hy z.property)).mpr
      intro i g
      rw [map_sub,← read_rows red i z,heq,read_rows]
      exact sub_self _
    exact (Submodule.sub_mem_iff_left _ hz).mp (ih (l-1) (by omega) hlow)

end Restricts

end
end PhaseTwo.ManuscriptNormal
