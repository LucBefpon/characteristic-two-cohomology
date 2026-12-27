import PhaseTwo.ManuscriptEarlyHullGood

/-! # One costandard quotient above a prescribed stable submodule for Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

open PhaseTwo.ABDegree

omit [IsAlgClosed K] in
theorem stable_join (hp : Weights.Stable V.onPoints P) (hq : Weights.Stable V.onPoints Q) :
    Weights.Stable V.onPoints (P ⊔ Q) := by
  intro g x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hp _ _ hy,_,hq _ _ hz,rfl⟩

omit [IsAlgClosed K] in
theorem finite_of_le [Module.Finite K P] (hle : Q ≤ P) : Module.Finite K Q :=
  Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem full_bot (d : F.Data) (V : G.Representation M) : Full d V ⊥ := by
  intro m i v hv _ f
  rw [Submodule.mem_bot] at hv
  subst v
  exact ⟨0,Submodule.zero_mem _,single_zero _ _ _⟩

theorem cut_full (h : Full d V Q) (m : ℤ) : Full d V (Q ⊓ d.W V m) := by
  intro n i v hv hh f
  by_cases hv0 : v = 0
  · subst v
    exact ⟨0,Submodule.zero_mem _,single_zero _ _ _⟩
  obtain ⟨x,hx,h'⟩ := h n i v hv.1 hh f
  have hn := d.W_weight V hv.2 hh.2 hv0
  rw [i.property] at hn
  exact ⟨x,⟨hx,d.W_mono V hn h'.1⟩,h'⟩

/-- Row fullness persists after taking the kernel of a single functional at
maximal height, even if other labels have the same height. -/
theorem scalar_kernel_full (h : Full d V Q) (ht : Q ≤ d.W V (d.height a))
    (e : M →ₗ[K] K) : Full d V (Q ⊓ LinearMap.ker ((d.split V).matrix e a)) := by
  intro n i v hv hh f
  by_cases hv0 : v = 0
  · subst v
    exact ⟨0,Submodule.zero_mem _,single_zero _ _ _⟩
  obtain ⟨x,hx,h'⟩ := h n i v hv.1 hh f
  have hn := d.W_weight V (ht hv.1) hh.2 hv0
  rw [i.property] at hn
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr (funext fun g => ?_)⟩,h'⟩
  change e (value d V a g x) = 0
  rcases hn.eq_or_lt with he | hl
  · rw [h'.2 ⟨a,he.symm⟩ g]
    split
    · next ha =>
      have hz : e (value d V a 1 v) = 0 := congrFun (LinearMap.mem_ker.mp hv.2) 1
      change a = i.val at ha
      rw [ha,value_one hh.2] at hz
      rw [map_smul,hz,smul_zero]
    · exact map_zero _
  rw [show value d V a g x = 0 from h'.1 g⁻¹ a hl,map_zero]

/-- Take a quotient of P + Q by a single row on Q. The chosen functional
kills P so that P can already contain weights of arbitrary height. -/
theorem quotient_step [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (hp : Weights.Stable V.onPoints P) (hq : Weights.Stable V.onPoints Q)
    (h : Full d V Q) (ht : Q ≤ d.W V (d.height a))
    (hx : x ∈ Q) (hh : x ∈ Highest d V a) (hn : x ∉ P) :
    ∃ T : Submodule K M, T < Q ∧ Weights.Stable V.onPoints T ∧ Full d V T ∧ P ⊓ Q ≤ T ∧
      Link d V (P ⊔ T) (P ⊔ Q) := by
  have hq0 : P.mkQ x ≠ 0 := fun h => hn ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K hq0
  let e := u.comp P.mkQ
  have he : e x = 1 := hu
  let c := (d.split V).matrix e a
  have hc (z : M) (hz : z ∈ P) : c z = 0 := by
    funext g
    change u (P.mkQ (value d V a g z)) = 0
    rw [show P.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero P).mpr (value_mem hp hz _ _),map_zero]
  have hc' (z : M) (hz : z ∈ P ⊔ Q) : c z ∈ d.nabla a := by
    obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,hc y hy,zero_add]
    exact section_mem red (ht hw) e
  let T := Q ⊓ LinearMap.ker c
  have hlt : T < Q := by
    refine lt_of_le_of_ne inf_le_left fun h' => ?_
    have hx' : x ∈ T := h'.ge hx
    have hz : e (value d V a 1 x) = 0 := congrFun (LinearMap.mem_ker.mp hx'.2) 1
    rw [value_one hh.2,he] at hz
    exact one_ne_zero hz
  let q : ↥(P ⊔ Q) →ₗ[K] d.nabla a := (c.domRestrict _).codRestrict _
    (fun z => hc' z.val z.property)
  refine ⟨T,hlt,LeviCheck.Full.ker_stable hq e a,scalar_kernel_full h ht e,
    fun z hz => ⟨hz.2,LinearMap.mem_ker.mpr (hc z hz.1)⟩,
    sup_le_sup_left hlt.le _,stable_join hp hq,Or.inr ⟨a,
    highest_dominant red hh (by rintro rfl; exact hn (Submodule.zero_mem _)),q,?_,?_,?_⟩⟩
  · intro f
    obtain ⟨z,hz,h'⟩ := h _ ⟨a,rfl⟩ x hx hh f
    refine ⟨⟨z,(show Q ≤ P ⊔ Q from le_sup_right) hz⟩,Subtype.ext (funext fun g => ?_)⟩
    change e (value d V a g z) = f.val g
    rw [h'.2 ⟨a,rfl⟩ g,ite_eq_left rfl,map_smul,he,smul_eq_mul,mul_one]
  · intro z
    constructor
    · intro hz
      have hz' : c z.val = 0 := congrArg Subtype.val hz
      obtain ⟨y,hy,w,hw,hz⟩ := Submodule.mem_sup.mp z.property
      rw [← hz,map_add,hc y hy,zero_add] at hz'
      exact Submodule.mem_sup.mpr ⟨y,hy,w,⟨hw,LinearMap.mem_ker.mpr hz'⟩,hz⟩
    intro hz
    apply Subtype.ext
    change c z.val = 0
    obtain ⟨y,hy,w,hw,hz⟩ := Submodule.mem_sup.mp hz
    rw [← hz,map_add,hc y hy,zero_add,LinearMap.mem_ker.mp hw.2]
  · intro g z
    exact Subtype.ext (funext fun y => LeviCheck.Full.matrix_translate d V e a z.val g y)

end
end PhaseTwo.Manuscript.Hull
