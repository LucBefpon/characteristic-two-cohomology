import CharTwo.SymbolPGLCycles
import CharTwo.SymbolSLSymbols

/-!
# Evaluation on the genuine self-Ext of the first kernel

The plane coordinates identify the full evaluation image with
K[u²,uv,v²]. These are the actual first-kernel invariants. Both the
cohomological grading and multiplication are transported through the
representative formulas of Theorem A.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

theorem theoremA : (group K).EvaluationAndSymbols (reductive K).smooth :=
  (reductive K).evaluation_and_symbols

abbrev invariants := ((group K).coneAction (reductive K).smooth).firstInvariants
abbrev maps := (reductive K).maps

def value : (group K).FirstExt →ₐ[K] P K :=
  (planeMap K).comp ((invariants K).val.comp (maps K).cup.toAlgHom)

theorem value_apply (z : (group K).FirstExt) :
    value K z = planeMap K ((maps K).cup z).val := rfl

theorem value_cycle (z : (D K).cycles) :
    value K ((group K).extComparison.symm ((D K).cls z)) = readPlane K z.val :=
  congrArg (planeMap K) ((maps K).cycle z)

theorem value_injective : Function.Injective (value K) :=
  fun _ _ he => (maps K).cup.injective (Subtype.ext ((plane K).injective he))

theorem value_mem (z : (group K).FirstExt) : value K z ∈ E K := by
  obtain ⟨w,rfl⟩ := (group K).extComparison.symm.surjective z
  obtain ⟨y,rfl⟩ := (D K).cls_surjective w
  rw [value_cycle]
  exact read_cycle K y

def cohomology : (group K).FirstExt ≃ₐ[K] E K :=
  AlgEquiv.ofBijective ((value K).codRestrict _ (value_mem K)) (by
    constructor
    · exact fun _ _ h => value_injective K (congrArg Subtype.val h)
    intro p
    let z : (D K).cycles := ⟨liftPlane K p.val,lift_cycle K p.val p.prop⟩
    exact ⟨(group K).extComparison.symm ((D K).cls z),
      Subtype.ext ((value_cycle K z).trans (read_lift K p.val))⟩)

theorem cohomology_val (z : (group K).FirstExt) : (cohomology K z).val = value K z := rfl

theorem value_range : (value K).range = E K := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact value_mem K x
  intro p hp
  obtain ⟨z,hz⟩ := (cohomology K).surjective ⟨p,hp⟩
  exact ⟨z,congrArg Subtype.val hz⟩

theorem invariants_image : (invariants K).map (planeMap K) = E K := by
  rw [←value_range]
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,hz⟩ := (maps K).cup.surjective ⟨p,hp⟩
    exact ⟨z,congrArg (fun y : invariants K => planeMap K y.val) hz⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨_,((maps K).cup z).prop,rfl⟩

theorem read_hom {n : ℕ} {p : Q K} (hp : p.IsHomogeneous n) :
    (readPlane K p).IsHomogeneous n := by
  apply Local.map_homogeneous _ _ hp
  intro i
  rw [←(group K).linearJet_coordLift]
  let H := homogeneousSubmodule (Fin 2) K 1
  apply (mem_homogeneousSubmodule _ _).mp
  refine jet_induction K (p := fun z => readPlane K z ∈ H) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _
  · rw [off_l];exact H.zero_mem
  · rw [off_u];exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X _ _)
  · rw [off_v];exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X _ _)
  · rw [map_zero];exact H.zero_mem
  · intro a b ha hb;rw [map_add];exact H.add_mem ha hb
  · intro a b ha hb;rw [map_sub];exact H.sub_mem ha hb
  · intro r a ha;rw [map_smul];exact H.smul_mem r ha

theorem plane_degree (n : ℕ) (p : N K) :
    p ∈ (group K).coneDegree n ↔ (planeMap K p).IsHomogeneous n := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact read_hom K ((mem_homogeneousSubmodule _ _).mp hy)
  · intro hp
    refine ⟨liftPlane K (planeMap K p),(mem_homogeneousSubmodule _ _).mpr (lift_hom K hp),?_⟩
    exact (plane K).injective (read_lift K (planeMap K p))

theorem degree (n : ℕ) (z : (group K).FirstExt) :
    z ∈ (group K).FirstExtq n ↔ (value K z).IsHomogeneous n :=
  ((reductive K).extEvaluation_degree n z).symm.trans
    (plane_degree K n ((maps K).cup z).val)

theorem no_odd {n : ℕ} (hn : Odd n) : (group K).FirstExtq n = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  apply (Submodule.mem_bot K).mpr
  apply value_injective K
  rw [map_zero]
  exact odd_zero K hn ((degree K n z).mp hz) (value_mem K z)

def cup : (group K).H ≃ₐ[K] E K := (group K).barExt.trans (cohomology K)

theorem cup_degree (n : ℕ) (z : (group K).H) :
    z ∈ (group K).Hq n ↔ (cup K z).val.IsHomogeneous n :=
  ((group K).barExt_mem_iff n z).symm.trans (degree K n _)

set_option maxHeartbeats 600000 in
theorem cup_no_odd {n : ℕ} (hn : Odd n) : (group K).Hq n = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have h := ((group K).barExt_mem_iff n z).mpr hz
  rw [no_odd K hn,Submodule.mem_bot] at h
  exact (Submodule.mem_bot K).mpr ((group K).barExt.map_eq_zero_iff.mp h)

end
end CharTwo.PGL2
