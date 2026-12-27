import PhaseTwo.ManuscriptEarlySpecialProduces
import CharTwo.ExampleSpinMinuscule

/-! # Weight projection of a lifted section -/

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

open CharTwo.Spin
variable {i : Label d m} {f : d.nabla i.val}

theorem single_acted (h : Single X.rep i x f z) (g : G.Point K) :
    Single X.rep i x (inducedAct d.weights i.val g f) (X.rep.onPoints g z) := by
  refine ⟨(d.split X.rep).level_stable m g _ h.1,fun j u => ?_⟩
  rw [value_act,h.2]
  rfl

theorem single_step (h : Single X.rep i x f z) (hf : f ∈ weightSpace d i.val a) (b : F.P) :
    Single X.rep i x f (d.weights.step X.rep.onPoints a b z) := by
  have hh : d.weights.step X.rep.onPoints a b z ∈ d.W X.rep m :=
    Weights.step_mem (fun g _ => (d.split X.rep).level_stable m g) h.1 _ _
  refine ⟨hh,fun j u => ?_⟩
  by_cases he : a = b
  · rw [Weights.step,dite_eq_left he,one_apply_eq_self,h.2]
  let t := Classical.choose (d.weights.separate he)
  obtain ⟨ht,hc⟩ := Classical.choose_spec (d.weights.separate he)
  have ht' := (single_acted h t).2 j u
  rw [(d.weights.mem_eig _).mp hf t ht] at ht'
  rw [Weights.step,dite_eq_right he]
  change value d X.rep j.val u ((d.weights.χ a t - d.weights.χ b t)⁻¹ •
    (X.rep.onPoints t z - d.weights.χ b t • z)) = _
  rw [map_smul,map_sub,map_smul,ht',h.2]
  split
  · change _ • (((d.weights.χ a t • f.val) u) • x - _) = _
    rw [Pi.smul_apply,smul_eq_mul,← smul_smul,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr hc)]
  simp

theorem single_proj (h : Single X.rep i x f z) (hf : f ∈ weightSpace d i.val a) :
    Single X.rep i x f ((d.split X.rep).proj a z) := by
  change Single X.rep i x f ((d.split X.rep).components z a)
  rw [← (d.split X.rep).extract_eq a (s := ((d.split X.rep).support z).toList)
    (fun j hj => Finset.mem_toList.mpr hj)]
  generalize ((d.split X.rep).support z).toList = l
  induction l with
  | nil => exact h
  | cons b l ih => exact single_step ih hf b

theorem single_high (h : Single X.rep i x f z) (hf : f ∈ weightSpace d i.val i.val) :
    Single X.rep i x f (f.val 1 • x) := by
  have hl := single_proj h hf
  have he := hl.2 i 1
  rw [ite_eq_left rfl,value_one ((d.split X.rep).weight_proj i.val z)] at he
  rwa [← he]

end
end PhaseTwo.Manuscript.Special
