import PhaseTwo.ManuscriptUnion
import PhaseTwo.ManuscriptOrbitOrder

/-!
# Consistency of highest-vector lifts on a union

Suppose that two orbits retaining a weight contain a common orbit in
their closures retaining the same weight. On every component a highest
vector is a scalar multiple of the restriction of one ambient highest
vector. Restriction to the common orbit forces the scalars to agree.
The same proof treats both rows by identifying their restriction kernels.
-/
namespace PhaseTwo.ManuscriptUnion
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.ManuscriptOrbit
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {Z : G.AlgebraAction R} {f : B →ₐ[K] C} {g : B →ₐ[K] R}

theorem factor (hf : Function.Surjective f) (ef : PointEquivariant X Y f)
    (eg : PointEquivariant X Z g) (hk : ∀ b, f b = 0 → g b = 0) :
    ∃ p : C →ₐ[K] R, PointEquivariant Y Z p ∧ ∀ b, p (f b) = g b := by
  let p := (Ideal.Quotient.liftₐ (RingHom.ker f) g hk).comp
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom
  have hp (b : B) : p (f b) = g b := by
    simp only [p,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
      Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
    rfl
  refine ⟨p,?_,hp⟩
  intro u a
  obtain ⟨b,rfl⟩ := hf a
  rw [← ef,hp,hp,eg]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {F : G.Flag} {d : F.Data} {red : G.Reductive}

def Common (red : G.Reductive) (u : d.UpperIso (G.cupUntwist red.smooth)) : Prop :=
  ∀ (i : d.Λ) (x y : Null G), i ∈ lieWeights red u (coneIdeal x) →
    i ∈ lieWeights red u (coneIdeal y) →
    ∃ z : Null G, coneIdeal x ≤ coneIdeal z ∧ coneIdeal y ≤ coneIdeal z ∧
      i ∈ lieWeights red u (coneIdeal z)

theorem lie_zero (red : G.Reductive) (x : Null G) (b : Untwist K G.H) :
    lieU red x b = 0 ↔ G.evalH b.val ∈ coneIdeal x :=
  (cupL_zero red x b.val).trans (coneIdeal_mem red x _).symm

theorem descend_eq (red : G.Reductive) {x z : Null G} (h : coneIdeal x ≤ coneIdeal z)
    {b c : Untwist K G.H} (he : lieU red x b = lieU red x c) : lieU red z b = lieU red z c := by
  rw [← sub_eq_zero,← map_sub,lie_zero]
  apply h
  rwa [← lie_zero red x,map_sub,sub_eq_zero]

theorem local_line (red : G.Reductive) (u : d.UpperIso (G.cupUntwist red.smooth)) (x : Null G)
    {p : Untwist K G.H →ₐ[K] R} (hp : Function.Surjective p)
    (ep : PointEquivariant (G.cupUntwist red.smooth) Z p)
    (hk : ∀ b, p b = 0 → lieU red x b = 0)
    {a : F.P} (b : Untwist K G.H) (hf : p b ∈ Z.upperFixed F)
    (hw : p b ∈ d.weight Z.rep a) (hne : lieU red x b ≠ 0) :
    ∃ ha : a ∈ d.Λ, (⟨a,ha⟩ : d.Λ) ∈ lieWeights red u (coneIdeal x) ∧
      ∃ c : K, lieU red x b = c • lieU red x (highestVec u ⟨a,ha⟩).val := by
  let := coord_domain red x
  let : IsDomain (Untwist K (lieRing red x)) := inferInstanceAs (IsDomain (lieRing red x))
  obtain ⟨q,eq,hq⟩ := factor hp ep (lieU_equiv red x) hk
  have hfix := eq.map_upperFixed hf
  have hwt := eq.map_weight hw
  rw [hq] at hfix hwt
  obtain ⟨ha,hi,hs⟩ := restriction_highest_mult_one u (lift_lie red d x) ⟨_,hfix⟩ hwt hne
  exact ⟨ha,by rw [lie_weights_orbit]; exact hi,hs⟩

theorem propagate (red : G.Reductive) {u : d.UpperIso (G.cupUntwist red.smooth)}
    (hc : Common red u) {x y : Null G} {i : d.Λ}
    (hi : i ∈ lieWeights red u (coneIdeal x)) {b : Untwist K G.H} {c : K}
    (hb : lieU red x b = c • lieU red x (highestVec u i).val)
    (hy : i ∈ lieWeights red u (coneIdeal y) →
      ∃ t : K, lieU red y b = t • lieU red y (highestVec u i).val)
    (hz : lieU red y b ≠ 0 → i ∈ lieWeights red u (coneIdeal y)) :
    lieU red y b = c • lieU red y (highestVec u i).val := by
  by_cases h : i ∈ lieWeights red u (coneIdeal y)
  · obtain ⟨t,ht⟩ := hy h
    obtain ⟨z,hx,hy',hi'⟩ := hc i x y hi h
    rw [lie_weights_orbit] at hi'
    have e₁ := descend_eq red hx (hb.trans (map_smul (lieU red x) c _).symm)
    have e₂ := descend_eq red hy' (ht.trans (map_smul (lieU red y) t _).symm)
    have e := e₁.symm.trans e₂
    rw [map_smul,map_smul] at e
    have ect : c = t := smul_left_injective K (show lieU red z (highestVec u i).val ≠ 0 from hi') e
    exact ect.symm ▸ ht
  have he : lieU red y (highestVec u i).val = 0 := by
    rw [lie_weights_orbit] at h
    exact not_not.mp h
  rw [he,smul_zero]
  exact not_not.mp (mt hz h)

theorem lift (red : G.Reductive) {u : d.UpperIso (G.cupUntwist red.smooth)}
    (hc : Common red u) {I : Ideal G.Cone} {p : Untwist K G.H →ₐ[K] R}
    (hp : Function.Surjective p) (ep : PointEquivariant (G.cupUntwist red.smooth) Z p)
    (hk : ∀ b, p b = 0 ↔ ∀ x : Null G, I ≤ coneIdeal x → lieU red x b = 0) :
    HaboushPowerLift d (G.cupUntwist red.smooth) Z p := by
  intro a v hw
  by_cases hv : v.val = 0
  · exact ⟨0,0,Submodule.zero_mem _,by rw [Subalgebra.coe_zero,map_zero,hv,pow_zero,pow_one]⟩
  obtain ⟨b,hb⟩ := hp v.val
  have hf : p b ∈ Z.upperFixed F := hb.symm ▸ v.property
  have hwt : p b ∈ d.weight Z.rep a := hb.symm ▸ hw
  have hn : ¬ ∀ x : Null G, I ≤ coneIdeal x → lieU red x b = 0 :=
    fun h => hv (hb.symm.trans ((hk b).mpr h))
  push Not at hn
  obtain ⟨x,hx,hne⟩ := hn
  obtain ⟨ha,hi,c,he⟩ := local_line red u x hp ep
    (fun r h => (hk r).mp h x hx) b hf hwt hne
  let i : d.Λ := ⟨a,ha⟩
  refine ⟨0,c • highestVec u i,?_,?_⟩
  · rw [pow_zero,one_smul,Subalgebra.coe_smul]
    exact Submodule.smul_mem _ c (highestVec_weight u i)
  rw [pow_zero,pow_one,← hb,eq_comm,← sub_eq_zero,← map_sub,hk]
  intro y hy
  rw [map_sub,sub_eq_zero,Subalgebra.coe_smul,map_smul]
  have loc := local_line red u y hp ep (fun r h => (hk r).mp h y hy) b hf hwt
  refine propagate red hc hi he ?_ ?_
  · intro _
    by_cases hz : lieU red y b = 0
    · exact ⟨(0 : K),hz.trans (zero_smul K _).symm⟩
    obtain ⟨_,_,hs⟩ := loc hz
    exact hs
  intro hz
  obtain ⟨_,hs,_⟩ := loc hz
  exact hs

end
end PhaseTwo.ManuscriptUnion
