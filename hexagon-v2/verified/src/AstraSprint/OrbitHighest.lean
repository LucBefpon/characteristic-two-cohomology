import AstraSprint.OrbitTransfer

/-!
# Highest lines via an open Borel orbit

On a domain, survival of just the anticanonical line forces survival
of every line of the face. The reverse inclusion follows on the first
invariants of an actual affine locus if a dense Borel orbit has its
representative fixed by the face kernel torus. Evaluation of the orbit
square roots proves multiplicity one and yields a lift *without* raising
the target vector to a power.
-/

noncomputable section

namespace CharTwo.AstraSprint.Orbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Vertex CharTwo.Vertex.Transfer CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K A B S C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
  {V : G.AlgebraAction B} {Z : G.AlgebraAction C}
  {Y : G.AlgebraAction S} {y : S →ₐ[K] K}

section Highest

/-- The single interior weight test, independent of any normalization
of the generating highest vectors. -/
def DeltaSurvives (d : F.Data) (J : Finset F.P)
    (V : G.AlgebraAction B) (res : B →ₐ[K] C) : Prop :=
  ∃ v : V.upperFixed F, v.val ∈ d.weight V.rep (deltaFace d J) ∧ res v.val ≠ 0

theorem survives_of_delta [IsDomain C] (red : G.Reductive) (hJ : OppositionStable d J)
    (u : d.UpperIso V) {res : B →ₐ[K] C} (hδ : DeltaSurvives d J V res)
    (i : d.Λ) (hi : i.val ∈ face d J) :
    i ∈ survivingWeights u res := by
  obtain ⟨h, hd, he, _⟩ := reductive_root_hypotheses d red
  have hop := h.opposes he
  let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h hd hop hJ).1⟩
  let a := faceToΛ d J δ
  have ha : res (highestVec u a).val ≠ 0 := by
    obtain ⟨v, hv, hne⟩ := hδ
    have heq := upperFixed_eq_smul_highestVec u (lam := a) (x := v) hv
    intro hz
    apply hne
    rw [heq, Subalgebra.coe_smul, map_smul, hz, smul_zero]
  obtain ⟨n, j, hj⟩ := (face_chamber h hd hop hJ).cofinal ⟨i.val, hi⟩
  have hsum : i + faceToΛ d J j = n • a := by
    have heq := congrArg (faceToΛ d J) hj
    rw [map_add, map_nsmul] at heq
    exact heq
  have hsurv : i + faceToΛ d J j ∈ survivingWeights u res := by
    rw [hsum]
    change res (highestVec u (n • a)).val ≠ 0
    rw [highestVec_nsmul, Subalgebra.coe_pow, map_pow]
    exact pow_ne_zero n ha
  exact ((survivingWeights_add_iff u res i _).mp hsurv).1

/-- Detection of nonzero highest lines in the first-invariant algebra
by a common functional. It also bounds their weights by the face. -/
theorem highest_detect (red : G.Reductive) (d : F.Data) (J : Finset F.P)
    (hB : Y.BorelOrbit y F)
    (hT : ∀ t ∈ torusFaceKernel d J, F.T.τ t ∈ Y.stabilizer y) :
    ∃ e : Untwist K Y.firstInvariants →ₐ[K] K,
      ∀ (a : F.P) (v : (firstUntwist Y red.smooth).upperFixed F),
        v.val ∈ d.weight (firstUntwist Y red.smooth).rep a → v.val ≠ 0 →
          e v.val ≠ 0 ∧ a ∈ face d J := by
  let _ := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let ord := rank.ordinary red hr
  have hdata : FaceOrbitData d J (Y.stabilizer y) :=
    ⟨ord.expansion, ⟨ord.parameters⟩, ord.positive, hB.invariants d, hT⟩
  let f := AlgHom.id K Y.firstInvariants
  let U := firstUntwist Y red.smooth
  let φ := Y.orbitRoot y f red.smooth
  have hφinj : Function.Injective φ :=
    Y.orbitRoot_injective y f red.smooth
      (fun _ _ h => Subtype.ext (hB.detects.injective h))
  have hφact : ∀ g x, φ (U.act g x) = G.regularL g (φ x) :=
    Y.orbitRoot_act y f red.smooth (firstAction Y red.smooth) (first_factors Y red.smooth)
      (first_equivariant Y red.smooth)
  refine ⟨G.ε.comp φ, ?_⟩
  intro a v hv hn
  apply hdata.test (Y.orbitRoot_invariant y f red.smooth v.val)
    ((map_ne_zero_iff φ hφinj).mpr hn)
  constructor
  · intro t ht
    change G.regularL t (φ v.val) = _ • φ v.val
    rw [← hφact, ← U.act_rep, (d.weights.mem_eig _).mp hv t ht, map_smul]
  · intro t ht
    change G.regularL t (φ v.val) = φ v.val
    rw [← hφact, show U.act t v.val = v.val from v.property t ht]

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- A common evaluation nonzero on all highest lines makes each
highest weight space at most one-dimensional. -/
theorem highest_proportional (e : C →ₐ[K] K)
    (h : ∀ (a : F.P) (v : Z.upperFixed F),
      v.val ∈ d.weight Z.rep a → v.val ≠ 0 → e v.val ≠ 0)
    {a : F.P} {v w : Z.upperFixed F} (hv : v.val ∈ d.weight Z.rep a)
    (hw : w.val ∈ d.weight Z.rep a) (hn : w.val ≠ 0) :
    v.val = (e v.val / e w.val) • w.val := by
  let c := e v.val / e w.val
  let z : Z.upperFixed F := v - c • w
  have hz : z.val ∈ d.weight Z.rep a := Submodule.sub_mem _ hv (Submodule.smul_mem _ c hw)
  have he : e z.val = 0 := by
    change e (v.val - c • w.val) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (h a w hw hn), sub_self]
  exact sub_eq_zero.mp (show z.val = 0 from by_contra fun hne => h a z hz hne he)

/-- Kernel filtrations are unnecessary with open-orbit data. In particular
this theorem takes neither a good filtration nor a power-lifting assumption. -/
theorem highest_lift_of_open [IsDomain S] (red : G.Reductive)
    (hJ : OppositionStable d J) (u : d.UpperIso V)
    {res : B →ₐ[K] Untwist K Y.firstInvariants}
    (heq : PointEquivariant V (firstUntwist Y red.smooth) res)
    (hB : Y.BorelOrbit y F)
    (hT : ∀ t ∈ torusFaceKernel d J, F.T.τ t ∈ Y.stabilizer y)
    (hδ : DeltaSurvives d J V res) :
    (∀ i : d.Λ, i ∈ survivingWeights u res ↔ i.val ∈ face d J) ∧
    (∀ (a : F.P) (v : (firstUntwist Y red.smooth).upperFixed F),
      v.val ∈ d.weight (firstUntwist Y red.smooth).rep a →
        ∃ w : V.upperFixed F, w.val ∈ d.weight V.rep a ∧ res w.val = v.val) := by
  let _ : IsDomain (Untwist K Y.firstInvariants) := inferInstanceAs (IsDomain Y.firstInvariants)
  obtain ⟨e, he⟩ := highest_detect red d J hB hT
  have hs := survives_of_delta red hJ u hδ
  constructor
  · intro i
    refine ⟨fun hi => ?_, hs i⟩
    let w : (firstUntwist Y red.smooth).upperFixed F :=
      ⟨res (highestVec u i).val, heq.map_upperFixed (highestVec u i).property⟩
    exact (he i.val w (heq.map_weight (highestVec_weight u i)) hi).2
  · intro a v hv
    by_cases hn : v.val = 0
    · exact ⟨0, Submodule.zero_mem _, by rw [Subalgebra.coe_zero, map_zero, hn]⟩
    have ha := (he a v hv hn).2
    let i : d.Λ := ⟨a, ha.1⟩
    let w : (firstUntwist Y red.smooth).upperFixed F :=
      ⟨res (highestVec u i).val, heq.map_upperFixed (highestVec u i).property⟩
    have hw : w.val ∈ d.weight (firstUntwist Y red.smooth).rep a :=
      heq.map_weight (highestVec_weight u i)
    have hp := highest_proportional (d := d) (Z := firstUntwist Y red.smooth) e
      (fun b z hz hne => (he b z hz hne).1) hv hw (hs i ha)
    refine ⟨(e v.val / e w.val) • highestVec u i,
      Submodule.smul_mem _ _ (highestVec_weight u i), ?_⟩
    rw [Subalgebra.coe_smul, map_smul]
    exact hp.symm

theorem open_lift_and_face [IsDomain S] (red : G.Reductive)
    (hJ : OppositionStable d J) (u : d.UpperIso V)
    {res : B →ₐ[K] Untwist K Y.firstInvariants}
    (heq : PointEquivariant V (firstUntwist Y red.smooth) res)
    (hB : Y.BorelOrbit y F)
    (hT : ∀ t ∈ torusFaceKernel d J, F.T.τ t ∈ Y.stabilizer y)
    (hδ : DeltaSurvives d J V res) :
    HaboushPowerLift d V (firstUntwist Y red.smooth) res ∧
      (∀ i : d.Λ, i ∈ survivingWeights u res ↔ i.val ∈ face d J) := by
  obtain ⟨hf, hl⟩ := highest_lift_of_open red hJ u heq hB hT hδ
  refine ⟨?_, hf⟩
  intro a v hv
  obtain ⟨w, hw, he⟩ := hl a v hv
  exact ⟨0, w, by simpa using hw, by simpa using he⟩

end Highest

end CharTwo.AstraSprint.Orbit
