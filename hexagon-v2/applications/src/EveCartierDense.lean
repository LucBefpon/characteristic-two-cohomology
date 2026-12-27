import EveCartierBase
import EveCartierFormula
import EveCartierTransport

/-!
# Normalized dense multiplier and the two actual choices

There is a unique square root of the product of the normalized highest
2ρ function with its opposite. It exists for every reductive datum here.
When ρ is a character it is literally the highest product in Lemma 8.1.
All operators below come from the original public or coordinated choice.
-/
noncomputable section
namespace EveCartier
open TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge FrobBridge.Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptEmbedding PhaseTwo.Trace JointEight
open PhaseTwo.ManuscriptPicard (canonical)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {B : G.Flag} {d : B.Data}

abbrev fullLabel (red : G.Reductive) (d : B.Data) : d.Λ := ⟨_,(sum_label red d).1⟩

/-- No choice of an integral half in this statement. -/
theorem square_pair (red : G.Reductive) (q : d.RootGroups) :
    ∃! w : Untwist K G.T, w^2 = product red q (fullLabel red d) := by
  obtain ⟨C,v,z,f⟩ := frame_at red q (dense_row red q).choose
  obtain ⟨u⟩ := (d.schemeTheoremB red).original.tate_weights.upper
  let i := fullLabel red d
  obtain ⟨ha,hh⟩ := high_spec red q i
  obtain ⟨c,_,h⟩ := line_scalar u i hh (frame_highest (red := red) f) ha f.nonzero
  have hw : (c • z)^2 = product red q i := by
    rw [smul_pow,f.square,product,h,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,sq]
  let : IsDomain (Untwist K G.T) := ((CharTwo.theoremA K).at_group G red).tate_ring.domain
  let := tate_char red
  exact ⟨_,hw,fun w he => frobenius_inj _ 2 (he.trans hw.symm)⟩

def multiplier (red : G.Reductive) (q : d.RootGroups) : Untwist K G.T :=
  (square_pair red q).exists.choose

theorem multiplier_product (red : G.Reductive) (q : d.RootGroups) (i : d.Λ)
    (hi : i.val + i.val = d.rootSum) : multiplier red q = product red q i := by
  have h : i+i = fullLabel red d := Subtype.ext hi
  apply (square_pair red q).unique (square_pair red q).exists.choose_spec
  rw [product,mul_pow,← map_pow,high_square,h,product]

theorem multiplier_scalar {red : G.Reductive} {p : d.RootGroups}
    {j : Untwist K G.T →ₐ[K] A} {C : Untwist K G.T →+ Untwist K G.T} {v z : Untwist K G.T}
    (f : Frame p (G.tateUntwist red.smooth) j C v z) (q : d.RootGroups) :
    ∃ c : K, c ≠ 0 ∧ multiplier red q = c • z := by
  obtain ⟨ha,hh⟩ := high_spec red q (fullLabel red d)
  exact section_scalar (red := red) f q ha hh (square_pair red q).exists.choose_spec

theorem dense_degree (red : G.Reductive) (q : d.RootGroups) :
    multiplier red q ∈ piece red d.D ∧
    Shift (fun k x => x ∈ piece red k) 0 (denseOperator red d) := by
  obtain ⟨C,v,z,f⟩ := frame_at red q (dense_row red q).choose
  obtain ⟨c,_,h⟩ := multiplier_scalar (red := red) f q
  rw [dense_eq (red := red) f,h]
  exact ⟨Submodule.smul_mem _ c (multiplier_degree (red := red) f),splitting_degree (red := red) f⟩

theorem dense_volume (red : G.Reductive) (d : B.Data) :
    ∃ ω : canonical K (Fin d.D) (Untwist K G.T),
      Function.Bijective (fun a : Untwist K G.T => a • ω) ∧
      (∀ g : G.Point K, CanonicalOrbit.pushForm
        (Isomorphism.actEquiv (G.tateUntwist red.smooth) g) ω = ω) ∧
      ∀ (q : d.RootGroups) (hn : q.n^2 = 1) (P : zariski (charts (tateRoot red hn))),
        ∃ (x : Fin d.D → Untwist K G.T) (a : Untwist K G.T), dx K x = a • ω ∧ a ∉ P.val.asIdeal := by
  let p := (d.orderSectionData red).parameters
  obtain ⟨C,v,z,f⟩ := frame_at red p (dense_row red p).choose
  let := tate_char red
  let := finite_untwist_tate red p
  obtain ⟨ω,hω,hg,_⟩ := invariant_volume red f (dimension red d)
  exact ⟨ω,hω,hg,fun q hn => regular_coordinates (red := red) f q hn ω hω⟩

/-- The chosen raw invariant generator, the chosen untwisted cup
operator and the actual source in a single normalization equation. -/
theorem dense_cup (red : G.Reductive) (q : d.RootGroups) (hn : q.n^2 = 1) :
    let T := (invariant_cup red d).choose
    let D := (FrobBridge.coordinated red d).choose_spec.choose_spec.choose
    let t := (cupMap red (multiplier red q)).val
    let e := toTate red
    let r := openSection K (U := charts (tateRoot red hn)) ⊤
    ∃ b : K, b ≠ 0 ∧ T t = algebraMap K G.H (b^2) ∧
      (∀ y : Untwist K G.H, T (t*y.val) = (b^2) • (D y).val) ∧
      ∀ y, r (e (T (t*y))) =
        b • sectionsOf (marked (denseSource red q hn)) ⊤ (r (e y)) := by
  intro T D t e r
  obtain ⟨C,v,z,f⟩ := frame_at red q hn
  obtain ⟨b,hb,h1,h,hD⟩ := cup_trace (red := red) f (invariant_cup red d).choose_spec.1
    (multiplier_scalar (red := red) f q)
  refine ⟨b,hb,h1,(hD D).mp ?_,fun y => ?_⟩
  · rw [← coordinated_eq (red := red) f]
    exact (FrobBridge.coordinated red d).choose_spec.choose_spec.choose_spec.2.2.1
  rw [marked_coords, dense_eq (red := red) f]
  exact (congrArg r (h y)).trans (map_smul r b _)

#print axioms square_pair
#print axioms multiplier_product
#print axioms multiplier_scalar
#print axioms dense_degree
#print axioms dense_volume
#print axioms dense_cup
end EveCartier
end
