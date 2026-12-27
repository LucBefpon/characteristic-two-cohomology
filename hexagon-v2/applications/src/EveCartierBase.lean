import EveCartierIdentity
import Char2AtlasResidue
import CharTwo.VertexFDescent

/-!
# Recovering the affine tests directly from the public base statement

The argument uses its field extension and its preservation of the
residue ideals of the actual affine prime divisors. This covers any
choice from the public statement of JointEight.dense_embedding.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptEmbedding PhaseTwo.Trace
open TopologicalSpace PrimeSpectrum
open Char2Atlas (Base.Splits PrimeDivisor baseOn mem_vanishing)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction R} {S : R →+ R}

theorem canonical_restrict [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E] {D : E →+ E} (e : Extension S D) (h : RationalCanonical d X D) :
    BCanonical d X S := by
  have hi := IsFractionRing.injective R E
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    apply hi
    rw [← e.base,map_mul,map_pow,h.linear,e.base,map_mul]
  · apply hi
    rw [← e.base,map_one,h.one]
  · intro t x
    apply hi
    rw [← translate_base,← e.base,h.torus,translate_base,e.base]
  intro α hα r
  obtain ⟨V,hV,hv⟩ := h.root α hα r
  have h₁ (x : R) : ∃ y : R, V (algebraMap R E x)*1 = algebraMap R E y := by
    refine ⟨X.act (r.plus.u 1) (S (X.act (r.plus.u 1)⁻¹ x)) - S x,?_⟩
    have ht := hv 1 (algebraMap R E x)
    rw [translate_base,e.base,translate_base,e.base,one_smul] at ht
    rw [mul_one,map_sub,ht,add_sub_cancel_left]
  obtain ⟨U,hU,hu⟩ := hV.restrict hi h₁
  refine ⟨U,hU,fun t x => hi ?_⟩
  have ht := hv t (algebraMap R E x)
  rw [translate_base,e.base,translate_base,e.base] at ht
  have hs : algebraMap R E (t • x) = t • algebraMap R E x :=
    map_smul (IsScalarTower.toAlgHom K R E) t x
  rw [ht,map_add,hu,mul_one,hs]

theorem geometric_divisor [IsDomain R] {P : Ideal R} (hp : Divisor P) :
    PrimeDivisor {q : PrimeSpectrum R | P ≤ q.asIdeal} := by
  let p : PrimeSpectrum R := ⟨P,hp.1⟩
  have he : {q : PrimeSpectrum R | P ≤ q.asIdeal} = closure ({p} : Set (PrimeSpectrum R)) :=
    Set.ext fun q => (le_iff_mem_closure (x := p) (y := q))
  refine ⟨he.symm ▸ isClosed_closure,he.symm ▸
    isIrreducible_iff_closure.mpr isIrreducible_singleton,?_,?_⟩
  · intro ht
    have h : (⊥ : PrimeSpectrum R) ∈ {q : PrimeSpectrum R | P ≤ q.asIdeal} := by
      rw [ht]; exact Set.mem_univ _
    exact hp.2.1 (bot_unique h)
  intro W hc hir hsub hn
  let Q := vanishingIdeal W
  have hw (q : PrimeSpectrum R) : q ∈ W ↔ Q ≤ q.asIdeal := by
    change q ∈ W ↔ q ∈ zeroLocus (vanishingIdeal W : Set R)
    rw [zeroLocus_vanishingIdeal_eq_closure,hc.closure_eq]
  have hq : Q.IsPrime := isIrreducible_iff_vanishingIdeal_isPrime.mp hir
  have hne : Q ≠ ⊥ := by
    intro hz
    apply hn
    exact Set.eq_univ_of_forall fun q => (hw q).mpr (hz ▸ bot_le)
  have hle := hp.2.2 Q hq hne ((hw p).mp (hsub (show P ≤ P from le_rfl)))
  exact fun q h => hle.trans ((hw q).mp h)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem base_divisors [IsDomain R] (red : G.Reductive) (s : Base.Splits d X S)
    (P : Ideal R) (hp : Divisor P) (hs : BStable F X P) :
    ∀ a ∈ P, S a ∈ P := by
  let E := FractionRing R
  let := Char2Atlas.Base.localRings K R E
  let o := Char2Atlas.Base.self (K := K) (R := R) (E := E)
  let Z := {q : PrimeSpectrum R | P ≤ q.asIdeal}
  have hZ : (Char2Atlas.Base.action X E).Invariant F.plus Z := by
    intro g hg q hq
    rw [(d.halves red).1] at hg
    obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := F.T.half_mem.mp hg
    have hu' : u ∈ F.U := by rw [(d.radicals red).1]; exact hu
    intro x hx
    change X.act (F.T.τ t * u) x ∈ q.asIdeal
    rw [X.act_mul,AlgHom.comp_apply]
    exact hq (hs.torus t _ (hs.upper u hu' x hx))
  have mem (a : R) :
      baseOn o.regular le_rfl a ∈ Char2Atlas.vanishing (Char2Atlas.Base.rings K R E) Z ⊤ ↔
        a ∈ P := by
    rw [mem_vanishing]
    simp only [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,o.residue]
    exact ⟨fun h => h ⟨⟨P,hp.1⟩,by trivial⟩ (show P ≤ P from le_rfl),fun h q hq => hq h⟩
  obtain ⟨_,_,_,τ,hτ⟩ := s E
  intro a ha
  have h := hτ.borel Z (geometric_divisor hp) hZ ⊤ _ ((mem a).mpr ha)
  rw [hτ.base] at h
  exact (mem _).mp h

variable {red : G.Reductive} {p : d.RootGroups} {j : Untwist K G.T →ₐ[K] A}
    {C T : Untwist K G.T →+ Untwist K G.T} {v z : Untwist K G.T}

theorem base_eq (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (s : Base.Splits d (G.tateUntwist red.smooth) T) : T = sectionMap C z := by
  let := red.domain
  let := Function.Injective.isDomain j f.chart.inj
  obtain ⟨_,e,h,_⟩ := s (FractionRing (Untwist K G.T))
  exact divisors_eq (red := red) f (canonical_restrict e h) (base_divisors red s)

open QuotAtlas FrobBridge JointEight

/-- Just the public existential choice, given a short name because
the full conclusion of dense_embedding includes all embeddings. -/
abbrev denseOperator (red : G.Reductive) (d : F.Data) :=
  (JointEight.dense_embedding red d).choose_spec.choose

theorem dense_eq (f : Frame p (G.tateUntwist red.smooth) j C v z) :
    denseOperator red d = sectionMap C z :=
  base_eq (red := red) f (JointEight.dense_embedding red d).choose_spec.choose_spec.choose

/-- A proof at precisely the public operator and mark. Any proof of
this proposition, including the one returned by dense_embedding, gives
definitionally the same marked morphism by proof irrelevance. -/
theorem denseSource (red : G.Reductive) (q : d.RootGroups) (hn : q.n^2 = 1) :
    SourceAndTargets red d (G.tateUntwist red.smooth) (tateRoot red hn) (denseOperator red d)
      (splittingOnly (G.tateUntwist red.smooth)) :=
  by
    obtain ⟨C,v,z,f⟩ := frame_at red q hn
    rw [dense_eq (red := red) f]
    exact (dense_targets red (frame_charts (red := red) f) q).choose_spec.2

/-- The proof argument in the body of JointEightDense.lean:113–123. -/
theorem coordinatedSource (red : G.Reductive) (q : d.RootGroups) (hn : q.n^2 = 1) :
    SourceAndTargets red d (G.tateUntwist red.smooth) (tateRoot red hn)
      (FrobBridge.coordinated red d).choose_spec.choose (splittingOnly (G.tateUntwist red.smooth)) :=
  ((FrobBridge.coordinated red d).choose_spec.choose_spec.choose_spec.2.2.2.1 q).choose_spec.2

omit [IsAlgClosed K] in
theorem marked_congr {u : R →ₐ[K] A} {V : R →+ R} {H : Further X}
    (m : SourceAndTargets red d X u S H) (n : SourceAndTargets red d X u V H)
    (h : S = V) : marked m = marked n := by
  subst S
  rfl

/-- Equality in FromFrob on the given localization sheaf. -/
theorem marked_frame (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (q : d.RootGroups) (hn : q.n^2 = 1) :
    marked (denseSource red q hn) =
      marked (dense_targets red (frame_charts (red := red) f) q).choose_spec.2 :=
  marked_congr _ _ (dense_eq (red := red) f)

theorem marked_choices (red : G.Reductive) (q : d.RootGroups) (hn : q.n^2 = 1) :
    marked (denseSource red q hn) = marked (coordinatedSource red q hn) := by
  obtain ⟨C,v,z,f⟩ := frame_at red q hn
  exact marked_congr _ _ ((dense_eq (red := red) f).trans (coordinated_eq (red := red) f).symm)

#print axioms canonical_restrict
#print axioms geometric_divisor
#print axioms base_divisors
#print axioms base_eq
#print axioms dense_eq
#print axioms denseSource
#print axioms coordinatedSource
#print axioms marked_congr
#print axioms marked_frame
#print axioms marked_choices
end EveCartier
end
