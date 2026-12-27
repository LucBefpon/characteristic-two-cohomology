import PhaseTwo.ManuscriptLateSmallPrimitive

/-! # Corollary 12.4, the Spin₅ preimage equals the alternating cone as a scheme -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}
open CharTwo.AstraSprint.Lines CharTwo.PhaseTwo.AC
open PhaseTwo.Rep PhaseTwo.DerivedCover
open CharTwo.Extension.Rigidity CharTwo.Vertex
attribute [local instance] tensor_finiteType Sp.finite
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
attribute [local instance] Pf.alt_domain Pf.alt_char
variable (K)
abbrev I₅ := preideal (spin₅ K) 1 (vector₅ K)

theorem factor (q : (spin₅ K).Cone →ₐ[K] Pf.AltRing K 2 2)
    (he : (Sp.coneZ K 2).map q = Pf.alternating K 2 2) :
    I₅ K ≤ RingHom.ker q := by
  let Z := Sp.coneZ K 2
  have h := Pf.alt_facts K 2 2
  have hz : (p₅ Z).map q = 0 := by
    change (p₅ (Sp.coneZ K 2)).map q.toRingHom = 0
    rw [p₅_map,show (Sp.coneZ K 2).map q.toRingHom = _ from he]
    exact (primitive_iff _ h.alt.transpose).mpr ⟨h.alt,h.scalar 1 le_rfl (by decide)⟩
  intro f hf
  let := SO.finite 2
  let := Algebra.FiniteType.of_surjective (Pf.proj K 2 2 true)
    (Ideal.Quotient.mkₐ_surjective K (Pf.rankIdeal K 2 2 true))
  apply IsNilpotent.eq_zero
  apply (vanishes_iff_radical K ⊥ (q f)).mp
  intro p _
  have hp : (p₅ Z).map (p.comp q) = 0 := by
    change ((p₅ Z).map q).map p = 0
    rw [hz]
    exact Matrix.ext fun _ _ => map_zero p
  exact body_le (p₅ Z) (v₅ Z) (p.comp q) hp hf

theorem factors_back (q : (spin₅ K).Cone →ₐ[K] Pf.AltRing K 2 2)
    (he : (Sp.coneZ K 2).map q = Pf.alternating K 2 2) :
    RingHom.ker q ≤ I₅ K := by
  let Q := (spin₅ K).Cone ⧸ I₅ K
  let p := Ideal.Quotient.mkₐ K (I₅ K)
  let j := Ideal.Quotient.liftₐ _ q (fun _ h => factor K q he h)
  let : Nontrivial Q := j.toRingHom.domain_nontrivial
  let : CharP Q 2 := charP_of_injective_algebraMap (algebraMap K Q).injective 2
  let Z := (Sp.coneZ K 2).map p
  have hs : Z.transpose = Z := by rw [show Z = _ from rfl,← Matrix.transpose_map,(cone_facts K 2).1]
  have hz : Z * sympJ Q 2 * Z = 0 := by
    have h := congrArg p.toRingHom.mapMatrix (cone_facts K 2).2
    rw [map_mul,map_mul,Sp.transport,map_zero] at h
    exact h
  have hp : p₅ Z = 0 := by
    change p₅ ((Sp.coneZ K 2).map p.toRingHom) = 0
    rw [← p₅_map]
    exact Matrix.ext fun i j => Ideal.Quotient.eq_zero_iff_mem.mpr
      (body_mem (p₅ (Sp.coneZ K 2)) (v₅ (Sp.coneZ K 2)) i j)
  have hcut := primitive_cuts K Z hs hz hp
  let u : Pf.AltRing K 2 2 →ₐ[K] Q :=
    Ideal.Quotient.liftₐ _ (Pf.evaluation K Z 0) fun _ h => (Pf.eval_test hcut.alt _).mpr hcut h
  have hu : u.comp q = p := by
    apply Sp.coneZ_ext
    change ((Sp.coneZ K 2).map q).map u = Z
    rw [he]
    exact Pf.eval_p (K := K) hcut.alt 0
  intro f hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change p f = 0
  rw [← hu,AlgHom.comp_apply,show q f = 0 from hf,map_zero]

end
end PhaseTwo.ManuscriptLate.Small
