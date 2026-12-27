import PhaseTwo.ManuscriptAtlasReturn

/-!
# Openness of the return and stability at all points
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
local notation "ev" => AffineGroup.specialize

theorem RegularAction.return_generator (hr : RegularAction X T) (hs : Stalk P L I) (t : T) :
    Near (fun g => ∀ Q : Ideal T, Sends (translate X E g) P Q →
      Germ Q (translate X E g⁻¹ t)) := by
  obtain ⟨a,b,hb,he⟩ := hr.family hs.prime t
  have hn : translate X E 1 (ev T (1 : G.Point K)⁻¹ b : E) ∉ idealSet I := by
    rw [inv_one,ChartModel.translate_one,←vanish_iff hs,vanish_base hs]
    exact hb
  refine ((hr.coefficients hs.prime b).unit hs hn).mono fun g hg Q hq => ?_
  exact ⟨_,_,fun hk => hg ((vanish_iff hs).mp ((hq _).mpr hk)),he g⁻¹⟩

theorem RegularAction.generator (hr : RegularAction X T) (hp : P.IsPrime) (t : T) :
    Near (fun g => Germ P (translate X E g t)) := by
  obtain ⟨a,b,hb,he⟩ := hr.family hp t
  exact (avoid hb).mono fun g hg => ⟨_,_,hg,he g⟩

variable [Algebra.FiniteType K T] [IsFractionRing T E] {H : Subgroup (G.Point K)}

theorem RegularAction.returns (hr : RegularAction X T) (hs : Stalk P L I) :
    Near (fun g => Defined (translate X E g) P ∧ ∀ Q : Ideal T, Q.IsPrime →
      Sends (translate X E g) P Q → Defined (translate X E g⁻¹) Q) := by
  obtain ⟨s,hg⟩ := Algebra.FiniteType.out (R := K) (A := T)
  have hd := Near.finset s (r := fun g t => Germ P (translate X E g t))
    fun t _ => hr.generator hs.prime t
  have hi := Near.finset s (r := fun g t => ∀ Q : Ideal T,
    Sends (translate X E g) P Q → Germ Q (translate X E g⁻¹ t))
    fun t _ => hr.return_generator hs t
  refine (hd.and hi).mono fun g hh => ⟨Defined.generate hg hs hh.1,fun Q hq he => ?_⟩
  obtain ⟨L',I',hs'⟩ := stalk_exists hq
  exact Defined.generate hg hs' fun t ht => hh.2 t ht Q he

theorem ClosedStable.stable (h : ClosedStable X H Z) (hr : RegularAction X T) :
    Stable X H Z := by
  intro P hp hz s hs
  obtain ⟨L,I,hl⟩ := stalk_exists hp
  have hn : translate X E 1 s ∉ idealSet I := by
    rw [ChartModel.translate_one,←vanish_iff hl,vanish_base hl]
    exact hs
  obtain ⟨a,ha,he⟩ := ((hr.returns hl).and ((hr.family hp s).unit hl hn)).inv
  refine ⟨a,ha,fun g hg hag => ?_⟩
  obtain ⟨⟨hd,hr'⟩,ht⟩ := he g hag
  obtain ⟨Q,hq,hf⟩ := hd.image hl
  refine ⟨Q,hq,fun x hx => (hf x).mp (h.generic _ (H.inv_mem hg) hp hz hd x hx),
    fun hh => ht ((vanish_iff hl).mp ((hf _).mpr hh)),?_⟩
  simpa only [inv_inv] using hf.germs hl hq (hr' Q hq hf)

end
end PhaseTwo.ManuscriptEmbedding.Atlas
