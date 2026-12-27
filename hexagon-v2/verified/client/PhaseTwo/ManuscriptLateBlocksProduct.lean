import PhaseTwo.ManuscriptLateBlocksFlat
import PhaseTwo.ManuscriptLateProductGroup

/-! # Theorem 12.6, the product of the two complementary factors -/
namespace PhaseTwo.ManuscriptLate.Blocks
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G}
attribute [local instance] tensor_finiteType

theorem pair {R : Type} [CommRing R] [Algebra K R] (x : L.Point R) (y : M.Point R) :
    ∃ z : (prodGroup L M).Point R, (fstHom L M).point z = x ∧ (sndHom L M).point z = y := by
  obtain ⟨z,hz⟩ := (Product.points L M R).surjective (x,y)
  exact ⟨z,congrArg Prod.fst hz,congrArg Prod.snd hz⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K C]

theorem reductive (h : L.Reductive) (k : M.Reductive) : (prodGroup L M).Reductive := by
  have hc : (prodGroup L M).GeometricallyConnected :=
    fun D _ _ _ => prodGroup_connected (h.connected D) (k.connected D)
  let := Smooth.domain (G := prodGroup L M) (prodGroup_smooth (G₁ := L) (G₂ := M) h.smooth k.smooth) hc
  apply Residual.reductive
  intro S hn hu
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro z hz
  apply Product.point_ext
  · rw [map_one]
    exact Cover.kill_unipotent h (fun x => by obtain ⟨y,hy,_⟩ := pair x (1 : M.Point K)
                                              exact ⟨y,hy⟩) hn hu hz
  rw [map_one]
  exact Cover.kill_unipotent k (fun x => by obtain ⟨y,_,hy⟩ := pair (1 : L.Point K) x
                                            exact ⟨y,hy⟩) hn hu hz

theorem perfect_pair {X Y : Type} [Group X] [Group Y]
    (h : _root_.commutator X = ⊤) (k : _root_.commutator Y = ⊤) :
    _root_.commutator (X × Y) = ⊤ := by
  have mem {D : Type} [Group D] (e : _root_.commutator D = ⊤) (f : D →* X × Y) (d : D) :
      f d ∈ _root_.commutator (X × Y) := by
    have hle : (_root_.commutator D).map f ≤ _root_.commutator (X × Y) := by
      rw [_root_.commutator_def,Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hle ⟨d,by rw [e]; exact Subgroup.mem_top _,rfl⟩
  apply top_unique
  rintro ⟨x,y⟩ _
  have hx : (x,(1 : Y)) ∈ _root_.commutator (X × Y) := mem h (MonoidHom.inl X Y) x
  have hy : ((1 : X),y) ∈ _root_.commutator (X × Y) := mem k (MonoidHom.inr X Y) y
  simpa only [Prod.mk_mul_mk,mul_one,one_mul] using Subgroup.mul_mem _ hx hy

theorem semisimple (h : Semisimple L) (k : Semisimple M) : Semisimple (prodGroup L M) :=
  semisimple_of_perfect (reductive h.reductive k.reductive)
    (perfect_quotient (Product.points L M K).symm.toMonoidHom
      (Product.points L M K).symm.surjective (perfect_pair h.perfect k.perfect))

end
end PhaseTwo.ManuscriptLate.Blocks
