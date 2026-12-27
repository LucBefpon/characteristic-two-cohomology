import PhaseTwo.ManuscriptEarlyKoszulCover

/-! # Linearity of a quotient from its presentation and first syzygy -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]
variable [Fintype I] {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]
variable {C : Type} [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C]

variable {M : Parts R B} {N : Parts R C} {p : B →ₗ[A] C}

omit [Fintype I] [Module K B] [IsScalarTower K A B] in
theorem Arrow.chain (h : ∀ i, f.col i ∈ cycles g R.reg (X.deg i)) (x : X.idx → B) :
    g.act B (f.act B x) = 0 := by
  change action g.col B (action f.col B x) = 0
  have he : (fun i => action g.col A (f.col i)) = 0 :=
    funext fun i => (cycles_iff.mp (h i)).2
  rw [action_comp,he]
  funext i
  simp [action_apply]

omit [Fintype I] in
theorem Onto.connect {x : X.idx → B} (hx : x ∈ rows M X a)
    (hc : ∀ i, f.col i ∈ cycles g R.reg (X.deg i))
    (hy : f.act C (p ∘ x) = 0) : f.act B x ∈ cycles g (kpart M p) a := by
  refine cycles_iff.mpr ⟨krows_iff.mpr ⟨f.graded hx,?_⟩,Arrow.chain hc x⟩
  rwa [← f.natural]

theorem Onto.up (hp : Onto M N p) (hM : Linear M n r)
    (hK : ∀ j, j < n → Linear (kpart M p) j (r+1)) : Linear N n r := by
  intro j hj X Y f hf a ha y hy
  obtain ⟨h,h₀⟩ := cycles_iff.mp hy
  obtain ⟨x,hx,rfl⟩ := hp.rows_lift h
  cases hf with
  | start =>
    have hz : x ∈ cycles (Arrow.zero R (origin I) (origin I)) M a :=
      cycles_iff.mpr ⟨hx,Arrow.zero_apply x⟩
    exact hp.trivial (hM 0 hj _ Stage.start a ha hz)
  | @step m X Y Z g f prev pure cols lift minimal =>
    have hk := Onto.connect hx cols h₀
    obtain ⟨z,hz,he⟩ := Leads.solve lift prev
      (hK m (by omega) m le_rfl g prev) (by omega : (m:ℤ)+↑(r+1:ℕ) < size a) hk
    obtain ⟨hz,hz'⟩ := krows_iff.mp hz
    have ht : x-z ∈ cycles f M a :=
      cycles_iff.mpr ⟨Submodule.sub_mem _ hx hz,by rw [map_sub,he,sub_self]⟩
    have hu := hp.trivial (hM (m+1) hj f (Stage.step prev pure cols lift minimal) a ha ht)
    have hxy : p ∘ (x-z) = p ∘ x := by
      funext i
      change p (x i - z i) = p (x i)
      rw [map_sub,show p (z i) = 0 from congrFun hz' i,sub_zero]
    rwa [hxy] at hu

end
end PhaseTwo.Manuscript.Koszul
