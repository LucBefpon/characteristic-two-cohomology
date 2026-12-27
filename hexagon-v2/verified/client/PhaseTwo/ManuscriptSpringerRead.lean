import PhaseTwo.ManuscriptSpringerWord

/-!
# Reading a layer of root coordinates from the residual curve
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [Infinite K] [Fintype ι]
namespace Frame
variable {e : Frame F η ι} {s u : Finset ι} {w v : Patch G ι}

theorem Word.mem (h : e.Word s w) (t : ι → K) : atPoint w t ∈ F.T.rising η :=
  h.positive η t (fun i _ _ => by rw [e.degree_eq]; exact_mod_cast e.positive i)

omit [Infinite K] [Fintype ι] in
theorem substitute (a : ι → A) (x : G.Point K) (w : Patch G ι) :
    Point.extend x.eval (Point.extend (MvPolynomial.aeval a) w) =
      atPoint w (fun i => x.eval (a i)) := by
  rw [Point.extend_extend,MvPolynomial.comp_aeval]
  rfl

theorem read (e : Frame F η ι) (hn : 0 < n) {w : Patch G ι}
    (hw : e.Word (e.layer n) w) (y : G.Point A) :
    ∃ a : ι → A, ∀ x : G.Point K, OrderAt η n (Point.extend x.eval y) →
      OrderAt η (n+1) ((atPoint w (fun i => x.eval (a i)))⁻¹ * Point.extend x.eval y) := by
  choose b hb using fun i => regular_coeff F η hn (e.b i)
  refine ⟨fun i => y.eval (b i),fun x hx => ?_⟩
  obtain ⟨v,hv,he⟩ := hx.leading hn
  have hu : e.initialVector (e.layer n) n (fun i => x.eval (y.eval (b i))) = v := by
    obtain ⟨hy,_,hc⟩ := hv
    rw [initialVector,layer,Finset.filter_filter]
    simp only [and_self]
    refine Eq.trans ?_ (e.spans n hn v he)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [←hc,hb i,Point.extend_eval]
  have hh := hw.starts n hn (fun i hi => (Finset.mem_filter.mp hi).2.ge)
    (fun i => x.eval (y.eval (b i)))
  rw [hu] at hh
  have hz := (hh.inv hn).mul hv hn
  rw [neg_add_cancel] at hz
  exact hz.step hn

def Approx (e : Frame F η ι) (n : ℕ) : Prop :=
  ∃ (w : Patch G ι) (a : ι → A), e.Word (e.cut n) w ∧
    ∀ x ∈ F.T.rising η, OrderAt η n ((atPoint w (fun i => x.eval (a i)))⁻¹ * x)

end Frame

end
end PhaseTwo.ManuscriptSpringer
