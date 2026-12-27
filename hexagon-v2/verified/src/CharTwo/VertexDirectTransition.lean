import CharTwo.VertexDirectExt

/-!
# The directed system of internal Ext groups

For m ≤ k the map from stage m to stage k is induced by precomposition
with the actual quotient R / 𝔪^k → R / 𝔪^m. The same elementary cochain
map API will handle multiplication and group actions.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m k l n : ℕ} {j p : ℤ}

structure Chain (U : IndexedAlgebra K R ℤ) (m k : ℕ) (j p : ℤ) where
  map : ∀ n, Maps U m n →ₗ[K] Maps U k n
  grade : ∀ {n} {z : Maps U m n}, z ∈ maps U m n j → map n z ∈ maps U k n p
  commute : ∀ n z, d U k n (map n z) = map (n+1) (d U m n z)

namespace Chain
variable (F : Chain U m k j p)

def cycle (n : ℕ) : Z U m n j →ₗ[K] Z U k n p :=
  (F.map (n+1)).restrict fun z hz => ⟨F.grade hz.1, LinearMap.mem_ker.mpr
    ((F.commute _ z).trans (by rw [LinearMap.mem_ker.mp hz.2,map_zero]))⟩

theorem previous_map {y : Maps U m n} (hy : y ∈ previous U m n j) :
    F.map n y ∈ previous U k n p := by
  cases n with
  | zero =>
    rw [previous_zero,Submodule.mem_bot] at hy ⊢
    rw [hy,map_zero]
  | succ n =>
    rw [previous_succ] at hy ⊢
    exact F.grade hy

def induced (n : ℕ) : Piece U m n j →ₗ[K] Piece U k n p :=
  (B U m n j).liftQ ((ofCycle U k n p).comp (F.cycle n)) (by
    intro x hx
    obtain ⟨y,hy,he⟩ := (mem_B x).mp hx
    apply (ofCycle_zero _).mpr
    exact ⟨F.map n y,F.previous_map hy,(F.commute n y).trans (by rw [he];rfl)⟩)

theorem induced_ofCycle (x : Z U m n j) :
    F.induced n (ofCycle U m n j x) = ofCycle U k n p (F.cycle n x) := rfl

theorem cycle_one (x : Z U m n j) :
    (F.cycle n x).val 1 = F.map (n+1) x.val 1 := rfl

end Chain

def reduction (U : IndexedAlgebra K R ℤ) (h : m ≤ k) : Source U k →ₐ[R] Source U m :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)

theorem reduction_quotient (h : m ≤ k) (a : R) :
    reduction U h (quotient U k a) = quotient U m a := rfl

theorem reduction_graded (h : m ≤ k) {x : Source U k} (hx : x ∈ (grading U k).space j) :
    reduction U h x ∈ (grading U m).space j := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a,ha,rfl⟩

def pull (U : IndexedAlgebra K R ℤ) (h : m ≤ k) (j : ℤ) : Chain U m k j j where
  map n := LinearMap.lcomp K (I K R n) (reduction U h).toLinearMap
  grade hz i _ hx := hz i _ (reduction_graded h hx)
  commute _ _ := rfl

def transition (U : IndexedAlgebra K R ℤ) (h : m ≤ k) (n : ℕ) (j : ℤ) :
    Piece U m n j →ₗ[K] Piece U k n j := (pull U h j).induced n

theorem transition_ofCycle (h : m ≤ k) (x : Z U m n j) :
    transition U h n j (ofCycle U m n j x) = ofCycle U k n j ((pull U h j).cycle n x) := rfl

theorem pull_cycle_apply (h : m ≤ k) (x : Z U m n j) (b : Source U k) :
    ((pull U h j).cycle n x).val b = x.val (reduction U h b) := rfl

theorem pull_cycle_one (h : m ≤ k) (x : Z U m n j) :
    ((pull U h j).cycle n x).val 1 = x.val 1 := by rw [pull_cycle_apply,map_one]

theorem transition_id (x : Piece U m n j) : transition U le_rfl n j x = x := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  exact congrArg (ofCycle U _ _ _) (Subtype.ext (maps_ext (pull_cycle_one le_rfl z)))

theorem transition_comp (h : m ≤ k) (e : k ≤ l) (x : Piece U m n j) :
    transition U e n j (transition U h n j x) = transition U (h.trans e) n j x := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rw [transition_ofCycle,transition_ofCycle,transition_ofCycle]
  apply congrArg (ofCycle U _ _ _)
  apply Subtype.ext
  apply maps_ext
  rw [pull_cycle_one,pull_cycle_one,pull_cycle_one]

end
end CharTwo.Canonical.Direct
