import CharTwo.DegreeTableBridge

/-!
# Fast kernel-checked `CartanSystem` builder for finite root systems

Provides a balanced binary search tree (`RTree`) keyed by simple-root
coordinate lists (`List ℤ`), together with purely computable Boolean
verifiers for:
* strict ordering (implying `Nodup` and unique lookup),
* simple-root membership, positivity, simple-reflection closure, and
  coroot equivariance in `O(n · N · log N)` kernel steps,
* recursive Kostant cascade verification (`Cascade`),
* `w₀` action on simple roots and computation of `η` and `2ρ^∨`.

All verifications are proved sound and run via pure kernel reduction
(`decide`), with no `native_decide` or external axioms.
-/
namespace CharTwo.DegreeTable
open CharTwo
set_option autoImplicit false

/-- Lexicographic order on `List ℤ` for BST keying. -/
def listLt : List ℤ → List ℤ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a > b then false else listLt as bs

theorem listLt_irrefl (xs : List ℤ) : listLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    unfold listLt
    simp only [lt_irrefl, ↓reduceIte, ih]

theorem listLt_trans {xs ys zs : List ℤ} (h1 : listLt xs ys = true) (h2 : listLt ys zs = true) :
    listLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => simp [listLt] at h1
    | cons _ _ =>
      cases zs with
      | nil => simp [listLt] at h2
      | cons _ _ => rfl
  | cons a as ih =>
    cases ys with
    | nil => simp [listLt] at h1
    | cons b bs =>
      cases zs with
      | nil => simp [listLt] at h2
      | cons c cs =>
        unfold listLt at h1 h2 ⊢
        by_cases hab : a < b
        · rw [ite_eq_left hab] at h1
          by_cases hbc : b < c
          · rw [ite_eq_left (lt_trans hab hbc)]
          · rw [ite_eq_right hbc] at h2
            by_cases hcb : c < b
            · simp [hcb] at h2
            · have hbe : b = c := by omega
              subst hbe; rw [ite_eq_left hab]
        · rw [ite_eq_right hab] at h1
          by_cases hba : b < a
          · simp [hba] at h1
          · have hae : a = b := by omega
            subst hae
            rw [ite_eq_right hba] at h1
            by_cases hbc : a < c
            · rw [ite_eq_left hbc]
            · rw [ite_eq_right hbc] at h2 ⊢
              by_cases hca : c < a
              · simp [hca] at h2
              · rw [ite_eq_right hca] at h2 ⊢
                exact ih h1 h2

theorem listLt_ne {xs ys : List ℤ} (h : listLt xs ys = true) : xs ≠ ys := by
  intro heq; subst heq; rw [listLt_irrefl] at h; cases h

theorem listLt_total {xs ys : List ℤ} (hne : xs ≠ ys) :
    listLt xs ys = true ∨ listLt ys xs = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact (hne rfl).elim
    | cons _ _ => exact Or.inl rfl
  | cons a as ih =>
    cases ys with
    | nil => exact Or.inr rfl
    | cons b bs =>
      unfold listLt
      by_cases hab : a < b
      · left; rw [ite_eq_left hab]
      · by_cases hba : b < a
        · right; rw [ite_eq_left hba]
        · have he : a = b := by omega
          subst he
          have hne' : as ≠ bs := fun h => hne (by rw [h])
          simp only [lt_irrefl, ↓reduceIte]
          exact ih hne'

/-- Balanced binary search tree storing `(root, coroot)` pairs. -/
inductive RTree where
  | empty : RTree
  | node : List ℤ → List ℤ → RTree → RTree → RTree
  deriving DecidableEq

namespace RTree

def lookup : RTree → List ℤ → Option (List ℤ)
  | empty, _ => none
  | node k v l r, x =>
    if listLt x k then l.lookup x
    else if listLt k x then r.lookup x
    else some v

def toList : RTree → List (List ℤ × List ℤ)
  | empty => []
  | node k v l r => l.toList ++ (k, v) :: r.toList

def toRoots : RTree → List (List ℤ)
  | empty => []
  | node k _ l r => l.toRoots ++ k :: r.toRoots

theorem toRoots_eq_map_fst (t : RTree) : t.toRoots = t.toList.map Prod.fst := by
  induction t with
  | empty => rfl
  | node k v l r ihl ihr =>
    simp [toRoots, toList, ihl, ihr]

def isBounded (lo hi : Option (List ℤ)) : RTree → Bool
  | empty => true
  | node k _ l r =>
    (match lo with | none => true | some a => listLt a k) &&
    (match hi with | none => true | some b => listLt k b) &&
    l.isBounded lo (some k) &&
    r.isBounded (some k) hi

theorem lookup_mem {t : RTree} {k v : List ℤ} (h : t.lookup k = some v) :
    (k, v) ∈ t.toList := by
  induction t with
  | empty => simp [lookup] at h
  | node k' v' l r ihl ihr =>
    unfold lookup at h
    by_cases h1 : listLt k k' = true
    · rw [ite_eq_left h1] at h
      exact List.mem_append_left _ (ihl h)
    · rw [ite_eq_right h1] at h
      by_cases h2 : listLt k' k = true
      · rw [ite_eq_left h2] at h
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihr h))
      · rw [ite_eq_right h2] at h
        have hk : k = k' := by
          by_contra hne
          rcases listLt_total hne with ha | hb
          · exact h1 ha
          · exact h2 hb
        injection h with hv
        subst hk hv
        exact List.mem_append_right _ (List.mem_cons_self ..)

theorem mem_bounds {t : RTree} {lo hi : Option (List ℤ)} (hb : t.isBounded lo hi = true)
    {k : List ℤ} (hk : k ∈ t.toRoots) :
    (∀ a, lo = some a → listLt a k = true) ∧ (∀ b, hi = some b → listLt k b = true) := by
  induction t generalizing lo hi with
  | empty => simp [toRoots] at hk
  | node k' _ l r ihl ihr =>
    simp only [isBounded, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨hlo, hhi⟩, hbl⟩, hbr⟩ := hb
    simp only [toRoots, List.mem_append, List.mem_cons] at hk
    rcases hk with hl | rfl | hr
    · obtain ⟨h1, h2⟩ := ihl hbl hl
      refine ⟨h1, fun b hb' => ?_⟩
      subst hb'
      exact listLt_trans (h2 k' rfl) hhi
    · exact ⟨fun a ha => by subst ha; exact hlo, fun b hb' => by subst hb'; exact hhi⟩
    · obtain ⟨h1, h2⟩ := ihr hbr hr
      refine ⟨fun a ha => ?_, h2⟩
      subst ha
      exact listLt_trans hlo (h1 k' rfl)

theorem toRoots_nodup {t : RTree} {lo hi : Option (List ℤ)} (hb : t.isBounded lo hi = true) :
    t.toRoots.Nodup := by
  induction t generalizing lo hi with
  | empty => simp [toRoots]
  | node k _ l r ihl ihr =>
    simp only [isBounded, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨_, _⟩, hbl⟩, hbr⟩ := hb
    rw [toRoots, List.nodup_append]
    refine ⟨ihl hbl, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun hkr => ?_, ihr hbr⟩
      have hlt := (mem_bounds hbr hkr).1 k rfl
      exact listLt_ne hlt rfl
    · intro x hx y hy heq
      subst heq
      have hxl := (mem_bounds hbl hx).2 k rfl
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact listLt_ne hxl rfl
      · have hxr := (mem_bounds hbr hyr).1 k rfl
        exact listLt_ne (listLt_trans hxl hxr) rfl

theorem lookup_of_mem {t : RTree} {lo hi : Option (List ℤ)} (hb : t.isBounded lo hi = true)
    {k v : List ℤ} (hmem : (k, v) ∈ t.toList) : t.lookup k = some v := by
  induction t generalizing lo hi with
  | empty => simp [toList] at hmem
  | node k' v' l r ihl ihr =>
    simp only [isBounded, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨_, _⟩, hbl⟩, hbr⟩ := hb
    simp only [toList, List.mem_append, List.mem_cons] at hmem
    unfold lookup
    rcases hmem with hl | heq | hr
    · have hkmem : k ∈ l.toRoots := by rw [toRoots_eq_map_fst]; exact List.mem_map_of_mem hl
      have hlt := (mem_bounds hbl hkmem).2 k' rfl
      rw [ite_eq_left hlt]
      exact ihl hbl hl
    · injection heq with hk hv
      subst hk hv
      simp [listLt_irrefl]
    · have hkmem : k ∈ r.toRoots := by rw [toRoots_eq_map_fst]; exact List.mem_map_of_mem hr
      have hlt := (mem_bounds hbr hkmem).1 k' rfl
      have hnot : listLt k k' ≠ true := fun h => listLt_ne (listLt_trans h hlt) rfl
      rw [ite_eq_right hnot, ite_eq_left hlt]
      exact ihr hbr hr

/-- Build a balanced `RTree` from a sorted list of `(root, coroot)` pairs. -/
def ofSortedAux : ℕ → List (List ℤ × List ℤ) → RTree
  | 0, _ => empty
  | fuel + 1, xs =>
    if xs.isEmpty then empty
    else
      let mid := xs.length / 2
      match xs.drop mid with
      | [] => empty
      | (k, v) :: rs => node k v (ofSortedAux fuel (xs.take mid)) (ofSortedAux fuel rs)

def ofSorted (xs : List (List ℤ × List ℤ)) : RTree :=
  ofSortedAux (xs.length + 1) xs

end RTree

/-- Convert a `List ℤ` of length `n` to `Fin n → ℤ`. -/
def ofList (n : ℕ) (v : List ℤ) : Fin n → ℤ :=
  fun i => v.getD i.val 0

theorem ofList_inj {n : ℕ} {u v : List ℤ} (hu : u.length = n) (hv : v.length = n)
    (heq : ofList n u = ofList n v) : u = v := by
  apply List.ext_getElem (hu.trans hv.symm)
  intro i hi1 hi2
  have h := congrFun heq ⟨i, hu ▸ hi1⟩
  unfold ofList at h
  simpa [List.getD_eq_getElem?_getD, hi1, hi2] using h

/-- Pure list-based Cartan pairing, simple vector, simple reflections, and checks. -/
def dotL : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotL as bs

def pairL (C : List (List ℤ)) (x y : List ℤ) : ℤ :=
  dotL x (C.map (fun row => dotL row y))

def simpleVecL (n i : ℕ) : List ℤ :=
  (List.range n).map (fun j => if j == i then 1 else 0)

def subAtL (idx : ℕ) (val : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => match idx with
    | 0 => (a - val) :: as
    | k + 1 => a :: subAtL k val as

def simpleReflL (C : List (List ℤ)) (n i : ℕ) (x : List ℤ) : List ℤ :=
  subAtL i (pairL C x (simpleVecL n i)) x

def simpleCorootReflL (C : List (List ℤ)) (n i : ℕ) (y : List ℤ) : List ℤ :=
  subAtL i (pairL C (simpleVecL n i) y) y

def vecLeL : List ℤ → List ℤ → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && vecLeL as bs
  | _, _ => false

def vecNegL (x : List ℤ) : List ℤ := x.map (fun a => -a)

def vecAddL : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | a :: as, b :: bs => (a + b) :: vecAddL as bs

def vecSubL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | xs, [] => xs
  | a :: as, b :: bs => (a - b) :: vecSubL as bs

def vecScaleL (k : ℤ) (x : List ℤ) : List ℤ := x.map (fun a => k * a)

def zeroVecL (n : ℕ) : List ℤ := List.replicate n 0

def sumVecsL (n : ℕ) (xs : List (List ℤ)) : List ℤ :=
  xs.foldl vecAddL (zeroVecL n)

def reflectSumL (C : List (List ℤ)) (n : ℕ) (t : RTree) (casc : List (List ℤ))
    (x : List ℤ) : List ℤ :=
  vecSubL x (sumVecsL n (casc.map (fun b =>
    vecScaleL (pairL C x ((t.lookup b).getD [])) b)))

/-- Check all root-system axioms for an `RTree` in `O(n · N · log N)` kernel steps. -/
def checkRootsL (C : List (List ℤ)) (n : ℕ) (t : RTree) : Bool :=
  t.isBounded none none &&
  (C.length == n) &&
  (C.all (fun row => row.length == n)) &&
  (t.toList.all fun p =>
    (p.1.length == n) && (p.2.length == n) &&
    p.1.all (fun a => decide (0 ≤ a)) &&
    p.1.any (fun a => decide (a ≠ 0))) &&
  ((List.range n).all fun i =>
    t.lookup (simpleVecL n i) == some (simpleVecL n i)) &&
  ((List.range n).all fun i =>
    let si := simpleVecL n i
    t.toList.all fun p =>
      if p.1 == si then true
      else t.lookup (simpleReflL C n i p.1) == some (simpleCorootReflL C n i p.2))

/-- Check that `casc` is a valid recursive Kostant cascade for the root list `S`. -/
def checkCascadeL (C : List (List ℤ)) (t : RTree) : List (List ℤ) → List (List ℤ) → Bool
  | [], [] => true
  | S, a :: rest =>
    S.contains a &&
    (S.all fun b => !vecLeL a b || (b == a)) &&
    match t.lookup a with
    | none => false
    | some cr => checkCascadeL C t (S.filter fun b => pairL C b cr == 0) rest
  | _, _ => false

/-- Check `w₀(α_i) = -α_{opp i}` for all simple roots. -/
def checkW0L (C : List (List ℤ)) (n : ℕ) (t : RTree) (casc : List (List ℤ))
    (oppL : List ℕ) : Bool :=
  (oppL.length == n) &&
  ((List.range n).all fun i =>
    let j := oppL.getD i 0
    decide (j < n) && (oppL.getD j 0 == i) &&
    (reflectSumL C n t casc (simpleVecL n i) == vecNegL (simpleVecL n j)))

/-! ### Soundness lemmas connecting list operations to `Fin n → ℤ` -/

theorem dotL_eq_sum {n : ℕ} {x y : List ℤ} (hx : x.length = n) (hy : y.length = n) :
    dotL x y = ∑ i : Fin n, ofList n x i * ofList n y i := by
  induction n generalizing x y with
  | zero =>
    cases x <;> cases y <;> simp_all [dotL]
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases y with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        rw [dotL, ih hx hy, Fin.sum_univ_succ]
        congr 1

theorem pairL_eq_cartanPair {n : ℕ} {C : List (List ℤ)}
    (hC : C.length = n) (hrows : ∀ row ∈ C, row.length = n)
    {x y : List ℤ} (hx : x.length = n) (hy : y.length = n) :
    pairL C x y = cartanPair (fun i j => ofList n (C.getD i.val []) j) (ofList n x) (ofList n y) := by
  unfold pairL cartanPair
  have hmap_len : (C.map (fun row => dotL row y)).length = n := by simp [hC]
  rw [dotL_eq_sum hx hmap_len]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiC : i.val < C.length := hC.symm ▸ i.isLt
  have hrow_mem : C[i.val]'hiC ∈ C := List.getElem_mem hiC
  have hrow_len : (C[i.val]'hiC).length = n := hrows _ hrow_mem
  have hgetD : C.getD i.val [] = C[i.val]'hiC := by
    simp [List.getD_eq_getElem?_getD, hiC]
  have hmap_get : ofList n (C.map (fun row => dotL row y)) i = dotL (C[i.val]'hiC) y := by
    unfold ofList
    simp [List.getD_eq_getElem?_getD, hiC]
  rw [hmap_get, dotL_eq_sum hrow_len hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [hgetD]; ring

theorem simpleVecL_length (n i : ℕ) : (simpleVecL n i).length = n := by
  simp [simpleVecL]

theorem ofList_simpleVecL {n : ℕ} (i : Fin n) :
    ofList n (simpleVecL n i.val) = unitVec i := by
  funext j
  unfold ofList simpleVecL unitVec
  have hj := j.isLt
  simp [List.getD_eq_getElem?_getD, hj, Fin.ext_iff]

theorem subAtL_length (idx : ℕ) (val : ℤ) (x : List ℤ) :
    (subAtL idx val x).length = x.length := by
  induction x generalizing idx with
  | nil => cases idx <;> rfl
  | cons a as ih =>
    cases idx with
    | zero => rfl
    | succ k => simp [subAtL, ih]

theorem ofList_subAtL {n : ℕ} (i : Fin n) (val : ℤ) {x : List ℤ} (hx : x.length = n) :
    ofList n (subAtL i.val val x) = ofList n x - val • unitVec i := by
  funext j
  have hget : ∀ (m : ℕ) (idx : ℕ) (u : List ℤ) (k : ℕ), k < u.length →
      (subAtL idx val u).getD k 0 = u.getD k 0 - if k = idx then val else 0 := by
    intro m; clear m
    intro idx u
    induction u generalizing idx with
    | nil => intro k hk; simp at hk
    | cons a as ih =>
      intro k hk
      cases idx with
      | zero =>
        cases k with
        | zero => simp [subAtL]
        | succ k' => simp [subAtL]
      | succ idx' =>
        cases k with
        | zero => simp [subAtL]
        | succ k' =>
          simp only [subAtL, List.getD_cons_succ, Nat.succ.injEq]
          exact ih idx' k' (by simpa using hk)
  unfold ofList unitVec
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hget n i.val x j.val (hx ▸ j.isLt)]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [hji, hne]

theorem vecLeL_iff {n : ℕ} {x y : List ℤ} (hx : x.length = n) (hy : y.length = n) :
    vecLeL x y = true ↔ ∀ i : Fin n, ofList n x i ≤ ofList n y i := by
  induction n generalizing x y with
  | zero =>
    cases x <;> cases y <;> simp_all [vecLeL]
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases y with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        simp only [vecLeL, Bool.and_eq_true, decide_eq_true_eq, ih hx hy, Fin.forall_fin_succ]
        rfl

theorem ofList_vecNegL {n : ℕ} {x : List ℤ} (hx : x.length = n) :
    ofList n (vecNegL x) = -ofList n x := by
  funext i
  unfold ofList vecNegL
  have hi : i.val < x.length := hx.symm ▸ i.isLt
  simp [List.getD_eq_getElem?_getD, hi]

theorem vecAddL_length {n : ℕ} {x y : List ℤ} (hx : x.length = n) (hy : y.length = n) :
    (vecAddL x y).length = n := by
  induction n generalizing x y with
  | zero => cases x <;> cases y <;> simp_all [vecAddL]
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases y with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        simp [vecAddL, ih hx hy]

theorem ofList_vecAddL {n : ℕ} {x y : List ℤ} (hx : x.length = n) (hy : y.length = n) :
    ofList n (vecAddL x y) = ofList n x + ofList n y := by
  induction n generalizing x y with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases y with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; exact congrFun (ih hx hy) j

theorem vecSubL_length {n : ℕ} {x y : List ℤ} (hx : x.length = n) (hy : y.length = n) :
    (vecSubL x y).length = n := by
  induction n generalizing x y with
  | zero => cases x <;> cases y <;> simp_all [vecSubL]
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases y with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        simp [vecSubL, ih hx hy]

theorem ofList_vecSubL {n : ℕ} {x y : List ℤ} (hx : x.length = n) (hy : y.length = n) :
    ofList n (vecSubL x y) = ofList n x - ofList n y := by
  induction n generalizing x y with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases y with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; exact congrFun (ih hx hy) j

theorem ofList_vecScaleL {n : ℕ} (k : ℤ) {x : List ℤ} (hx : x.length = n) :
    ofList n (vecScaleL k x) = k • ofList n x := by
  funext i
  unfold ofList vecScaleL
  have hi : i.val < x.length := hx.symm ▸ i.isLt
  simp [List.getD_eq_getElem?_getD, hi]

theorem ofList_zeroVecL (n : ℕ) : ofList n (zeroVecL n) = 0 := by
  funext i; unfold ofList zeroVecL
  simp [List.getD_eq_getElem?_getD, i.isLt]

theorem foldl_vecAddL {n : ℕ} (acc : List ℤ) (hacc : acc.length = n)
    (xs : List (List ℤ)) (hxs : ∀ v ∈ xs, v.length = n) :
    (xs.foldl vecAddL acc).length = n ∧
    ofList n (xs.foldl vecAddL acc) = ofList n acc + (xs.map (ofList n)).sum := by
  induction xs generalizing acc with
  | nil => simp [hacc]
  | cons v vs ih =>
    have hv : v.length = n := hxs v (List.mem_cons_self ..)
    have hvs : ∀ u ∈ vs, u.length = n := fun u hu => hxs u (List.mem_cons_of_mem _ hu)
    obtain ⟨hl, he⟩ := ih (vecAddL acc v) (vecAddL_length hacc hv) hvs
    refine ⟨hl, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [he, ofList_vecAddL hacc hv, add_assoc]

theorem sumVecsL_eq {n : ℕ} (xs : List (List ℤ)) (hxs : ∀ v ∈ xs, v.length = n) :
    (sumVecsL n xs).length = n ∧ ofList n (sumVecsL n xs) = (xs.map (ofList n)).sum := by
  obtain ⟨hl, he⟩ := foldl_vecAddL (zeroVecL n) (List.length_replicate) xs hxs
  rw [ofList_zeroVecL, zero_add] at he
  exact ⟨hl, he⟩

/-- Convert a nodup list of length-`n` vectors to a `Finset (Fin n → ℤ)`. -/
def toFinsetOfList (n : ℕ) (xs : List (List ℤ)) : Finset (Fin n → ℤ) :=
  (xs.map (ofList n)).toFinset

theorem mem_toFinsetOfList {n : ℕ} {xs : List (List ℤ)} {y : Fin n → ℤ} :
    y ∈ toFinsetOfList n xs ↔ ∃ v ∈ xs, ofList n v = y := by
  simp [toFinsetOfList]

/-- Soundness of `checkCascadeL`: produces a genuine `Cascade` proof. -/
theorem checkCascadeL_sound {n : ℕ} {C : List (List ℤ)} {t : RTree}
    (hC : C.length = n) (hrows : ∀ row ∈ C, row.length = n)
    (ht_len : ∀ p ∈ t.toList, p.1.length = n ∧ p.2.length = n)
    (ht_nn : ∀ p ∈ t.toList, ∀ a ∈ p.1, 0 ≤ a)
    (corootFn : (Fin n → ℤ) → (Fin n → ℤ))
    (hcoroot : ∀ k v, t.lookup k = some v → corootFn (ofList n k) = ofList n v)
    (S K : List (List ℤ))
    (hSsub : ∀ x ∈ S, ∃ cr, (x, cr) ∈ t.toList)
    (hchk : checkCascadeL C t S K = true) :
    Cascade (fun i j => ofList n (C.getD i.val []) j) corootFn
      (toFinsetOfList n S) (toFinsetOfList n K) := by
  let Cfn : Fin n → Fin n → ℤ := fun i j => ofList n (C.getD i.val []) j
  induction K generalizing S with
  | nil =>
    cases S with
    | nil => simp [toFinsetOfList]; exact .empty
    | cons _ _ => simp [checkCascadeL] at hchk
  | cons a rest ih =>
    unfold checkCascadeL at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hmem_a, hmax_a⟩, hmatch⟩ := hchk
    cases hlook : t.lookup a with
    | none => rw [hlook] at hmatch; cases hmatch
    | some cr =>
      rw [hlook] at hmatch
      have haS : a ∈ S := List.contains_iff_mem.mp hmem_a
      have hpair_a : (a, cr) ∈ t.toList := RTree.lookup_mem hlook
      have ha_len : a.length = n := (ht_len _ hpair_a).1
      have hcr_len : cr.length = n := (ht_len _ hpair_a).2
      have hSlen : ∀ x ∈ S, x.length = n := fun x hx => by
        obtain ⟨cx, hcx⟩ := hSsub x hx; exact (ht_len _ hcx).1
      have hSnn : ∀ x ∈ toFinsetOfList n S, ∀ i : Fin n, 0 ≤ x i := by
        intro x hx i
        obtain ⟨v, hvS, rfl⟩ := mem_toFinsetOfList.mp hx
        obtain ⟨cv, hcv⟩ := hSsub v hvS
        have hv_len : v.length = n := (ht_len _ hcv).1
        unfold ofList
        have hi : i.val < v.length := hv_len.symm ▸ i.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact ht_nn _ hcv _ (List.getElem_mem hi)
      have hhigh : Highest (toFinsetOfList n S) (ofList n a) := by
        apply highest_of_coord_max hSnn (mem_toFinsetOfList.mpr ⟨a, haS, rfl⟩)
        intro y hy hle
        obtain ⟨b, hbS, rfl⟩ := mem_toFinsetOfList.mp hy
        have hb_len : b.length = n := hSlen b hbS
        have hball := List.all_eq_true.mp hmax_a b hbS
        have hle_bool : vecLeL a b = true := (vecLeL_iff ha_len hb_len).mpr hle
        simp only [hle_bool, Bool.not_true, Bool.false_or, beq_iff_eq] at hball
        rw [hball]
      have hfilt : (toFinsetOfList n S).filter (fun y => cartanPair Cfn y (corootFn (ofList n a)) = 0) =
          toFinsetOfList n (S.filter fun b => pairL C b cr == 0) := by
        ext y
        simp only [Finset.mem_filter, mem_toFinsetOfList, List.mem_filter, beq_iff_eq]
        constructor
        · rintro ⟨⟨b, hbS, rfl⟩, hp⟩
          refine ⟨b, ⟨hbS, ?_⟩, rfl⟩
          rw [hcoroot a cr hlook] at hp
          rwa [pairL_eq_cartanPair hC hrows (hSlen b hbS) hcr_len]
        · rintro ⟨b, ⟨hbS, hp⟩, rfl⟩
          refine ⟨⟨b, hbS, rfl⟩, ?_⟩
          rw [hcoroot a cr hlook]
          rwa [← pairL_eq_cartanPair hC hrows (hSlen b hbS) hcr_len]
      have hKins : toFinsetOfList n (a :: rest) = insert (ofList n a) (toFinsetOfList n rest) := by
        simp [toFinsetOfList]
      rw [hKins]
      refine Cascade.step hhigh ?_
      change Cascade Cfn corootFn
        ((toFinsetOfList n S).filter (fun y => cartanPair Cfn y (corootFn (ofList n a)) = 0))
        (toFinsetOfList n rest)
      rw [hfilt]
      exact ih (S.filter fun b => pairL C b cr == 0)
        (fun x hx => hSsub x (List.mem_of_mem_filter hx)) hmatch

/-- Master builder: construct a verified `CartanSystem n` from concrete list/tree data
checked by pure kernel reduction (`decide`). -/
def mkCartanSystem (n : ℕ) (C : List (List ℤ)) (sym : Fin n → ℤ)
    (hsym_pos : ∀ i, 0 < sym i)
    (hsym_eq : ∀ i j, ofList n (C.getD i.val []) j * sym j = ofList n (C.getD j.val []) i * sym i)
    (hdiag : ∀ i, ofList n (C.getD i.val []) i = 2)
    (hpos_def : ∀ x : Fin n → ℤ, x ≠ 0 →
      0 < gramForm (fun i j => ofList n (C.getD i.val []) j) sym x x)
    (t : RTree) (casc : List (List ℤ)) (oppL : List ℕ)
    (hroots : checkRootsL C n t = true)
    (hcasc : checkCascadeL C t t.toRoots casc = true)
    (hcasc_nd : casc.Nodup)
    (hw0 : checkW0L C n t casc oppL = true) : CartanSystem n := by
  let Cfn : Fin n → Fin n → ℤ := fun i j => ofList n (C.getD i.val []) j
  have h1 := hroots
  unfold checkRootsL at h1
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨ht_bnd, hClen⟩, hCrows⟩, ht_props⟩, hsimples⟩, hrefls⟩ := h1
  have hCrows' : ∀ row ∈ C, row.length = n := fun row hr => by
    simpa using hCrows row hr
  have ht_len : ∀ p ∈ t.toList, p.1.length = n ∧ p.2.length = n := fun p hp =>
    let h := ht_props p hp; ⟨h.1.1.1, h.1.1.2⟩
  have ht_nn : ∀ p ∈ t.toList, ∀ a ∈ p.1, 0 ≤ a := fun p hp a ha =>
    of_decide_eq_true ((ht_props p hp).1.2 a ha)
  have ht_nz : ∀ p ∈ t.toList, ∃ a ∈ p.1, a ≠ 0 := fun p hp => by
    have := (ht_props p hp).2
    simp only [List.any_eq_true, decide_eq_true_eq] at this
    exact this
  -- Extract coroot function on `Fin n → ℤ`
  let corootFn : (Fin n → ℤ) → (Fin n → ℤ) :=
    fun x => ofList n ((t.lookup ((List.finRange n).map x)).getD [])
  have hlist_ofList : ∀ {v : List ℤ}, v.length = n → (List.finRange n).map (ofList n v) = v := by
    intro v hv
    apply List.ext_getElem (by simp [hv])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange]
    unfold ofList
    simp [List.getD_eq_getElem?_getD, hi2]
  have hcoroot : ∀ k v, t.lookup k = some v → corootFn (ofList n k) = ofList n v := by
    intro k v hkv
    have hkl : k.length = n := (ht_len _ (RTree.lookup_mem hkv)).1
    unfold corootFn
    rw [hlist_ofList hkl, hkv]
    rfl
  have hmem_roots : ∀ x ∈ t.toRoots, ∃ cr, (x, cr) ∈ t.toList := fun x hx => by
    rw [RTree.toRoots_eq_map_fst] at hx
    obtain ⟨⟨k, v⟩, hkv, rfl⟩ := List.mem_map.mp hx
    exact ⟨v, hkv⟩
  have hw0' := hw0
  unfold checkW0L at hw0'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hw0'
  obtain ⟨hopp_len, hw0_all⟩ := hw0'
  let oppPerm : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨oppL.getD i.val 0, of_decide_eq_true (hw0_all i.val i.isLt).1.1⟩
      invFun := fun i => ⟨oppL.getD i.val 0, of_decide_eq_true (hw0_all i.val i.isLt).1.1⟩
      left_inv := fun i => Fin.ext (hw0_all i.val i.isLt).1.2
      right_inv := fun i => Fin.ext (hw0_all i.val i.isLt).1.2 }
  exact
    { C := Cfn
      diag := hdiag
      sym := sym
      sym_pos := hsym_pos
      sym_eq := hsym_eq
      pos_def := hpos_def
      posRoots := toFinsetOfList n t.toRoots
      coroot := corootFn
      simple_mem := fun i => by
        rw [mem_toFinsetOfList]
        have hs := hsimples i.val (List.mem_range.mpr i.isLt)
        have hmem := RTree.lookup_mem hs
        refine ⟨simpleVecL n i.val, ?_, ofList_simpleVecL i⟩
        rw [RTree.toRoots_eq_map_fst]
        exact List.mem_map_of_mem hmem
      simple_coroot := fun i => by
        rw [← ofList_simpleVecL i]
        exact hcoroot _ _ (hsimples i.val (List.mem_range.mpr i.isLt))
      pos_nonneg := fun x hx i => by
        obtain ⟨v, hv, rfl⟩ := mem_toFinsetOfList.mp hx
        obtain ⟨cv, hcv⟩ := hmem_roots v hv
        have hvl := (ht_len _ hcv).1
        unfold ofList
        have hi : i.val < v.length := hvl.symm ▸ i.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact ht_nn _ hcv _ (List.getElem_mem hi)
      pos_nonzero := fun x hx => by
        obtain ⟨v, hv, rfl⟩ := mem_toFinsetOfList.mp hx
        obtain ⟨cv, hcv⟩ := hmem_roots v hv
        have hvl := (ht_len _ hcv).1
        obtain ⟨a, ha, hne⟩ := ht_nz _ hcv
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
        intro hz
        have h0 := congrFun hz ⟨idx, hvl ▸ hidx⟩
        unfold ofList at h0
        simp [List.getD_eq_getElem?_getD, hidx] at h0
        exact hne h0
      simple_refl_closed := fun i x hx hne => by
        obtain ⟨v, hv, rfl⟩ := mem_toFinsetOfList.mp hx
        obtain ⟨cv, hcv⟩ := hmem_roots v hv
        have hvl := (ht_len _ hcv).1
        have hneL : v ≠ simpleVecL n i.val := fun heq => hne (by rw [heq, ofList_simpleVecL])
        have hstep := hrefls i.val (List.mem_range.mpr i.isLt) (v, cv) hcv
        dsimp only at hstep
        rw [ite_eq_right hneL, beq_iff_eq] at hstep
        have hmem' := RTree.lookup_mem hstep
        rw [mem_toFinsetOfList]
        refine ⟨simpleReflL C n i.val v, ?_, ?_⟩
        · rw [RTree.toRoots_eq_map_fst]; exact List.mem_map_of_mem hmem'
        · unfold simpleReflL simpleRefl
          rw [ofList_subAtL i _ hvl, pairL_eq_cartanPair hClen hCrows' hvl (simpleVecL_length n i.val),
            ofList_simpleVecL i]
      coroot_simple_refl := fun i x hx hne => by
        obtain ⟨v, hv, rfl⟩ := mem_toFinsetOfList.mp hx
        obtain ⟨cv, hcv⟩ := hmem_roots v hv
        have hvl := (ht_len _ hcv).1
        have hcvl := (ht_len _ hcv).2
        have hneL : v ≠ simpleVecL n i.val := fun heq => hne (by rw [heq, ofList_simpleVecL])
        have hstep := hrefls i.val (List.mem_range.mpr i.isLt) (v, cv) hcv
        dsimp only at hstep
        rw [ite_eq_right hneL, beq_iff_eq] at hstep
        have hsr : ofList n (simpleReflL C n i.val v) = simpleRefl Cfn i (ofList n v) := by
          unfold simpleReflL simpleRefl
          rw [ofList_subAtL i _ hvl, pairL_eq_cartanPair hClen hCrows' hvl (simpleVecL_length n i.val),
            ofList_simpleVecL i]
        rw [← hsr, hcoroot _ _ hstep, hcoroot _ _ (RTree.lookup_of_mem ht_bnd hcv)]
        unfold simpleCorootReflL simpleCorootRefl
        rw [ofList_subAtL i _ hcvl,
          pairL_eq_cartanPair hClen hCrows' (simpleVecL_length n i.val) hcvl,
          ofList_simpleVecL i]
      cascade := toFinsetOfList n casc
      cascade_valid := checkCascadeL_sound hClen hCrows' ht_len ht_nn corootFn hcoroot
        t.toRoots casc hmem_roots hcasc
      opp := oppPerm
      opp_involutive := fun i => oppPerm.left_inv i
      w₀_simple := fun i => by
        have heqL := (hw0_all i.val i.isLt).2
        have hcasc_sub : ∀ b ∈ casc, b ∈ t.toRoots := by
          have hc := checkCascadeL_sound hClen hCrows' ht_len ht_nn corootFn hcoroot
            t.toRoots casc hmem_roots hcasc
          intro b hb
          have hmem_f := hc.subset (mem_toFinsetOfList.mpr ⟨b, hb, rfl⟩)
          obtain ⟨v, hv, hveq⟩ := mem_toFinsetOfList.mp hmem_f
          -- need `b.length = n`: extract from `checkCascadeL` directly
          have hsub_aux : ∀ (S K : List (List ℤ)), checkCascadeL C t S K = true → ∀ u ∈ K, u ∈ S := by
            intro S K
            induction K generalizing S with
            | nil => intro _ u hu; cases hu
            | cons a rest ih =>
              intro h u hu
              unfold checkCascadeL at h
              simp only [Bool.and_eq_true] at h
              cases hlk : t.lookup a with
              | none => rw [hlk] at h; cases h.2
              | some cr =>
                rw [hlk] at h
                rcases List.mem_cons.mp hu with rfl | hrest
                · exact List.contains_iff_mem.mp h.1.1
                · exact List.mem_of_mem_filter (ih _ h.2 u hrest)
          exact hsub_aux t.toRoots casc hcasc b hb
        have hterms_len : ∀ v ∈ casc.map (fun b =>
            vecScaleL (pairL C (simpleVecL n i.val) ((t.lookup b).getD [])) b), v.length = n := by
          intro v hv
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
          obtain ⟨cb, hcb⟩ := hmem_roots b (hcasc_sub b hb)
          simp [vecScaleL, (ht_len _ hcb).1]
        have hnd_map : (casc.map (ofList n)).Nodup := by
          refine List.Nodup.map_on ?_ hcasc_nd
          intro b₁ hb₁ b₂ hb₂ heq
          obtain ⟨c₁, hc₁⟩ := hmem_roots b₁ (hcasc_sub b₁ hb₁)
          obtain ⟨c₂, hc₂⟩ := hmem_roots b₂ (hcasc_sub b₂ hb₂)
          exact ofList_inj (ht_len _ hc₁).1 (ht_len _ hc₂).1 heq
        have hrefl_eq : ofList n (reflectSumL C n t casc (simpleVecL n i.val)) =
            reflectSum Cfn corootFn (toFinsetOfList n casc) (unitVec i) := by
          unfold reflectSumL reflectSum
          obtain ⟨hslen, hssum⟩ := sumVecsL_eq _ hterms_len
          rw [ofList_vecSubL (simpleVecL_length n i.val) hslen, ofList_simpleVecL i, hssum]
          congr 1
          rw [toFinsetOfList, List.sum_toFinset _ hnd_map, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun b hb => ?_
          obtain ⟨cb, hcb⟩ := hmem_roots b (hcasc_sub b hb)
          have hlk := RTree.lookup_of_mem ht_bnd hcb
          have hbl := (ht_len _ hcb).1
          have hcbl := (ht_len _ hcb).2
          dsimp only [Function.comp_apply]
          rw [hlk, Option.getD_some, ofList_vecScaleL _ hbl,
            pairL_eq_cartanPair hClen hCrows' (simpleVecL_length n i.val) hcbl,
            ofList_simpleVecL i, hcoroot b cb hlk]
        rw [← hrefl_eq, heqL, ofList_vecNegL (simpleVecL_length n _)]
        exact congrArg Neg.neg (ofList_simpleVecL (oppPerm i)) }

/-- Helper to evaluate `R.η` directly as `ofList n (sumVecsL n (casc.map ...))`. -/
theorem mkCartanSystem_η {n : ℕ} {C : List (List ℤ)} {sym : Fin n → ℤ}
    {hsym_pos hsym_eq hdiag hpos_def} {t : RTree} {casc : List (List ℤ)} {oppL : List ℕ}
    {hroots hcasc hcasc_nd hw0} :
    (mkCartanSystem n C sym hsym_pos hsym_eq hdiag hpos_def t casc oppL hroots hcasc hcasc_nd hw0).η =
      ofList n (sumVecsL n (casc.map fun b => (t.lookup b).getD [])) := by
  have h1 := hroots
  unfold checkRootsL at h1
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨ht_bnd, _⟩, _⟩, ht_props⟩, _⟩, _⟩ := h1
  have ht_len : ∀ p ∈ t.toList, p.1.length = n ∧ p.2.length = n := fun p hp =>
    let h := ht_props p hp; ⟨h.1.1.1, h.1.1.2⟩
  have hmem_roots : ∀ x ∈ t.toRoots, ∃ cr, (x, cr) ∈ t.toList := fun x hx => by
    rw [RTree.toRoots_eq_map_fst] at hx
    obtain ⟨⟨k, v⟩, hkv, rfl⟩ := List.mem_map.mp hx
    exact ⟨v, hkv⟩
  have hcasc_sub : ∀ b ∈ casc, b ∈ t.toRoots := by
    have hsub_aux : ∀ (S K : List (List ℤ)), checkCascadeL C t S K = true → ∀ u ∈ K, u ∈ S := by
      intro S K
      induction K generalizing S with
      | nil => intro _ u hu; cases hu
      | cons a rest ih =>
        intro h u hu
        unfold checkCascadeL at h
        simp only [Bool.and_eq_true] at h
        cases hlk : t.lookup a with
        | none => rw [hlk] at h; cases h.2
        | some cr =>
          rw [hlk] at h
          rcases List.mem_cons.mp hu with rfl | hrest
          · exact List.contains_iff_mem.mp h.1.1
          · exact List.mem_of_mem_filter (ih _ h.2 u hrest)
    exact hsub_aux t.toRoots casc hcasc
  have hnd_map : (casc.map (ofList n)).Nodup := by
    refine List.Nodup.map_on ?_ hcasc_nd
    intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨c₁, hc₁⟩ := hmem_roots b₁ (hcasc_sub b₁ hb₁)
    obtain ⟨c₂, hc₂⟩ := hmem_roots b₂ (hcasc_sub b₂ hb₂)
    exact ofList_inj (ht_len _ hc₁).1 (ht_len _ hc₂).1 heq
  have hcr_len : ∀ v ∈ casc.map (fun b => (t.lookup b).getD []), v.length = n := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    obtain ⟨cb, hcb⟩ := hmem_roots b (hcasc_sub b hb)
    rw [RTree.lookup_of_mem ht_bnd hcb, Option.getD_some]
    exact (ht_len _ hcb).2
  have hlist_ofList : ∀ {v : List ℤ}, v.length = n → (List.finRange n).map (ofList n v) = v := by
    intro v hv
    apply List.ext_getElem (by simp [hv])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange]
    unfold ofList
    simp [List.getD_eq_getElem?_getD, hi2]
  unfold CartanSystem.η mkCartanSystem
  dsimp only
  rw [toFinsetOfList, List.sum_toFinset _ hnd_map, (sumVecsL_eq _ hcr_len).2, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  obtain ⟨cb, hcb⟩ := hmem_roots b (hcasc_sub b hb)
  dsimp only [Function.comp_apply]
  rw [hlist_ofList (ht_len _ hcb).1]

/-- Helper to evaluate `R.twiceRho` directly as `ofList n (sumVecsL n (t.toList.map Prod.snd))`. -/
theorem mkCartanSystem_twiceRho {n : ℕ} {C : List (List ℤ)} {sym : Fin n → ℤ}
    {hsym_pos hsym_eq hdiag hpos_def} {t : RTree} {casc : List (List ℤ)} {oppL : List ℕ}
    {hroots hcasc hcasc_nd hw0} :
    (mkCartanSystem n C sym hsym_pos hsym_eq hdiag hpos_def t casc oppL hroots hcasc hcasc_nd hw0).twiceRho =
      ofList n (sumVecsL n (t.toList.map Prod.snd)) := by
  have h1 := hroots
  unfold checkRootsL at h1
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨ht_bnd, _⟩, _⟩, ht_props⟩, _⟩, _⟩ := h1
  have ht_len : ∀ p ∈ t.toList, p.1.length = n ∧ p.2.length = n := fun p hp =>
    let h := ht_props p hp; ⟨h.1.1.1, h.1.1.2⟩
  have hnd_roots : (t.toRoots.map (ofList n)).Nodup := by
    refine List.Nodup.map_on ?_ (RTree.toRoots_nodup ht_bnd)
    intro b₁ hb₁ b₂ hb₂ heq
    rw [RTree.toRoots_eq_map_fst] at hb₁ hb₂
    obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hb₁
    obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hb₂
    exact ofList_inj (ht_len _ hp₁).1 (ht_len _ hp₂).1 heq
  have hcr_len : ∀ v ∈ t.toList.map Prod.snd, v.length = n := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact (ht_len _ hp).2
  have hlist_ofList : ∀ {v : List ℤ}, v.length = n → (List.finRange n).map (ofList n v) = v := by
    intro v hv
    apply List.ext_getElem (by simp [hv])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange]
    unfold ofList
    simp [List.getD_eq_getElem?_getD, hi2]
  unfold CartanSystem.twiceRho mkCartanSystem
  dsimp only
  rw [toFinsetOfList, List.sum_toFinset _ hnd_roots, (sumVecsL_eq _ hcr_len).2,
    RTree.toRoots_eq_map_fst, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  dsimp only [Function.comp_apply]
  rw [hlist_ofList (ht_len _ hp).1, RTree.lookup_of_mem ht_bnd hp, Option.getD_some]

/-- Helper to evaluate `R.N = t.toRoots.length`. -/
theorem mkCartanSystem_N {n : ℕ} {C : List (List ℤ)} {sym : Fin n → ℤ}
    {hsym_pos hsym_eq hdiag hpos_def} {t : RTree} {casc : List (List ℤ)} {oppL : List ℕ}
    {hroots hcasc hcasc_nd hw0} :
    (mkCartanSystem n C sym hsym_pos hsym_eq hdiag hpos_def t casc oppL hroots hcasc hcasc_nd hw0).N =
      t.toList.length := by
  have h1 := hroots
  unfold checkRootsL at h1
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨ht_bnd, _⟩, _⟩, ht_props⟩, _⟩, _⟩ := h1
  have ht_len : ∀ p ∈ t.toList, p.1.length = n ∧ p.2.length = n := fun p hp =>
    let h := ht_props p hp; ⟨h.1.1.1, h.1.1.2⟩
  have hnd_roots : (t.toRoots.map (ofList n)).Nodup := by
    refine List.Nodup.map_on ?_ (RTree.toRoots_nodup ht_bnd)
    intro b₁ hb₁ b₂ hb₂ heq
    rw [RTree.toRoots_eq_map_fst] at hb₁ hb₂
    obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hb₁
    obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hb₂
    exact ofList_inj (ht_len _ hp₁).1 (ht_len _ hp₂).1 heq
  unfold CartanSystem.N mkCartanSystem toFinsetOfList
  dsimp only
  rw [List.toFinset_card_of_nodup hnd_roots, List.length_map, RTree.toRoots_eq_map_fst, List.length_map]

end CharTwo.DegreeTable
