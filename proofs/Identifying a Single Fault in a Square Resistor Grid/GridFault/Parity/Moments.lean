import Lean.Elab.Command
import GridFault.Parity.Expansion

/-!
# Reduction to transverse moments
-/

noncomputable section

/- Small coefficient arithmetic, checked modulo 64. Length is an explicit
   argument, so a coefficient vector may be zero-padded implicitly. -/
namespace Fault.Arithmetic.Q2

abbrev Co := List ℤ

def plus : ℕ → Co → Co → Co
| 0, _, _ => []
| n + 1, a, b => (a.headD 0 + b.headD 0) % 64 :: plus n a.tail b.tail

def scale : ℕ → ℤ → Co → Co
| 0, _, _ => []
| n + 1, i, a => (i * a.headD 0) % 64 :: scale n i a.tail

def times : ℕ → Co → Co → Co
| 0, _, _ => []
| n + 1, a, b => plus (n + 1) (scale (n + 1) (a.headD 0) b) (0::times n a.tail b)

noncomputable section
variable {m n : ℕ} {f : Frame m} {x y : M m} {l k : Co}

theorem peval_head (t : M m) (a : Co) :
    peval t a = (a.headD 0 : M m) + t * peval t a.tail := by
  cases a <;> simp [peval]

namespace Ap

theorem padd (f : Frame m) (n : ℕ) (a b : Co) :
    Ap f n (peval f.t a + peval f.t b) (plus n a b) := by
  induction n generalizing a b with
  | zero => exact empty ((peval_series _ _).add (peval_series _ _))
  | succ n ih =>
    rw [plus, peval_head _ a, peval_head _ b,
      show (a.headD 0 : M m) + f.t * peval f.t a.tail + ((b.headD 0 : M m) + f.t * peval f.t b.tail)
        = ((a.headD 0 + b.headD 0 : ℤ) : M m) + f.t * (peval f.t a.tail + peval f.t b.tail)
        by rw [Int.cast_add]; ring]
    exact cons _ (ih _ _)

theorem pscale (f : Frame m) (n : ℕ) (i : ℤ) (a : Co) :
    Ap f n ((i : M m) * peval f.t a) (scale n i a) := by
  induction n generalizing a with
  | zero => exact empty ((Series.int _ _).mul (peval_series _ _))
  | succ n ih =>
    rw [scale, peval_head _ a, show (i : M m) * ((a.headD 0 : M m) + f.t * peval f.t a.tail)
        = ((i * a.headD 0 : ℤ) : M m) + f.t * ((i : M m) * peval f.t a.tail)
        by rw [Int.cast_mul]; ring]
    exact cons _ (ih _)

theorem add (a : Ap f n x l) (b : Ap f n y k) :
    Ap f n (x + y) (plus n l k) := by
  apply (padd f n l k).adjust
  rw [show x + y - (peval f.t l + peval f.t k) = x - peval f.t l + (y - peval f.t k) by ring]
  exact Err.add a b

theorem smul (a : Ap f n x l) (i : ℤ) :
    Ap f n ((i : M m) * x) (scale n i l) := by
  apply (pscale f n i l).adjust
  rw [← mul_sub, mul_comm]
  exact Err.mul a (.int _ _)

theorem neg (a : Ap f n x l) : Ap f n (-x) (scale n (-1) l) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using a.smul (-1)

theorem sub (a : Ap f n x l) (b : Ap f n y k) :
    Ap f n (x - y) (plus n l (scale n (-1) k)) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem ptimes (f : Frame m) (n : ℕ) (a b : Co) :
    Ap f n (peval f.t a * peval f.t b) (times n a b) := by
  induction n generalizing a with
  | zero => exact empty ((peval_series _ _).mul (peval_series _ _))
  | succ n ih =>
    rw [times, peval_head _ a, show ((a.headD 0 : M m) + f.t * peval f.t a.tail) * peval f.t b
        = (a.headD 0 : M m) * peval f.t b + ((0 : ℤ) : M m) + f.t * (peval f.t a.tail * peval f.t b)
        by rw [Int.cast_zero]; ring, add_assoc]
    exact (pscale _ _ _ _).add (cons_raw (ih _))

theorem mul (a : Ap f n x l) (b : Ap f n y k) :
    Ap f n (x * y) (times n l k) := by
  apply (ptimes f n l k).adjust
  rw [show x * y - peval f.t l * peval f.t k =
    (x - peval f.t l) * y + (y - peval f.t k) * peval f.t l by ring]
  exact (Err.mul a b.reg).add (Err.mul b (peval_series _ _))

theorem inverse (a : Ap f n x l) (h : Series f y) (e : x * y = 1)
    (k : Co) (q : times n l k = 1::List.replicate (n - 1) 0) : Ap f n y k := by
  have c := (a.mul (id f n k)).cong q
  have s : ∀ r : ℕ, peval f.t (List.replicate r 0) = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [List.replicate_succ, peval, ih]; simp
  unfold Ap at c ⊢
  rw [peval, s] at c
  simp only [mul_zero, add_zero, Int.cast_one] at c
  rw [show y - peval f.t k = -((x * peval f.t k - 1) * y) by
    calc
      _ = y - peval f.t k * (x * y) := by rw [e, mul_one]
      _ = _ := by ring]
  exact (c.mul h).neg

end Ap
end
end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

def wCo : Co := [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

def jetCo : ℕ → Co
| 0 => [1]
| 1 => times 13 [0, 1] wCo
| r + 2 => times 13 (times 13 [0, 1] wCo)
    (plus 13 (scale 13 (2 * (r : ℤ) + 3) (jetCo (r + 1)))
      (times 13 [0, 1] (scale 13 (-((r : ℤ) + 1)^2) (jetCo r))))

def sumCo (g : ℕ → ℤ) : ℕ → Co
| 0 => []
| r + 1 => plus 13 (sumCo g r) (times 13 [g r] (jetCo r))

noncomputable section
variable {m : ℕ} (f : Frame m)

theorem apW : Ap f 13 f.w wCo := by
  have x := Ap.var f 13
  have a := (Ap.one f 13).sub (x.mul x)
  apply a.inverse (Series.sw f) _ wCo
  · decide +kernel
  · rw [← pow_two]; exact f.ww

theorem err_square (h : 8 ∣ m) : Err f 13 ((m : M m)^2) := by
  obtain ⟨n, h⟩ := h
  have u : (m : M m) = 8 * (n : M m) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : M m)) h
  rw [u, show (8 * (n : M m))^2 = 64 * (n : M m)^2 by ring]
  exact Err.of_mod ((Series.nat _ _).pow _)

theorem apJet (h : 8 ∣ m) (r : ℕ) :
    Ap f 13 (jet f.t f.w m r) (jetCo r) := by
  have t := Ap.var f 13
  induction r using twoStep with
  | z => exact Ap.one _ _
  | s => exact t.mul (apW f)
  | h r a b =>
    rw [jet_step, jetCo]
    have x := b.smul (2 * (r : ℤ) + 3)
    have y := a.smul (-((r : ℤ) + 1)^2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
      Int.cast_pow, Int.cast_one, Int.cast_ofNat] at x y
    apply (t.mul (apW f)).mul
    rw [mul_assoc f.t (_ - _) _]
    apply x.add
    apply t.mul
    apply y.adjust
    rw [sub_mul, show (m : M m)^2 * jet f.t f.w m r-
      ((r : M m) + 1)^2 * jet f.t f.w m r - (-((r : M m) + 1)^2 * jet f.t f.w m r) =
      (m : M m)^2 * jet f.t f.w m r by ring]
    exact (err_square f h).mul a.reg

theorem apSum (h : 8 ∣ m) (b : 13 ≤ m) {g : ℕ → ℝ} {l : ℕ → ℤ}
    (a : ∀ r, Regular 2 (g r)) (c : ∀ r < 13, Modulo 2 6 (g r) (l r)) :
    Ap f 13 (jetSum f.t f.w m g) (sumCo l 13) := by
  have aux : ∀ r ≤ 13, Ap f 13
      (∑ i ∈ Finset.range r, sc (g i) * jet f.t f.w m i) (sumCo l r) := by
    intro r hr
    induction r with
    | zero => rw [Finset.sum_range_zero]; exact Ap.zero _ _
    | succ r ih =>
      rw [Finset.sum_range_succ, sumCo]
      exact (ih (by omega)).add ((Ap.real (c r hr)).mul (apJet f h r))
  obtain ⟨u, s, e⟩ := f.tail g a 13 b
  apply (aux 13 le_rfl).adjust
  rw [e, add_sub_cancel_left]
  exact Err.of_var s

end
end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

def gammaCo : ℕ → ℤ
| 0 => 1
| 1 => 1
| 2 => 22
| 3 => 43
| 4 => 30
| 5 => 10
| 6 => 12
| 7 => 51
| 8 => 54
| 9 => 62
| 10 => 52
| 11 => 62
| 12 => 44
| _ => 0

def betaCo (r : ℕ) : ℤ := ((r : ℤ) + 1) * gammaCo r

theorem gammaMod (r : ℕ) (h : r < 13) : Modulo 2 6 (γ r) (gammaCo r) := by
  by_cases e : r = 0
  · subst r
    refine ⟨_, (Regular.int 2 (0)).div_odd (r := 1) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 1
  · subst r
    refine ⟨_, (Regular.int 2 (0)).div_odd (r := 1) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 2
  · subst r
    refine ⟨_, (Regular.int 2 (-1)).div_odd (r := 3) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 3
  · subst r
    refine ⟨_, (Regular.int 2 (-2)).div_odd (r := 3) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 4
  · subst r
    refine ⟨_, (Regular.int 2 (-7)).div_odd (r := 15) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 5
  · subst r
    refine ⟨_, (Regular.int 2 (-7)).div_odd (r := 45) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 6
  · subst r
    refine ⟨_, (Regular.int 2 (-59)).div_odd (r := 315) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 7
  · subst r
    refine ⟨_, (Regular.int 2 (-251)).div_odd (r := 315) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 8
  · subst r
    refine ⟨_, (Regular.int 2 (-2392)).div_odd (r := 2835) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 9
  · subst r
    refine ⟨_, (Regular.int 2 (-13732)).div_odd (r := 14175) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 10
  · subst r
    refine ⟨_, (Regular.int 2 (-126689)).div_odd (r := 155925) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 11
  · subst r
    refine ⟨_, (Regular.int 2 (-453157)).div_odd (r := 467775) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  by_cases e : r = 12
  · subst r
    refine ⟨_, (Regular.int 2 (-4180739)).div_odd (r := 6081075) (by decide), ?_⟩
    norm_num [γ, gammaCo, Nat.factorial]
  omega

theorem betaMod (r : ℕ) (h : r < 13) : Modulo 2 6 (β r) (betaCo r) := by
  have a := (Modulo.int 2 6 ((r : ℤ) + 1)).mul (gammaMod r h)
  rw [γ, Nat.factorial_succ, Nat.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
    ← Nat.cast_succ, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)] at a
  exact a

def DCo : Co := [1, 2, 4, 10, 26, 6, 0, 22, 28, 22, 60, 46, 50]
def ECo : Co := [1, 1, 44, 3, 62, 58, 32, 6, 0, 9, 36, 57, 46]
def DiCo : Co := [1, 62, 0, 62, 62, 58, 52, 34, 56, 10, 48, 10, 30]
def EiCo : Co := [1, 63, 21, 20, 21, 0, 44, 21, 35, 52, 46, 27, 8]
def CiCo : Co := [1, 4, 13, 40, 57, 44, 5, 16, 49, 20, 61, 56, 41]
def LCo : Co := [63, 3, 42, 21, 42, 0, 25, 13, 35, 23, 3, 39, 52]
def VCo : Co := [1, 63, 42, 41, 52, 30, 60, 18, 60, 23, 2, 3, 16]
def HCo : Co := [1, 2, 5, 12, 31, 18, 31, 40, 59, 62, 55, 44, 41]

theorem d_check : sumCo betaCo 13 = DCo := by decide +kernel

theorem e_check : sumCo gammaCo 13 = ECo := by decide +kernel

variable {m : ℕ} {f : Frame m}

theorem apD (f : Frame m) (h : 8 ∣ m) (b : 13 ≤ m) : Ap f 13 f.d DCo :=
  (apSum f h b β_reg betaMod).cong d_check

theorem apE (f : Frame m) (h : 8 ∣ m) (b : 13 ≤ m) : Ap f 13 f.e ECo :=
  (apSum f h b γ_reg gammaMod).cong e_check

theorem apB (f : Frame m) : Ap f 13 (B f.t) [1, -2] := by
  have a := Ap.id f 13 [1, -2]
  rw [show peval f.t [1, -2] = B f.t by simp [peval, B]; ring] at a
  exact a

theorem apC (f : Frame m) : Ap f 13 (C f.t) [1, -4, 3] := by
  have a := Ap.id f 13 [1, -4, 3]
  rw [show peval f.t [1, -4, 3] = C f.t by simp [peval, C, B]; ring] at a
  exact a

theorem apWt (f : Frame m) : Ap f 13 (W f.t) [1, 0, -1] := by
  have a := Ap.id f 13 [1, 0, -1]
  rw [show peval f.t [1, 0, -1] = W f.t by simp [peval, W]; ring] at a
  exact a

namespace Tr
variable (q : Tr f)

theorem apDi (h : 8 ∣ m) (b : 13 ≤ m) : Ap f 13 q.di DiCo :=
  (apD f h b).inverse q.sd q.dd DiCo (by decide +kernel)

theorem apEi (h : 8 ∣ m) (b : 13 ≤ m) : Ap f 13 q.ei EiCo :=
  (apE f h b).inverse q.se q.ee EiCo (by decide +kernel)

theorem apCi : Ap f 13 q.ci CiCo :=
  (apC f).inverse q.sC q.cc CiCo (by decide +kernel)

theorem apL (h : 8 ∣ m) (b : 13 ≤ m) : Ap f 13 q.L LCo :=
  (((apC f).neg.mul (apD f h b)).mul (q.apEi h b)).cong (by decide +kernel)

theorem apV (h : 8 ∣ m) (b : 13 ≤ m) : Ap f 13 q.V VCo :=
  ((apE f h b).mul (q.apDi h b)).cong (by decide +kernel)

theorem apH (h : 8 ∣ m) (b : 13 ≤ m) : Ap f 13 q.H HCo :=
  (q.apCi.mul (q.apDi h b)).cong (by decide +kernel)

end Tr
end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

/-- Generate the candidate rows from the two initial entries and the recurrence.
Each natural number stores 256 consecutive values as base-256 digits.
The independent checks below include the wraparound and the two boundaries. -/
elab "inverse_moments%" : term => do
  let mut prev := Array.replicate 256 0
  let mut rows : List Nat := []
  for a in [:8] do
    let mut row := if a == 0 then #[1, 255] else #[0, 0]
    for j in [1:255] do
      row := row.push ((2 * prev[j]! + 256 - row[j-1]!) % 256)
    rows := row.foldr (fun u v => u + 256 * v) 0 :: rows
    prev := row
  return Lean.toExpr rows.reverse

def momentRow (a : ℕ) := (inverse_moments% : List ℕ)[a]?.getD 0

def U (a l : ℕ) : ℤ := (momentRow a / 256^(l % 256) % 256 : ℕ)
def rhsU (a l : ℕ) : ℤ := if a = 0 then 0 else 2 * U (a - 1) l

def checkU (a l : ℕ) :=
  ((U a (l + 2) + U a l - rhsU a (l + 1)) % 256 == 0) &&
  (if (l + 1) % 16 = 0 then
    ((U a (l + 1) + U a l - (if a = 0 then 2 else rhsU a (l + 1))) % 256 == 0)
   else true) &&
  ((U a l - U a (l % 32)) % 32 == 0)

set_option maxHeartbeats 12000000 in
theorem checkU_all : ((List.range 8).all fun a =>
    (List.range 256).all fun l => checkU a l) = true := by decide +kernel

theorem U_first : ((List.range 8).all fun a =>
    ((U a 2 - U a 1 - rhsU a 1) % 256 == 0) &&
    ((U a 1 + U a 2 - (if a < 2 then -2 else 0)) % 128 == 0)) = true := by decide +kernel

theorem U_shift (a l k : ℕ) : U a (l % 256 + k) = U a (l + k) := by
  unfold U
  rw [Nat.mod_add_mod]

theorem U_data {a : ℕ} (ha : a < 8) (l : ℕ) :
    (U a (l + 2) + U a l - rhsU a (l + 1)) % 256 = 0 ∧
    ((l + 1) % 16 = 0 → (U a (l + 1) + U a l - (if a = 0 then 2 else rhsU a (l + 1))) % 256 = 0) ∧
    (U a l - U a (l % 32)) % 32 = 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkU_all a (List.mem_range.mpr ha))
    (l % 256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have e : (l % 256 + 1) % 16 = (l + 1) % 16 := by omega
  have b : l % 256 % 32 = l % 32 := by omega
  simp only [checkU, Bool.and_eq_true, beq_iff_eq, e, b, rhsU, U_shift] at h
  have u := U_shift a l 0
  simp only [Nat.add_zero] at u
  rw [u] at h
  exact ⟨h.1.1, fun x => by simpa [x, rhsU] using h.1.2, h.2⟩

theorem U_end {a : ℕ} (ha : a < 8) :
    (U a 2 - U a 1 - rhsU a 1) % 256 = 0 ∧
    (U a 1 + U a 2 - (if a < 2 then -2 else 0)) % 128 = 0 := by
  have h := List.all_eq_true.mp U_first a (List.mem_range.mpr ha)
  simpa using h

variable {m a : ℕ} {f : Frame m}

def predicted (m a : ℕ) : Vec m :=
  fun j => if a = 0 then pulse m 0 j else (U (a - 1) (m - j.val) : ℝ)

theorem predicted_succ (a : ℕ) (j : Fin m) :
    predicted m (a + 1) j = (U a (m - j.val) : ℝ) := by simp [predicted]

theorem predicted_zero (m : ℕ) : predicted m 0 = pulse m 0 := by
  ext j; simp [predicted]

theorem predicted_rhs (a : ℕ) (j : Fin m) (h : j.val ≠ 0) :
    2 * predicted m a j = (rhsU a (m - j.val) : ℝ) := by
  unfold rhsU predicted
  by_cases e : a = 0 <;> simp [e, pulse, h]

theorem predicted_head (a : ℕ) (j : Fin m) (h : j.val = 0) :
    2 * predicted m a j = ((if a = 0 then 2 else rhsU a m : ℤ) : ℝ) := by
  unfold rhsU predicted
  by_cases e : a = 0 <;> simp [e, pulse, h]

theorem multiple256 {r : ℤ} (h : r % 256 = 0) :
    Regular 2 ((r : ℝ) / 256) := by
  obtain ⟨x, e⟩ := Int.dvd_of_emod_eq_zero h
  rw [e, Int.cast_mul, Int.cast_ofNat]
  convert Regular.int 2 x using 1; ring

theorem predicted_step (hm : 16 ∣ m) (hp : 13 ≤ m) (ha : a < 8) :
    ∃ v : Vec m, RV v ∧ act (Km m) (predicted m (a + 1)) =
      (2 : ℝ) • predicted m a + (256 : ℝ) • v := by
  refine ⟨fun j => ((act (Km m) (predicted m (a + 1))) j - 2 * predicted m a j) / 256, ?_, ?_⟩
  · intro j
    change Regular 2 ((predicted m (a + 1) (left j) +
      (if h : j.val + 1 < m then predicted m (a + 1) ⟨j.val + 1, h⟩ else
        (-1 : ℝ) * predicted m (a + 1) j) - 2 * predicted m a j) / 256)
    rw [predicted_succ, left]
    by_cases h : j.val = 0
    · rw [dif_pos (by omega), predicted_succ, predicted_head _ _ h]
      have h1 := (U_data ha (m - 1)).2.1 (by omega)
      rw [show m - 1 + 1 = m by omega] at h1
      have c := multiple256 h1
      simpa only [Int.cast_sub, Int.cast_add, h, Nat.zero_add, Nat.zero_sub, Nat.sub_zero] using c
    rw [predicted_rhs _ _ h]
    split
    · rw [predicted_succ]
      have c := multiple256 (U_data ha (m - (j.val + 1))).1
      rw [show m - (j.val + 1) + 2 = m - (j.val - 1) by omega,
        show m - (j.val + 1) + 1 = m - j.val by omega, Int.cast_sub, Int.cast_add] at c
      exact c
    · rw [predicted_succ, neg_one_mul]
      change Regular 2 (((U a (m - (j.val - 1)) : ℝ) + -(U a (m - j.val) : ℝ) -
        (rhsU a (m - j.val) : ℝ)) / 256)
      rw [show m - (j.val - 1) = 2 by omega, show m - j.val = 1 by omega, ← sub_eq_add_neg]
      simpa only [Int.cast_sub] using multiple256 (U_end ha).1
  · ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem predicted_ok (f : Frame m) (hm : 16 ∣ m) (hp : 13 ≤ m) (ha : a ≤ 8) :
    ∃ v : Vec m, RV v ∧ act (f.t^a) (pulse m 0) = predicted m a + (128 : ℝ) • v := by
  induction a with
  | zero => exact ⟨0, RV.zero, by simp [predicted_zero]⟩
  | succ a ih =>
    obtain ⟨u, hu, e⟩ := ih (by omega)
    obtain ⟨v, hv, b⟩ := predicted_step hm hp (a := a) (by omega)
    have d := congrArg (act f.t) b
    rw [← act_mul, mul_comm, f.kt, act_two, act_add_v, act_scale_v, act_scale_v] at d
    refine ⟨_, (f.ht.ap hu).sub (f.ht.ap hv), ?_⟩
    rw [pow_succ', act_mul, e, act_add_v, act_scale_v]
    ext j
    have c := congrFun d j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply] at c ⊢
    linarith

theorem moment (f : Frame m) (hm : 16 ∣ m) (hp : 13 ≤ m) (ha : a < 8) (j : Fin m) :
    Modulo 2 7 (act (f.t^(a + 1)) (pulse m 0) j) (U a (m - j.val)) := by
  obtain ⟨v, hv, e⟩ := predicted_ok f hm hp (a := a + 1) ha
  refine ⟨_, hv j, ?_⟩
  rw [e, Pi.add_apply, predicted_succ, Pi.smul_apply, smul_eq_mul]
  norm_num

theorem moment5 (f : Frame m) (hm : 16 ∣ m) (hp : 13 ≤ m) (ha : a < 8) (j : Fin m) :
    Modulo 2 5 (act (f.t^(a + 1)) (pulse m 0) j) (U a ((m - j.val) % 32)) := by
  apply ((moment f hm hp ha j).weaken (j := 5) (by decide)).changeInt
  exact Int.dvd_of_emod_eq_zero (U_data ha _).2.2

end Fault.Arithmetic.Q2

/- Entries of a series along the cyclic head column. -/
namespace Fault.Arithmetic.Q2

variable {m : ℕ} {σ : ℝ}

def coord {R : Type*} [CommRing R] (x : R) (j : ℕ) := P x (j + 1) - P x j

theorem coord_step {R : Type*} [CommRing R] (x : R) (j : ℕ) :
    coord x (j + 2) = coord x (j + 1) * x - coord x j := by
  unfold coord
  rw [P2 x (j + 1), P2 x j]
  ring

theorem coord_zero (σ : ℝ) (p j : Fin m) (h : p.val = 0) (v : Vec m) :
    act (coord (K m σ) j.val) v p = v j := by
  obtain ⟨j, hj⟩ := j
  change act (coord (K m σ) j) v p = v ⟨j, hj⟩
  induction j using twoStep generalizing v with
  | z =>
    have e : p = (⟨0, hj⟩ : Fin m) := Fin.ext h
    rw [coord, P1, P0, sub_zero, act_one, e]
  | s =>
    rw [coord, P2 _ 0, P1, P0, mul_one, sub_zero, act_sub, act_one, Pi.sub_apply]
    change v (left p) + (if h : p.val + 1 < m then v ⟨p.val + 1, h⟩ else σ * v p) - v p = v ⟨1, hj⟩
    rw [dif_pos (by omega), show left p = p from Fin.ext (show p.val - 1 = p.val by omega),
      show (⟨p.val + 1, by omega⟩ : Fin m) = ⟨1, hj⟩ from Fin.ext (show p.val + 1 = 1 by omega)]
    ring
  | h j a b =>
    rw [coord_step, act_sub, act_mul, Pi.sub_apply, b _ (by omega), a _ (by omega)]
    change v ⟨j + 1 - 1, by omega⟩+
      (if h : j + 1 + 1 < m then v ⟨j + 1 + 1, h⟩ else σ * v ⟨j + 1, by omega⟩) - v ⟨j, by omega⟩ = _
    rw [dif_pos hj, show (⟨j + 1 - 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ from Fin.ext (show j + 1 - 1 = j by omega)]
    ring

theorem coord_Q {R : Type*} [CommRing R] (x : R) (j : ℕ) :
    Q x (j + 1) = coord x j + coord x (j + 1) := by
  rw [q_from_p]
  unfold coord
  rw [P2]
  ring

theorem coord_delta {R : Type*} [CommRing R] (x : R) (j : ℕ) :
    (2 - x) * P x (j + 1) = coord x j - coord x (j + 1) := by
  unfold coord
  rw [P2]
  ring

def sample (j : Fin m) : M m →ₗ[ℝ] ℝ where
  toFun x := act x (pulse m 0) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_eq (j : Fin m) (x : M m) : sample j x = act x (pulse m 0) j := rfl

def pair (hp : 13 ≤ m) : M m →ₗ[ℝ] ℝ :=
  sample ⟨m - 1, by omega⟩ + sample ⟨m - 2, by omega⟩

theorem pair_eq (hp : 13 ≤ m) (x : M m) :
    pair hp x = act (Q (Km m) (m - 1) * x) (pulse m 0) ⟨0, by omega⟩ := by
  rw [show m - 1 = m - 2 + 1 by omega, coord_Q, act_mul, act_add, Pi.add_apply,
    coord_zero _ _ (⟨m - 2, by omega⟩ : Fin m) rfl, coord_zero _ _ (⟨m - 2 + 1, by omega⟩ : Fin m) rfl,
    add_comm, show (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (show m - 2 + 1 = m - 1 by omega)]
  rfl

theorem sample_regular (j : Fin m) {x : M m} (h : RC x) : Regular 2 (sample j x) :=
  h.ap (pulse_reg m 0) j

theorem pair_regular (hp : 13 ≤ m) {x : M m} (h : RC x) : Regular 2 (pair hp x) :=
  (sample_regular _ h).add (sample_regular _ h)

theorem pair_moment (f : Frame m) (hm : 16 ∣ m) (hp : 13 ≤ m) {a : ℕ} (ha : a < 8) :
    Modulo 2 7 (pair hp (f.t^(a + 1))) (if a < 2 then -2 else 0) := by
  have e := (moment f hm hp ha ⟨m - 1, by omega⟩).add (moment f hm hp ha ⟨m - 2, by omega⟩)
  simp only [Nat.sub_sub_self (show 1 ≤ m by omega), Nat.sub_sub_self (show 2 ≤ m by omega)] at e
  exact e.changeInt (Int.dvd_of_emod_eq_zero (U_end ha).2)

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

variable {m d : ℕ} {v : Vec m} {σ : ℝ}

def Band (d : ℕ) (v : Vec m) := ∀ j : Fin m, d < j.val → v j = 0

namespace Band

theorem head (m : ℕ) : Band 0 (pulse m 0) := by
  intro j h; exact if_neg (by omega)

theorem path_step (h : Band d v) (σ : ℝ) : Band (d + 1) (path m σ v) := by
  intro j b
  change v (left j) + (if q : j.val + 1 < m then v ⟨j.val + 1, q⟩ else σ * v j) = 0
  rw [h _ (show d < j.val - 1 by omega), zero_add]
  split
  · exact h _ (show d < j.val + 1 by omega)
  · rw [h j (by omega), mul_zero]

theorem z_step (h : Band d v) : Band (d + 1) (act (Frame.z (m := m)) v) := by
  intro j b
  rw [Frame.z, act_mul, act_base]
  change act (castR (1 / 2)) _ j = _
  rw [act_real, Pi.smul_apply, smul_eq_mul, h.path_step (-1) j b, mul_zero]

theorem z_pow (m a : ℕ) : Band a (act ((Frame.z (m := m))^a) (pulse m 0)) := by
  induction a with
  | zero => rw [pow_zero, act_one]; exact head _
  | succ a ih => rw [pow_succ', act_mul]; exact ih.z_step

theorem A_step (h : Band d v) (σ : ℝ) : Band (d + 1) (act (A m σ) v) := by
  intro j b
  rw [act_sub, act_four, act_base, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    h.path_step σ j b, h j (by omega)]
  ring

theorem Q_head (m : ℕ) (σ : ℝ) (i : ℕ) :
    Band i (act (Q (A m σ) i) (pulse m 0)) := by
  induction i using twoStep with
  | z =>
    intro j h
    rw [Q0, act_two, Pi.smul_apply, smul_eq_mul, head _ j h, mul_zero]
  | s => exact (head _).A_step σ
  | h i a b =>
    intro j h
    rw [Q2step, act_sub, act_mul, Pi.sub_apply, b.A_step σ j h, a j (by omega), sub_zero]

end Band

theorem sample_z (j : Fin m) {a : ℕ} (h : a < j.val) :
    sample j (Frame.z^a) = 0 := Band.z_pow _ _ _ h

theorem pair_z (hp : 13 ≤ m) {a : ℕ} (h : a < m - 2) :
    pair hp (Frame.z^a) = 0 := by
  unfold pair
  rw [LinearMap.add_apply, sample_z _ (by change a < m - 1; omega), sample_z _ h, add_zero]

theorem sample_Q (j : Fin m) {a : ℕ} (h : a < j.val) :
    sample j (Q (A m (-1)) a) = 0 := Band.Q_head _ _ _ _ h

end Fault.Arithmetic.Q2

/- A coefficient extraction rule for linear functionals whose small
   polynomial moments vanish. No bound on the pole shifts is required
   for the integrality statement. -/
namespace Fault.Arithmetic.Q2

variable {m k b d : ℕ} {f : Frame m} {x y : M m}
  {φ : M m →ₗ[ℝ] ℝ} {μ : ℕ → ℤ}

theorem map_sc (φ : M m →ₗ[ℝ] ℝ) (a : ℝ) (x : M m) :
    φ (sc a * x) = a * φ x := by
  unfold sc
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem map_int (φ : M m →ₗ[ℝ] ℝ) (a : ℤ) (x : M m) :
    φ ((a : M m) * x) = (a : ℝ) * φ x := by
  have e := map_sc φ (a : ℝ) x
  unfold sc at e
  rw [map_intCast] at e
  exact e

theorem map_num (φ : M m →ₗ[ℝ] ℝ) (a : ℕ) [a.AtLeastTwo] (x : M m) :
    φ (OfNat.ofNat a * x) = OfNat.ofNat a * φ x := by
  have e := map_sc φ (OfNat.ofNat a) x
  unfold sc at e
  rw [map_ofNat] at e
  exact e

structure Probe (f : Frame m) (k b d : ℕ) (φ : M m →ₗ[ℝ] ℝ) (μ : ℕ → ℤ) : Prop where
  small : k ≤ 6
  kill : ∀ a < b, φ (Frame.z^a) = 0
  values : ∀ a < d, Modulo 2 k (φ (f.t^(a + 1))) (μ a)
  tiny : ∀ x, Series f x → Modulo 2 k (φ (f.t^(d + 1) * x)) 0

def evalLow (μ : ℕ → ℤ) : ℕ → ℕ → Co → ℤ
| 0, _, _ => 0
| n + 1, r, l => l.headD 0 * μ r + evalLow μ n (r + 1) l.tail

namespace Probe
variable (p : Probe f k b d φ μ)
include p

theorem regular (h : Series f x) : Regular 2 (φ (f.t * x)) := by
  have aux : ∀ n r, n + r = d → ∀ y, Series f y → Regular 2 (φ (f.t^(r + 1) * y)) := by
    intro n
    induction n with
    | zero =>
      intro r e y a
      rw [show r = d by omega]
      exact (p.tiny _ a).regular
    | succ n ih =>
      intro r e y a
      obtain ⟨c, u, hc, hu, g⟩ := a.split
      rw [g, mul_add, mul_comm _ (sc _), ← mul_assoc _ f.t u, ← pow_succ, map_add, map_sc]
      exact (hc.mul (p.values r (by omega)).regular).add (ih (r + 1) (by omega) u hu)
  simpa only [pow_one] using aux d 0 rfl x h

theorem shift (a : ℕ) (ha : a + 1 < b) (c : ℝ) (x : M m) :
    φ (Frame.z^(a + 1) * (sc c + f.t * x)) = φ (Frame.z^a * x) := by
  rw [mul_add, mul_comm _ (sc _), map_add, map_sc, p.kill _ (by omega), mul_zero, zero_add,
    ← mul_assoc _ f.t x, pow_succ, mul_assoc _ Frame.z f.t, f.zt, mul_one]

theorem shift0 (h : 0 < b) (c : ℝ) (x : M m) :
    φ (sc c + f.t * x) = φ (f.t * x) := by
  have s := p.kill 0 h
  rw [pow_zero] at s
  rw [map_add, show sc c = sc c * (1 : M m) by rw [mul_one], map_sc, s, mul_zero, zero_add]

theorem pole (h : Series f x) {a : ℕ} (ha : a < b) : Regular 2 (φ (Frame.z^a * x)) := by
  induction a generalizing x with
  | zero =>
    obtain ⟨c, u, hc, hu, e⟩ := h.split
    rw [pow_zero, one_mul, e, p.shift0 ha]
    exact p.regular hu
  | succ a ih =>
    obtain ⟨c, u, hc, hu, e⟩ := h.split
    rw [e, p.shift a (by omega)]
    exact ih hu (by omega)

theorem low (n r : ℕ) (e : n + r = d) (l : Co) :
    Modulo 2 k (φ (f.t^(r + 1) * peval f.t l)) (evalLow μ n r l) := by
  induction n generalizing r l with
  | zero =>
    rw [show r = d by omega, evalLow]
    exact p.tiny _ (peval_series _ _)
  | succ n ih =>
    rw [evalLow, peval_head _ l, mul_add, mul_comm _ (l.headD 0 : M m), ← mul_assoc _ f.t _,
      ← pow_succ, map_add, map_int]
    exact ((Modulo.int _ _ _).mul (p.values r (by omega))).add
      (ih (r + 1) (by omega) _)

theorem eval (l : Co) {a : ℕ} (ha : a < b) :
    Modulo 2 k (φ (Frame.z^a * peval f.t l)) (evalLow μ d 0 (l.drop (a + 1))) := by
  have lead (l : Co) : peval f.t l = sc (l.headD 0 : ℝ) + f.t * peval f.t l.tail := by
    unfold sc; rw [map_intCast, peval_head _ l]
  induction a generalizing l with
  | zero =>
    rw [pow_zero, one_mul, lead, p.shift0 ha]
    simpa only [Nat.zero_add, pow_one, List.drop_one] using p.low d 0 rfl l.tail
  | succ a ih =>
    rw [lead, p.shift a (by omega)]
    have b := ih l.tail (by omega)
    simpa only [← List.drop_one, List.drop_drop, Nat.add_comm 1] using b

theorem approx {l : Co} (h : Ap f 13 x l) {a : ℕ} (ha : a < b) (e : a + d < 13) :
    Modulo 2 k (φ (Frame.z^a * x)) (evalLow μ d 0 (l.drop (a + 1))) := by
  obtain ⟨u, v, hu, hv, c⟩ := h
  have g : Frame.z^a * x = Frame.z^a * peval f.t l+
      64 * (Frame.z^a * u) + f.t^(d + 1) * (f.t^(12 - a - d) * v) := by
    calc
      _ = Frame.z^a * (peval f.t l + (64 * u + f.t^13 * v)) := by rw [← c, add_sub_cancel]
      _ = Frame.z^a * peval f.t l + 64 * (Frame.z^a * u) + (Frame.z^a * f.t^13) * v := by ring
      _ = _ := by
        rw [show f.t^13 = f.t^a * f.t^((d + 1) + (12 - a - d)) by rw [← pow_add,
            show a + (d + 1 + (12 - a - d)) = 13 by omega],
          ← mul_assoc (Frame.z^a) (f.t^a), ← mul_pow, f.zt, one_pow, one_mul, pow_add, mul_assoc]
  rw [g, map_add, map_add, map_num _ 64]
  have c64 : Modulo 2 k (64 * φ (Frame.z^a * u)) 0 := by
    have z := (Modulo.ofRegular (p.pole hu ha) 6).weaken p.small
    norm_num at z
    exact z
  have q := ((p.eval l ha).add c64).add (p.tiny _ ((Series.var.pow (12 - a - d)).mul hv))
  simpa only [add_zero] using q

end Probe
end Fault.Arithmetic.Q2
