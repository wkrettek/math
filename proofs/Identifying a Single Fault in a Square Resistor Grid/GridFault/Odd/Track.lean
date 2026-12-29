import GridFault.Odd.Digits

/-!
# Surviving indices for vertical pairs
-/

noncomputable section

/- Three residue patterns on a period-eight lattice. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

def base8 (h j : ℕ) (k : Fin 3) : ℤ :=
  let n := 2 * (h % 4) + 17
  let r := j % 8
  if k = 0 then fst8 n r + lst8 n (n - 1 - r)
  else if k = 1 then fst8 n r - fst8 n (n - 1 - r)
  else fst8 n (r + 7) + fst8 n (r + 1) - fst8 n r + lst8 n r

def tone (h i j : ℕ) (k : Fin 3) : ℤ :=
  if i % 2 = 1 then (if i % 4 = 1 then 1 else -1) * base8 h j k
  else if k = 1 then 0 else
    (if (if k = 0 then (j + 2 * (h % 2) + 1) % 4 ≥ 2 else j % 4 ≥ 2) then 1 else -1) * ↑(i % 8)

def harmonic8 (h i j : ℕ) (k : Fin 3) : Prop :=
  (8 : ℤ) ∣ 4 * tone h (i + 1) j k - tone h i j k - tone h (i + 1) (j + 7) k-
    tone h (i + 1) (j + 1) k - tone h (i + 2) j k

instance (h i j : ℕ) (k : Fin 3) : Decidable (harmonic8 h i j k) := by
  unfold harmonic8
  infer_instance

set_option maxHeartbeats 1000000 in
theorem tones : ∀ h : Fin 4, ∀ i j : Fin 8, ∀ k : Fin 3,
    harmonic8 h.val i.val j.val k := by decide +kernel

end Fault.Arithmetic.Slice

/- Direct check of the physical data on the first cut. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid Region
variable {m : ℕ} {g : Field m (m + 1)} {i : Row m} {j : Axis m}

def paints (g : Field m (m + 1)) (k : Fin 3) :=
  if k = 0 then top g else if k = 1 then side g else leftPerturb g

def paint1 (n j r : ℕ) (k : Fin 3) : ℤ :=
  if k = 0 then fst8 n j + lst8 n r else if k = 1 then fst8 n j - fst8 n r
  else fst8 n (j - 1) + fst8 n (j + 1) - fst8 n j + lst8 n j

theorem paint_init (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 6 < m + 2)
    (t : 4 ≤ j.val) (r : 3 ≤ j.rev.val) (k : Fin 3) :
    Modulo 2 3 (size m * paints g k 0 j) (paint1 (m + 2) j.val j.rev.val k) := by
  obtain ⟨a, b⟩ := limits hg ho hn (show 3 ≤ j.val by omega)
  obtain ⟨c, d⟩ := limits hg ho hn (show 3 ≤ j.rev.val by omega)
  rw [Fin.rev_rev] at d
  unfold paints paint1
  split
  · rw [top, Fin.rev_zero]
    convert a.add d using 1
    ring
  split
  · rw [side]
    convert a.sub c using 1
    ring
  have t' : (prev j).val = j.val - 1 := Rim.left_val _
  have r' : (next j).val = j.val + 1 := by
    rw [Rim.right_val]
    rw [Fin.val_rev] at r
    split <;> omega
  have z := (limits (j := prev j) hg ho hn (by omega)).1
  have w := (limits (j := next j) hg ho hn (by omega)).1
  rw [t'] at z
  rw [r'] at w
  simp only [leftPerturb, near, liftY, line, Fin.rev_zero, Bool.false_eq_true, false_and, if_false]
  convert ((z.add w).sub a).add b using 1
  ring

/- Lifting the finite recurrence and its initial data to arbitrary indices. -/

theorem tone_cong {h c u v s t : ℕ} (a : h % 4 = c % 4) (b : u % 8 = v % 8) (d : s % 8 = t % 8)
    (k : Fin 3) : tone h u s k = tone c v t k := by
  have e : (s + 2 * (h % 2) + 1) % 4 = (t + 2 * (c % 2) + 1) % 4 := by omega
  simp only [tone, base8, a, b, d, e, show u % 4 = v % 4 by omega,
      show s % 4 = t % 4 by omega, show u % 2 = v % 2 by omega]

theorem rhythm (h i j : ℕ) (u : 1 ≤ j) (k : Fin 3) :
    (8 : ℤ) ∣ 4 * tone h (i + 1) j k - tone h i j k - tone h (i + 1) (j - 1) k-
    tone h (i + 1) (j + 1) k - tone h (i + 2) j k := by
  have e := tones ⟨h % 4, by omega⟩ ⟨i % 8, by omega⟩ ⟨j % 8, by omega⟩ k
  unfold harmonic8 at e
  suffices a :
      4 * tone h (i + 1) j k - tone h i j k - tone h (i + 1) (j - 1) k-
      tone h (i + 1) (j + 1) k - tone h (i + 2) j k =
      4 * tone (h % 4) (i % 8 + 1) (j % 8) k - tone (h % 4) (i % 8) (j % 8) k - tone (h % 4) (i % 8 + 1) (j % 8 + 7) k-
      tone (h % 4) (i % 8 + 1) (j % 8 + 1) k - tone (h % 4) (i % 8 + 2) (j % 8) k by rw [a]; exact e
  repeat' first | apply congrArg₂ (·-· : ℤ → ℤ → ℤ) | apply congrArg ((4 : ℤ)*·) |
    (apply tone_cong <;> omega)

theorem bend_cong {u v s t : ℕ} (b : u % 8 = v % 8) (d : s % 8 = t % 8) :
    bend u s = bend v t := by
  unfold bend wobble
  rw [show u % 4 = v % 4 by omega, show s % 4 = t % 4 by omega]
  split_ifs <;> omega

theorem fst_cong {u v s t : ℕ} (p : 0 < u) (q : 0 < v) (b : u % 8 = v % 8) (d : s % 8 = t % 8) :
    fst8 u s = fst8 v t := by
  unfold fst8
  rw [bend_cong b d, bend_cong (s := u - 1) (t := v - 1) b (by omega)]
  unfold wave; rw [show (u - 1) % 4 = (v - 1) % 4 by omega]

theorem lst_cong {u v s t : ℕ} (p : 0 < u) (q : 0 < v) (b : u % 8 = v % 8) (d : s % 8 = t % 8) :
    lst8 u s = lst8 v t := by
  unfold lst8 wobble; rw [show (u - 1) % 4 = (v - 1) % 4 by omega, show s % 4 = t % 4 by omega]

theorem first_tone (ho : (m + 2) % 2 = 1) (t : 4 ≤ j.val) (k : Fin 3) :
    paint1 (m + 2) j.val j.rev.val k = tone ((m + 2) / 2) 1 j.val k := by
  have r := Fin.val_rev j
  simp only [tone, base8, paint1, show 1 % 2 = 1 by decide, show 1 % 4 = 1 by decide, if_true, one_mul]
  split
  · exact congrArg₂ (·+·) (fst_cong (by omega) (by omega) (by omega) (by omega))
      (lst_cong (by omega) (by omega) (by omega) (by omega))
  split
  · exact congrArg₂ (·-·) (fst_cong (by omega) (by omega) (by omega) (by omega))
      (fst_cong (by omega) (by omega) (by omega) (by omega))
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·-·)
    · apply congrArg₂ (·+·) <;> apply fst_cong <;> omega
    apply fst_cong <;> omega
  apply lst_cong <;> omega

end Fault.Arithmetic.Slice

/- The fourth weighted moment controls the displaced current on even cuts. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m k d : ℕ} {w x : Mat m}

theorem fourth (p : Filter m) (ho : (m + 2) % 2 = 1) (hn : 5 < m + 2)
    (v : Sample p.f (halfKey m) d) (b : 4 ≤ d) :
    Modulo 2 1 (v.val ((halfKey m)^4 * p.l)) 1 := by
  obtain ⟨x, r, s, _, e, rr, _, a, _⟩ := p.truncated ho hn
  let z := halfKey m
  rw [← double_key] at e
  let y := (key m)^4 * r
  have q : z^4 * p.l = z^4 - 3 * z^3 + z + 2 * y := by
    rw [a, inv5]
    have t : z^4 * (32 * r) = 2 * y := by unfold y; rw [← double_key]; unfold z; ring
    rw [mul_add, t]
    dsimp only [z]
    linear_combination ((-3) * (halfKey m)^3 + halfKey m * ((2 * halfKey m * x)^2+
      2 * halfKey m * x + 1)) * e
  have u : Modulo 2 1 (2 * v.val y) 0 := ⟨_, v.reg _ (((key_reg m).pow 4).mul rr), by norm_num [y]⟩
  have i := v.head 1 (by omega)
  rw [pow_one] at i
  have a₁ := v.head 3 (by omega)
  have a₂ := v.head 4 b
  rw [q, show 3 * z^3 = z^3 + z^3 + z^3 by ring, map_add, map_add, map_sub, map_add, map_add, tmul]
  exact (((a₂.sub ((a₁.add a₁).add a₁)).add i).add u).changeInt (by decide)

end Fault.Arithmetic.Slice

/- When the index is even the third current is a unit after normalizing. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m k d : ℕ} {w : Mat m}

theorem third_unit (p : Filter m) (ho : (m + 2) % 2 = 1) (hn : 5 < m + 2)
    (v : Sample p.f (halfKey m) d) (b : 4 ≤ d)
    (s : Fits (halfKey m) k w (halfKey m)) (l : k + 3 ≤ d) :
    Modulo 2 1 (other v w p.l p.mass) 1 := by
  let z := halfKey m
  have u := fourth p ho hn v b
  rw [show (halfKey m)^4 = halfKey m * (halfKey m)^3 by ring] at u
  have a := s.read v 3 l p.l_series u
  have e := (v.short (by omega) p.a_close).2
  have r : Modulo 2 1 (v.val (w * p.a)) 0 := by
    simpa using s.read v 0 (by omega) p.a_series (r := 0) (by simpa using e)
  have q := v.read (s.poly.mul Poly.var) (by omega) p.a_series
  have y : Modulo 2 1 (2 * v.val (w * z * p.a)) 0 := ⟨_, q, by norm_num [z]⟩
  have t : w * z^3 * p.mass = w * z^3 * p.l + 2 * (w * z * p.a) := by
    have f : z * p.f.t = 1 := p.zt
    unfold Filter.mass
    linear_combination 2 * w * z * p.a * (z * p.f.t + 1) * f
  unfold other readNext
  rw [t, map_add, tmul, Filter.mass, shift_read]
  convert (a.add y).sub r using 1
  ring

end Fault.Arithmetic.Slice

/- Even cuts are detected by the parity of the displaced reading. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid Region
variable {m : ℕ} {g : Field m (m + 1)} {i : Row m} {j : Axis m}

theorem vertical_even {g : Field m (m + 1)} (hg : Green g) (ho : (m + 2) % 2 = 1) {i : Row m} {j : Axis m}
    (h : i.val + 3 < j.val) (r : i.val + 2 < j.rev.val) (b : 3 < j.rev.val) (he : (i.val + 1) % 2 = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ Regular 2 (t * flow (A m, B m) (.inr (i, j))) ∧
      Regular 2 (t * flow (A m, C m) (.inr (i, j))) ∧
      Modulo 2 1 (t * flow (E m, D m) (.inr (i, j))) 1 := by
  obtain ⟨p⟩ := filter_exists ho (by omega)
  let k := max 3 (i.val + 2)
  have hj : k < j.val := by unfold k; omega
  have hr : k < j.rev.val := by unfold k; omega
  let v := p.toWindow.sample ho j hj
  let u := p.toWindow.sample ho j.rev hr
  obtain ⟨d, w, hd, c, e⟩ := cut (halfKey m) (i.val + 1) (by omega)
  rw [Nat.add_sub_cancel] at c
  have plus : Modulo 2 1 (v.val ((halfKey m)^(i.val + 3))) 1 := by
    change Modulo 2 1 (observe j _) 1
    rw [far j h]
    exact odd_mean ho
  obtain ⟨_, b'⟩ := signals v u (by unfold k; omega) c (by unfold k; omega)
    p.l_series p.a_series p.l_close p.a_close plus
  have f := farther hg p (show i.val + 2 < j.val by omega) (show i.val + 1 < j.rev.val by omega)
  dsimp only at f
  simp only [zig_scale e] at f
  obtain ⟨f₁, f₂, f₃, f₄⟩ := f
  let D₀ : ℝ := (-1 : ℝ)^(i.val + 1) * d
  have nz : D₀ ≠ 0 := by unfold D₀; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have nt : size m / D₀ ≠ 0 := div_ne_zero (by unfold size; positivity) nz
  have X : size m / D₀ * flow (A m, B m) (.inl (i, j)) = beam v u w p.l p.mass := by
    rw [div_mul_eq_mul_div, f₁, div_eq_iff nz]
    dsimp only [beam, readAt, v, u, Window.sample, D₀]
    ring
  have Y : size m / D₀ * flow (A m, C m) (.inl (i, j)) = across v u w p.mass := by
    rw [div_mul_eq_mul_div, f₂, div_eq_iff nz]
    dsimp only [across, readAt, v, u, Window.sample, D₀]
    ring
  refine ⟨_, nt, ?_, ?_, ?_⟩
  · rw [flow_transpose]
    change Regular 2 (size m / D₀ * flow (A m, C m) (.inl (i, j)))
    rw [Y]
    exact b'.2.1
  · rw [flow_transpose]
    change Regular 2 (size m / D₀ * flow (A m, B m) (.inl (i, j)))
    rw [X]
    exact b'.1
  have Z : size m / D₀ * flow (E m, D m) (.inr (i, j)) = other v w p.l p.mass := by
    rw [div_mul_eq_mul_div, f₄, div_eq_iff nz]
    dsimp only [other, readAt, readNext, v, Window.sample, D₀]
    ring
  rw [Z]
  rw [lead, he, if_neg (by decide : (0 : ℕ) ≠ 1)] at c
  exact third_unit p ho (by omega) (p.toWindow.sample ho j h) (by omega) c le_rfl

/- The opposite sign of AB selects one of the two left-hand offsets. -/

theorem spare (h : ℕ) (r : ℕ) (a : r = 4 ∨ r = 5) :
    (2 : ℤ) ∣ tone h 1 r 2 ∧ ((2 : ℤ) ∣ tone h 1 r 0 - 1 ∨ (2 : ℤ) ∣ tone h 1 r 1 - 1) := by
  have t : ∀ s : Fin 4, ∀ v : Fin 2,
      (2 : ℤ) ∣ tone s.val 1 (v.val + 4) 2 ∧
      ((2 : ℤ) ∣ tone s.val 1 (v.val + 4) 0 - 1 ∨ (2 : ℤ) ∣ tone s.val 1 (v.val + 4) 1 - 1) := by decide +kernel
  have p := t ⟨h % 4, by omega⟩ ⟨r - 4, by omega⟩
  change (2 : ℤ) ∣ tone (h % 4) 1 (r - 4 + 4) 2 ∧
    ((2 : ℤ) ∣ tone (h % 4) 1 (r - 4 + 4) 0 - 1 ∨ (2 : ℤ) ∣ tone (h % 4) 1 (r - 4 + 4) 1 - 1) at p
  rw [show r - 4 + 4 = r by omega] at p
  simpa only [tone, base8, Nat.mod_mod, show (h % 4) % 2 = h % 2 by omega] using p

def align (a b : Fin 3 → ℤ) :=
  (8 : ℤ) ∣ a 0 * b 1 + a 1 * b 0 ∧ (8 : ℤ) ∣ a 0 * b 2 - a 2 * b 0 ∧ (8 : ℤ) ∣ a 1 * b 2 + a 2 * b 1

instance (a b : Fin 3 → ℤ) : Decidable (align a b) := by unfold align; infer_instance

theorem decode_table : ∀ h : Fin 4, ∀ u : Fin 2, ∀ v : Fin 4, ∀ j : Fin 8,
    align (tone h.val 1 (u.val + 4)) (tone h.val (2 * v.val + 1) j.val) →
      u.val = h.val % 2 ∧ j.val = u.val + 4 := by decide +kernel

theorem decode (h r i j : ℕ) (a : r = 4 ∨ r = 5) (b : i % 2 = 1)
    (l : align (tone h 1 r) (tone h i j)) : r = h % 2 + 4 ∧ j % 8 = r := by
  have e := decode_table ⟨h % 4, by omega⟩ ⟨r - 4, by omega⟩ ⟨i % 8 / 2, by omega⟩ ⟨j % 8, by omega⟩
  have y : tone (h % 4) (2 * (i % 8 / 2) + 1) (j % 8) = tone h i j := by
    funext k; apply tone_cong <;> omega
  have w : tone (h % 4) 1 (r - 4 + 4) = tone h 1 r := by
    funext k; apply tone_cong <;> omega
  have q := e (by rw [w, y]; exact l)
  dsimp only at q
  omega

/- The interior equation for all three current fields. -/

theorem paint_step (hg : Green g) (k : Fin 3) (hi : i ≠ Fin.last m)
    (t : 3 ≤ j.val) (r : 3 ≤ j.rev.val) :
    let f := paints g k
    size m * f (next i) j = 4 * (size m * f i j)-
      (if i = 0 then 0 else size m * f (prev i) j) - size m * f i (prev j) - size m * f i (next j) := by
  have a : (0 : Axis m) ≠ j := by rw [Ne, Fin.ext_iff]; simp; omega
  have b : (0 : Axis m) ≠ j.rev := by rw [Ne, Fin.ext_iff]; rw [Fin.val_zero]; omega
  have c : (1 : Axis m) ≠ j := by
    rw [Ne, Fin.ext_iff]
    change 1 ≠ j.val
    omega
  have h : rect false (paints g k) i j = 0 := by
    unfold paints
    split
    · change rect false (fun x y => g x y + flipX g x y) i j = 0
      rw [rect_add, rect_flipX, hg, hg]
      simp [mass, a]
    split
    · rw [hg.side_lap]; simp [mass, a, b]
    rw [hg.left_lap _ _ b]; simp [mass, c]
  dsimp only
  simp only [rect, line, Bool.false_eq_true, false_and, if_false, true_and, hi] at h
  by_cases e : i = 0
  · rw [if_pos e] at h ⊢
    rw [show prev i = i by rw [e, prev_zero]] at h
    linear_combination -(size m) * h
  rw [if_neg e] at h ⊢
  linear_combination -(size m) * h

/- All vertical readings in the wedge, modulo eight without any weight depending on the cut. -/

theorem atlas (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 6 < m + 2)
    (a : i.val + 4 ≤ j.val) (b : i.val + 3 ≤ j.rev.val) (k : Fin 3) :
    Modulo 2 3 (size m * paints g k i j) (tone ((m + 2) / 2) (i.val + 1) j.val k) := by
  induction eqs : i.val using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    rw [← eqs]
    induction i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, Nat.zero_add, ← first_tone ho (by omega : 4 ≤ j.val) k]
      exact paint_init hg ho hn a b k
    | succ z =>
      let u := (z.castSucc : Row m)
      have e : u.val + 1 = n := by rw [← eqs]; rfl
      rw [Fin.val_succ] at eqs a b ⊢
      have p : (prev j).val = j.val - 1 := Rim.left_val _
      have q : (next j).val = j.val + 1 := by
        rw [Rim.right_val]; rw [Fin.val_rev] at b; split <;> omega
      have h := ih u.val (by omega) (i := u) (j := j) (by omega) (by omega) rfl
      have l := ih u.val (by omega) (i := u) (j := prev j) (by omega)
        (by rw [Fin.val_rev] at b ⊢; omega) rfl
      have r := ih u.val (by omega) (i := u) (j := next j) (by omega)
        (by rw [Fin.val_rev] at b ⊢; omega) rfl
      rw [p] at l
      rw [q] at r
      have d : Modulo 2 3 (if u = 0 then 0 else size m * paints g k (prev u) j)
          (tone ((m + 2) / 2) u.val j.val k) := by
        split
        next t =>
          rw [t, Fin.val_zero]
          have f : tone ((m + 2) / 2) 0 j.val k = 0 := by simp [tone]
          rw [f]; exact Modulo.zero _ _
        next t =>
          rw [Fin.ext_iff, Fin.val_zero] at t
          have w := Rim.left_val u
          have y := ih (prev u).val (by omega) (i := prev u) (j := j) (by omega) (by omega) rfl
          rwa [show (prev u).val + 1 = u.val by omega] at y
      have c : Modulo 2 3 4 4 := by simpa using Modulo.int 2 3 4
      have s := ((((c.mul h).sub d).sub l).sub r).changeInt
        (show (2 : ℤ)^3 ∣ _ from rhythm ((m + 2) / 2) u.val j.val (by omega) k)
      have f : u ≠ Fin.last m := z.castSucc_ne_last
      rw [← paint_step hg k f (by omega : 3 ≤ j.val) (by omega : 3 ≤ j.rev.val),
        show next u = z.succ from next_cast z] at s
      exact s

theorem triple8 (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 6 < m + 2)
    (a : i.val + 4 ≤ j.val) (b : i.val + 3 ≤ j.rev.val) :
    let v := tone ((m + 2) / 2) (i.val + 1) j.val
    Modulo 2 3 (size m * flow (A m, C m) (.inr (i, j))) (v 0) ∧
    Modulo 2 3 (size m * flow (A m, B m) (.inr (i, j))) (v 1) ∧
    Modulo 2 3 (size m * flow (E m, D m) (.inr (i, j))) (v 2) := by
  rw [flow_transpose, flow_transpose, hg.EDv]
  change Modulo 2 3 (size m * flow (A m, B m) (.inl (i, j))) _ ∧
    Modulo 2 3 (size m * flow (A m, C m) (.inl (i, j))) _ ∧ _
  rw [hg.AB, hg.AC, show g i j + g i.rev j.rev - liftY g i j = leftPerturb g i j by
    unfold leftPerturb near; ring]
  exact ⟨atlas hg ho hn a b 0, atlas hg ho hn a b 1, atlas hg ho hn a b 2⟩

end Fault.Arithmetic.Slice

/- Two residues are compared after fixing the three physical signs. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid Region
variable {m : ℕ} {g : Field m (m + 1)} {i : Row m} {j : Axis m}

variable {s u : Site m} {t : ℝ}

theorem select_sign (hg : Green g) (h : MatchShift (locate west s) (locate east u) t) :
    size m * flow (A m, C m) (locate west s) =
      t * (size m * flow (A m, C m) (locate east u)) ∧
    size m * flow (A m, B m) (locate west s) =
      -(t * (size m * flow (A m, B m) (locate east u))) ∧
    size m * flow (E m, D m) (locate west s) =
      t * (size m * flow (E m, D m) (locate east u)) := by
  have ⟨a, b, c⟩ := h
  simp only [magnitude, sides] at a b
  simp only [extra, displaced] at c
  rw [locate, locate, flow_transpose, flow_transpose] at a b
  change |flow (A m, C m) (.inl (s.i, s.j))| = t * |flow (A m, C m) (.inl (u.i, u.j.rev))| at a
  change |flow (A m, B m) (.inl (s.i, s.j))| = t * |flow (A m, B m) (.inl (u.i, u.j.rev))| at b
  rw [hg.AC, hg.AC, side_rev, abs_neg, abs_of_pos (hg.side_pos _ s.upper),
    abs_of_pos (hg.side_pos _ u.upper)] at a
  rw [hg.AB, hg.AB, abs_of_pos (hg.top_pos ..), abs_of_pos (hg.top_pos ..)] at b
  rw [locate, locate, abs_of_pos (shifted_vertical ..), abs_of_pos (shifted_vertical ..)] at c
  simp only [locate]
  refine ⟨?_, ?_, ?_⟩
  · rw [flow_transpose, flow_transpose]
    change size m * flow (A m, B m) (.inl (s.i, s.j)) = t * (size m * flow (A m, B m) (.inl (u.i, u.j.rev)))
    rw [hg.AB, hg.AB, b]; ring
  · rw [flow_transpose, flow_transpose]
    change size m * flow (A m, C m) (.inl (s.i, s.j)) = -(t * (size m * flow (A m, C m) (.inl (u.i, u.j.rev))))
    rw [hg.AC, hg.AC, side_rev, a]; ring
  rw [c]; ring

theorem align_test {p q : Fin 3 → ℤ} {u v w a b c : ℝ}
    (e : u = t * a) (f : v = -(t * b)) (g : w = t * c)
    (s : Modulo 2 3 u (p 0) ∧ Modulo 2 3 v (p 1) ∧ Modulo 2 3 w (p 2))
    (d : Modulo 2 3 a (q 0) ∧ Modulo 2 3 b (q 1) ∧ Modulo 2 3 c (q 2)) :
    align p q := by
  obtain ⟨x, y, z⟩ := s
  obtain ⟨i, j, k⟩ := d
  have r := (x.mul j).add (y.mul i)
  have l := (x.mul k).sub (z.mul i)
  have m := (y.mul k).add (z.mul j)
  rw [show u * b + v * a = 0 by rw [e, f]; ring] at r
  rw [show u * c - w * a = 0 by rw [e, g]; ring] at l
  rw [show v * c + w * b = 0 by rw [f, g]; ring] at m
  have step {d : ℤ} (z : Modulo 2 3 0 d) : (8 : ℤ) ∣ d := by
    simpa using z.unique (Modulo.zero 2 3)
  exact ⟨step r, step l, step m⟩

/- Only a single left edge and one row class survive comparison in the lower wedge. -/

theorem read_index (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 12 ≤ m + 2)
    (x : s.i.val = 0) (y : s.j.val = 4 ∨ s.j.val = 5) (z : u.i.val + 2 < u.j.val)
    (ht : 0 < t) (h : MatchShift (locate west s) (locate east u) t) :
    s.j.val = ((m + 2) / 2) % 2 + 4 ∧ (u.i.val + 1) % 2 = 1 ∧ u.j.rev.val % 8 = s.j.val := by
  have r : s.j.val < s.j.rev.val := s.upper
  have v : u.j.val < u.j.rev.val := u.upper
  have l := triple8 (i := s.i) (j := s.j) hg ho (by omega) (by omega) (by omega)
  dsimp only at l
  rw [x, Nat.zero_add] at l
  have a : u.i.val + 4 ≤ u.j.rev.val := by omega
  have b : u.i.val + 3 ≤ u.j.rev.rev.val := by rw [Fin.rev_rev]; omega
  have odd : (u.i.val + 1) % 2 = 1 := by
    by_contra bad
    have j : 3 < u.j.rev.rev.val := by rw [Fin.rev_rev]; omega
    obtain ⟨D, hD, p, q, f⟩ := vertical_even hg ho (show u.i.val + 3 < u.j.rev.val by omega)
      (show u.i.val + 2 < u.j.rev.rev.val by omega) j (by omega)
    have i : size m ≠ 0 := by unfold size; positivity
    have c {w : Port (Node m)} (eq : |flow w (locate west s)|= t * |flow w (locate east u)|) :
        |D * flow w (locate east u)| =
          |D| / (|size m| *t) * |size m * flow w (locate west s)| := by
      rw [abs_mul, abs_mul, eq]; field_simp; ring
    obtain ⟨e, d⟩ := spare ((m + 2) / 2) s.j.val y
    have f₀ := (l.2.2.weaken (by decide : 1 ≤ 3)).changeInt
      (s := 0) (by simpa using e)
    rcases d with d|d
    · exact odd_v_even (t := |D|/(|size m| *t)) (by positivity) (c (w := (A m, C m)) h.2.1)
        (c (w := (E m, Grid.D m)) h.2.2) q ((l.1.weaken (by decide : 1 ≤ 3)).changeInt d) f f₀
    exact odd_v_even (t := |D|/(|size m| *t)) (by positivity) (c (w := (A m, B m)) h.1)
        (c (w := (E m, Grid.D m)) h.2.2) p ((l.2.1.weaken (by decide : 1 ≤ 3)).changeInt d) f f₀
  obtain ⟨d, e, f⟩ := select_sign hg h
  have w := triple8 hg ho (by omega) a b
  have q := align_test (p := tone ((m + 2) / 2) 1 s.j.val)
    (q := tone ((m + 2) / 2) (u.i.val + 1) u.j.rev.val) d e f l w
  have k := decode _ _ _ _ y odd q
  exact ⟨k.1, odd, k.2⟩

end Fault.Arithmetic.Slice

/- The two possible vertical sectors have incompatible absolute current scales at a fixed conductance. -/
namespace Fault.Grid
open Region

variable {m : ℕ} {e f : Edge m} {s u : Site m} {c d t : ℝ}

theorem meter_gap {p : Port (Node m)} (hc : Valid c) (l : selfR f ≤ 3 / 4)
    (w : 2 * |flow p f| < |flow p e|) : meter e c p ≠ meter f c p := by
  intro u
  let x := 1 + (c - 1) * selfR e
  let y := 1 + (c - 1) * selfR f
  have v : 0 < y := denom_pos (self_lt f) hc.1
  have z : 0 < x := denom_pos (self_lt e) hc.1
  have d : x ≤ 4 * y := by
    have a := self_lt e
    have b := self_quarter f
    unfold x y
    rcases le_total c 1 with h|h
    · nlinarith only [h, hc.1, mul_nonneg (sub_nonneg.mpr h) a.1,
        mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_left (a.2.le.trans
      (show 1 ≤ 4 * selfR f by linarith only [b])) (sub_nonneg.mpr h)]
  have r : (1 - c) / x * flow p e^2 = (1 - c) / y * flow p f^2 := add_left_cancel u
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff z.ne' v.ne', mul_assoc,
    mul_assoc (1 - c)] at r
  have a : flow p e^2 * y = flow p f^2 * x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hc.2.symm)
    linarith only [r]
  have b : 4 * flow p f^2 < flow p e^2 := by
    have q := pow_lt_pow_left₀ w (by positivity) (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, sq_abs, sq_abs] at q
    norm_num at q
    exact q
  linarith only [a, mul_lt_mul_of_pos_right b v, mul_le_mul_of_nonneg_left d (sq_nonneg (flow p f))]

theorem known_vertical_large (ho : m % 2 = 1) (hn : 150 ≤ m + 2) (ht : 0 < t) (hs : s ≠ home m)
    (h : MatchShift (locate west s) (locate east u) t) (hc : Valid c) :
    meter (locate west s) c (sides m west) ≠ meter (locate east u) c (sides m west) := by
  obtain ⟨a, b, _⟩ := Panel.vertical_two ho hn ht hs h
  obtain ⟨g, hg⟩ := green_exists m
  have p : Half m (m / 2) := ⟨by omega, by omega⟩
  have v := Square.Beam.upper_bottom hg p hn u
  have x := Panel.first_floor hg hn s a (by omega)
  have y : (150 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn
  apply meter_gap hc (east_bypass u)
  change 2 * magnitude (locate east u) west < magnitude (locate west s) west
  rw [locate, locate, hg.west_v, hg.west_v]
  change 2 * bottom g u.i u.j < top g s.i s.j
  linarith only [x, v, mul_le_mul_of_nonneg_right y (hg.bottom_pos u.i u.j).le]

theorem vertical_index (ho : m % 2 = 1) (hn : 150 ≤ m + 2) (ht : 0 < t) (hs : s ≠ home m)
    (h : MatchShift (locate west s) (locate east u) t) :
    s.i.val = 0 ∧ s.j.val = ((m + 2) / 2) % 2 + 4 ∧ (u.i.val + 1) % 2 = 1 ∧ u.j.rev.val % 8 = s.j.val ∧
       u.i.val + 2 < u.j.val := by
  obtain ⟨a, b, c⟩ := Panel.vertical_two ho hn ht hs h
  obtain ⟨g, hg⟩ := green_exists m
  obtain ⟨x, y, z⟩ := Arithmetic.Slice.read_index hg (by omega) (by omega) a b c ht h
  exact ⟨a, x, y, z, c⟩

end Fault.Grid
