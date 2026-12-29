import GridFault.Regions

/-!
# Middle lines, shared records and multiplicity on even grids
-/

noncomputable section

namespace Fault.Grid
open Region

variable {m : ℕ}

def displaced (m) := (E m, D m)
def extra (e : Edge m) := |flow (displaced m) e|

/-- The absolute AB, AC, ED currents on e equal t times those on f. -/
def MatchShift (e f : Edge m) (t : ℝ) : Prop :=
  magnitude e north = t * magnitude f north ∧
  magnitude e west = t * magnitude f west ∧
  extra e = t * extra f

theorem MatchShift.reverse {e f : Edge m} {t} (ht : 0 < t) (hm : MatchShift e f t) :
    MatchShift f e t⁻¹ := by
  obtain ⟨a, b, c⟩ := hm
  simp only [MatchShift, a, b, c, inv_mul_cancel_left₀ ht.ne', and_self]

variable {g : Field m (m + 1)}

theorem Green.side_zero (hg : Green g) (i j) :
    |side g i j| = 0 ↔ j.rev = j := by
  rw [abs_eq_zero, side, sub_eq_zero]
  refine ⟨?_, fun h => by rw [h]⟩
  intro he
  rcases lt_trichotomy j j.rev with hl | hl | hl
  · exact ((hg.decreases i hl).ne he.symm).elim
  · exact hl.symm
  · exact ((hg.decreases i hl).ne he).elim

theorem Green.north_h (hg : Green g) (i j) :
    magnitude (.inl (i, j)) north = top g i j := by
  rw [magnitude, sides, hg.AB, abs_of_pos (hg.top_pos ..)]

theorem Green.west_h (hg : Green g) (i j) :
    magnitude (.inl (i, j)) west = |side g i j| := by
  rw [magnitude, sides, hg.AC]

theorem Green.north_v (hg : Green g) (i j) :
    magnitude (.inr (i, j)) north = |side g i j| := by
  rw [magnitude, sides, flow_transpose]
  exact hg.west_h i j

theorem Green.west_v (hg : Green g) (i j) :
    magnitude (.inr (i, j)) west = top g i j := by
  rw [magnitude, sides, flow_transpose]
  exact hg.north_h i j

theorem Green.mid_h (hg : Green g) {j : Axis m} (hj : j.rev = j) (i) :
    extra (.inl (i, j)) = top g i j * (1 - displacement g j i) := by
  have h : 0 < top g i j * (1 - displacement g j i) :=
    mul_pos (hg.top_pos _ _) (sub_pos.mpr (hg.displacement_range hj i).2)
  unfold extra displaced
  rw [hg.ED, hj]
  have eq : top g i j * (1 - displacement g j i) =
      g i j + g i.rev j - strike g i j := by
    rw [displacement, mul_sub, mul_one, mul_div_cancel₀ _ (hg.top_pos _ _).ne']
    rfl
  rw [← eq, abs_of_pos h]

theorem Green.mid_v (hg : Green g) {j : Axis m} (hj : j.rev = j) (i) :
    extra (.inr (i, j)) = top g i j * (1 + displacement g j i) := by
  have h : 0 < top g i j * (1 + displacement g j i) :=
    mul_pos (hg.top_pos _ _) (add_pos zero_lt_one (hg.displacement_range hj i).1)
  unfold extra displaced
  rw [hg.EDv, hj, ← neg_eq_iff_eq_neg.mpr (hg.center_eq hj i), sub_neg_eq_add]
  have eq : top g i j * (1 + displacement g j i) =
      g i j + g i.rev j + strike g i j := by
    rw [displacement, mul_add, mul_one, mul_div_cancel₀ _ (hg.top_pos _ _).ne']
    rfl
  rw [← eq, abs_of_pos h]

/-- All central row and column edges are identified by AB, AC, ED, even
against competitors elsewhere. -/
theorem axis_unique {e f : Edge m} {t : ℝ} (ht : 0 < t)
    (h : MatchShift e f t) (he : ¬ offAxis e) : e = f := by
  obtain ⟨g, hg⟩ := green_exists m
  obtain ⟨a, b, c⟩ := h
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;>
    have hj : j.rev = j := (not_not.mp (show ¬j ≠ j.rev from he)).symm
  · rw [hg.west_h, (hg.side_zero i j).mpr hj] at b
    have z := (mul_eq_zero.mp b.symm).resolve_left ht.ne'
    rcases f with ⟨k, l⟩ | ⟨k, l⟩
    · rw [hg.west_h, hg.side_zero] at z
      obtain rfl := mid_unique hj z
      rw [hg.north_h, hg.north_h] at a
      rw [hg.mid_h hj, hg.mid_h hj, ← mul_assoc, ← a] at c
      have eq := hg.displacement_inj hj (sub_right_inj.mp (mul_left_cancel₀ (hg.top_pos _ _).ne' c))
      rw [eq]
    · rw [hg.west_v] at z
      exact ((hg.top_pos k l).ne' z).elim
  · rw [hg.north_v, (hg.side_zero i j).mpr hj] at a
    have z := (mul_eq_zero.mp a.symm).resolve_left ht.ne'
    rcases f with ⟨k, l⟩ | ⟨k, l⟩
    · rw [hg.north_h] at z
      exact ((hg.top_pos k l).ne' z).elim
    · rw [hg.north_v, hg.side_zero] at z
      obtain rfl := mid_unique hj z
      rw [hg.west_v, hg.west_v] at b
      rw [hg.mid_v hj, hg.mid_v hj, ← mul_assoc, ← b] at c
      have eq := hg.displacement_inj hj (add_left_cancel (mul_left_cancel₀ (hg.top_pos _ _).ne' c))
      rw [eq]

/-- Four sides and the displaced pair ED. -/
def five (m : ℕ) : Option Region → Port (Node m)
  | none => displaced m
  | some p => sides m p

theorem five_all (m) : Identifies (link m) (five m) := by
  apply (diagnosis_iff _ _ (robust m) _ (fun p => unit_spec (five m p))).mpr
  have vis (e : Edge m) : ∃ p, flow (five m p) e ≠ 0 := by
    obtain ⟨p, hp⟩ := four_visible e
    exact ⟨some p, hp⟩
  refine ⟨vis, ?_⟩
  intro e f k hk h
  obtain ⟨t, ht, hs⟩ := absolute_factor hk h (vis f)
  have eq : MatchShift e f t := ⟨hs (some north), hs (some west), hs none⟩
  by_cases a : offAxis e
  · by_cases b : offAxis f
    · exact four_off_axis a b ht (fun p => hs (some p))
    · exact (axis_unique (inv_pos.mpr ht) (eq.reverse ht) b).symm
  · exact axis_unique ht eq a

theorem shift_iff (ho : (m + 2) % 2 ≠ 0) (e f : Edge m) (t : ℝ) :
    MatchShift e f t ↔ ∀ i, |current m e i| = t * |current m f i| := by
  simp only [MatchShift, magnitude, sides, extra, displaced, flow_test]
  constructor
  · rintro ⟨a, b, c⟩ i
    unfold tests triple
    rw [if_neg ho]
    split_ifs <;> assumption
  · intro h
    refine ⟨h 0, h 1, ?_⟩
    specialize h 2
    unfold tests at h
    rw [if_neg ho] at h
    exact h

theorem odd_reduction (ho : (m + 2) % 2 ≠ 0) :
    Claim m ↔ ∀ (e f : Edge m) (t : ℝ), offAxis e → offAxis f → 0 < t →
      MatchShift e f t → e = f := by
  rw [remaining]
  constructor
  · intro h e f t _ _ ht hm
    have eq := (shift_iff ho e f t).mp hm
    apply h e f (t^2) (sq_pos_of_pos ht)
    intro i
    rw [← sq_abs (current m e i), eq, mul_pow, sq_abs]
  · intro h e f k hk heq
    obtain ⟨t, ht, hs⟩ := absolute_factor hk heq (visible m f)
    have eq := (shift_iff ho e f t).mpr hs
    by_cases a : offAxis e
    · by_cases b : offAxis f
      · exact h e f t a b ht eq
      · exact (axis_unique (inv_pos.mpr ht) (eq.reverse ht) b).symm
    · exact axis_unique ht eq a

end Fault.Grid

/- The function 'meter' gives the scalar reading for a given pair. Its
equivalence with the circuit equations is proved before it is used. -/
namespace Fault.Grid
open Region

variable {m : ℕ} {e f : Edge m} {c d : ℝ}

def meter (e : Edge m) (c : ℝ) (p : Port (Node m)) :=
  healthyR p + gain (selfR e) c * (flow p e)^2

theorem meter_iff {p : Port (Node m)} {r : ℝ} (hc : 0 ≤ c) :
    Reads (link m) (changed e c) p r ↔ meter e c p = r := by
  have hr : Reads (link m) (changed e c) p (meter e c p) :=
    response _ (robust m) hc (unit_spec p) (unit_spec _)
  exact ⟨unique_read _ _ hr, fun h => h ▸ hr⟩

theorem self_lt (e : Edge m) : 0 ≤ selfR e ∧ selfR e < 1 :=
  self_bound _ (robust m) e _ (unit_spec _)

theorem meter_zero (hc : Valid c) (p : Port (Node m)) :
    meter e c p = healthyR p ↔ flow p e = 0 := by
  simp [meter, gain_ne (self_lt e) hc]

theorem detects_axis (e : Edge m) (hc : Valid c) :
    (meter e c (sides m north) = healthyR (sides m north) ∨
     meter e c (sides m west) = healthyR (sides m west)) ↔ ¬ offAxis e := by
  obtain ⟨g, hg⟩ := green_exists m
  rw [meter_zero hc, meter_zero hc, ← abs_eq_zero (a := flow _ e),
    ← abs_eq_zero (a := flow (sides m west) e)]
  change magnitude e north = 0 ∨ magnitude e west = 0 ↔ _
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · simp [hg.north_h, hg.west_h, (hg.top_pos _ _).ne', hg.side_zero, offAxis, eq_comm]
  · simp [hg.north_v, hg.west_v, (hg.top_pos _ _).ne', hg.side_zero, offAxis, eq_comm]

theorem first_visible (e : Edge m) :
    ∃ p : Port (Node m), (p = sides m north ∨ p = sides m west) ∧ flow p e ≠ 0 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · exact ⟨_, .inl rfl, (horizontal_positive (unit_spec (A m, B m)) i j).ne'⟩
  · refine ⟨_, .inr rfl, ?_⟩
    rw [flow_transpose]
    exact (horizontal_positive (unit_spec (A m, B m)) i j).ne'

theorem shared_factor (hc : Valid c) (hd : Valid d)
    (h : meter e c (sides m north) = meter f d (sides m north))
    (g : meter e c (sides m west) = meter f d (sides m west)) :
    ∃ t : ℝ, 0 < t ∧ (e = f → c = d) ∧ ∀ p, meter e c p = meter f d p →
      |flow p e| = t * |flow p f| := by
  let J := {p : Port (Node m) // meter e c p = meter f d p}
  let a := gain (selfR e) c
  let b := gain (selfR f) d
  have ha : a ≠ 0 := gain_ne (self_lt e) hc
  have hb : b ≠ 0 := gain_ne (self_lt f) hd
  have eq (p : J) : a * (flow p.val e)^2 = b * (flow p.val f)^2 := add_left_cancel p.property
  have scale (p : J) : (flow p.val e)^2 = b / a * (flow p.val f)^2 := by
    rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm, eq]
  obtain ⟨p, hp, hpf⟩ := first_visible f
  let r : J := ⟨p, by rcases hp with rfl | rfl <;> assumption⟩
  have pos : 0 < b / a := by
    have hpos := sq_nonneg (flow r.val e)
    rw [scale] at hpos
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hpos (sq_pos_of_ne_zero hpf))
      (div_ne_zero hb ha).symm
  obtain ⟨t, ht, hs⟩ := absolute_factor pos scale ⟨r, hpf⟩
  refine ⟨t, ht, ?_, fun p he => hs ⟨p, he⟩⟩
  rintro rfl
  exact gain_injective (self_lt e) hc.1 hd.1 (mul_right_cancel₀ (pow_ne_zero 2 hpf) (eq r))

end Fault.Grid

namespace Fault.Grid.Risk
open Region
variable {m : ℕ} {s u : Site m} {e f g : Edge m}

def agrees (e f : Edge m) := ∃ t, 0 < t ∧ Match3 e f t

theorem flip (h : agrees e f) : agrees f e := by
  obtain ⟨t, ht, x, y, z⟩ := h
  refine ⟨_, inv_pos.mpr ht, ?_⟩
  simp only [Match3, x, y, z, inv_mul_cancel_left₀ ht.ne', and_self]

theorem chain (h : agrees e f) (k : agrees f g) : agrees e g := by
  obtain ⟨t, ht, x, y, z⟩ := h
  obtain ⟨w, hw, a, b, c⟩ := k
  refine ⟨_, mul_pos ht hw, ?_⟩
  simp only [Match3, x, y, z, a, b, c, mul_assoc, and_self]

theorem opposite (h : agrees (locate r s) (locate z u)) (n : locate r s ≠ locate z u) :
    r = south ↔ z ≠ south := by
  obtain ⟨t, ht, x⟩ := h
  rcases region_pair ht x with ⟨rfl, rfl⟩ | ⟨hne, q⟩
  · exact (n rfl).elim
  rcases q with rfl|rfl <;> simp [hne, Ne.symm hne]

theorem unique_partner (ev : (m + 2) % 2 = 0) (x : agrees e g) (y : agrees f g)
    (u : e ≠ g) (v : f ≠ g) : e = f := by
  obtain ⟨a, s, rfl⟩ := every_region (even_off ev e)
  obtain ⟨b, p, rfl⟩ := every_region (even_off ev f)
  obtain ⟨c, q, rfl⟩ := every_region (even_off ev g)
  by_contra bad
  have r := opposite x u
  have l := opposite y v
  have h := opposite (chain x (flip y)) bad
  tauto

end Fault.Grid.Risk

/- Translate the physical meter record into signed sector cases, preserving the common gain. -/
namespace Fault.Grid
open Region

variable {m : ℕ} {e f : Edge m} {s u : Site m} {c d t : ℝ}

theorem shared_record {y : Fin 3 → ℝ} (hc : Valid c) (hd : Valid d)
    (a : Observes (link m) (tests m) e c y) (b : Observes (link m) (tests m) f d y) :
    ∃ t : ℝ, 0 < t ∧ (e = f → c = d) ∧
      meter e c (sides m west) = meter f d (sides m west) ∧
      (if m % 2 = 1 then MatchShift e f t else Match3 e f t) := by
  have z (i : Fin 3) : meter e c (tests m i) = meter f d (tests m i) :=
    ((meter_iff hc.1).mp (a i)).trans ((meter_iff hd.1).mp (b i)).symm
  have r : meter e c (sides m north) = meter f d (sides m north) := z 0
  have s : meter e c (sides m west) = meter f d (sides m west) := z 1
  obtain ⟨t, ht, k, h⟩ := shared_factor hc hd r s
  have p := h _ (z 2)
  refine ⟨t, ht, k, s, ?_⟩
  split
  next q =>
    refine ⟨h _ r, h _ s, ?_⟩
    simpa [tests, triple, extra, displaced, show m % 2 ≠ 0 by omega] using p
  next q =>
    refine ⟨h _ r, h _ s, ?_⟩
    simpa [tests, triple, magnitude, sides, show m % 2 = 0 by omega] using p

end Fault.Grid

namespace Fault.Grid.Sieve
open Risk

variable {m : ℕ} {e f g : Edge m} {c b a : ℝ} {y : Fin 3 → ℝ}
/-- On an arbitrary even side, one observed record has at most two explanations,
including both location and conductance. -/
theorem at_most_two (ev : (m + 2) % 2 = 0) (hc : Valid c) (hb : Valid b) (ha : Valid a)
    (x : Observes (link m) (tests m) e c y)
    (w : Observes (link m) (tests m) f b y)
    (z : Observes (link m) (tests m) g a y) :
    (e = f ∧ c = b) ∨ (e = g ∧ c = a) ∨ (f = g ∧ b = a) := by
  obtain ⟨t, ht, same, _, r⟩ := shared_record hc ha x z
  obtain ⟨l, hl, eq, _, p⟩ := shared_record hb ha w z
  rw [if_neg (show ¬m % 2 = 1 by omega)] at r p
  by_cases u : e = g
  · exact .inr (.inl ⟨u, same u⟩)
  by_cases v : f = g
  · exact .inr (.inr ⟨v, eq v⟩)
  have k := unique_partner ev (e := e) (f := f) (g := g) ⟨t, ht, r⟩ ⟨l, hl, p⟩ u v
  exact .inl ⟨k, (shared_record hc hb x w).choose_spec.2.1 k⟩

end Fault.Grid.Sieve
