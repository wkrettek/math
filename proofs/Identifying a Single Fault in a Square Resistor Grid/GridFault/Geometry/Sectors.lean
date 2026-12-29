import GridFault.Geometry.Edge
import GridFault.Ratios

/-!
# Ordered sectors for odd grids
-/

noncomputable section

/- Two sectors are separated for every odd order at least five. -/
namespace Fault.Grid

variable {m k i j : ℕ} {g : Field m (m + 1)}

theorem Green.south_inject (hg : Green g) (p : Half m k) :
    Slope.Injects m k (horRatio g)
      (Slope.ratio (sample (bottomPerturb g)) (sample (side g))) := by
  let t := ix (m + 1) (k + 1)
  apply Slope.variant₁ (r := fun i => -displacement g t (ix m i)) (hg.diagram p)
    (hg.south_load p)
  · exact fun i _ => (hg.bottom_edge p.axis _).symm
  · intro i a
    exact neg_lt_neg (hg.displacement_lt p.axis (ix_lt (Nat.lt_succ_self i) a))

theorem Green.west_inject (hg : Green g) (p : Half m k) :
    Slope.Injects m k (Slope.first (horRatio g) (diagRatio g))
      (fun i j => -Slope.ratio (sample (leftPerturb g)) (sample (side g)) i j) := by
  let t := ix (m + 1) (k + 1)
  apply Slope.variant₂ (r := fun i => 1 + displacement g t (ix m i)) (hg.diagram p)
    (hg.west_load p)
  · exact fun i _ => (hg.left_edge p.axis _).symm
  · intro i a
    exact add_lt_add_left (hg.displacement_lt p.axis (ix_lt (Nat.lt_succ_self i) a)) _
  · exact add_pos zero_lt_one (hg.displacement_range p.axis _).1
  · intro j b
    have h := p.order
    simp only [Slope.ratio, sample, ix_last]
    exact hg.end_order (by omega) (ix_lt (Nat.lt_succ_self j) (by omega)) (p.under b)

theorem Site.bounded (s : Site m) (p : Half m k) : s.j.val ≤ k := by
  have e := p.order
  have a := Fin.lt_def.mp s.upper
  rw [Fin.val_rev] at a
  omega

theorem Site.same {s u : Site m} {R Q : Slope.Array2}
    (inj : Slope.Injects m k R Q) (p : Half m k)
    (a : R s.i s.j = R u.i u.j) (b : Q s.i s.j = Q u.i u.j) : s = u := by
  obtain ⟨e, f⟩ := inj (Nat.le_of_lt_succ s.i.isLt) (s.bounded p)
    (Nat.le_of_lt_succ u.i.isLt) (u.bounded p) a b
  cases s
  cases u
  exact Site.mk.injEq .. |>.mpr ⟨Fin.ext e, Fin.ext f⟩

open Region

theorem Green.south_extra (hg : Green g) (p : Half m k) (s : Site m) :
    extra (locate south s) = Z g s + bottomPerturb g s.i s.j := by
  have eq : flow (displaced m) (locate south s) =
      bottom g s.i s.j + bottomPerturb g s.i s.j := by
    rw [locate, displaced, hg.ED]
    simp only [bottomPerturb, bottom, top, side, Fin.rev_rev]
    ring
  rw [extra, eq, abs_of_pos (hg.south_positive p.axis _ s.upper)]
  rfl

theorem Green.west_extra (hg : Green g) (s : Site m) :
    extra (locate west s) = leftPerturb g s.i s.j := by
  have eq : flow (displaced m) (locate west s) = leftPerturb g s.i s.j := by
    rw [locate, displaced, hg.EDv]
    unfold leftPerturb Grid.near
    ring
  rw [extra, eq, abs_of_pos (hg.left_positive ..)]

theorem south_unique (p : Half m k) {s u : Site m} {t : ℝ} (ht : 0 < t)
    (h : MatchShift (locate south s) (locate south u) t) : s = u := by
  obtain ⟨g, hg⟩ := green_exists m
  simp only [MatchShift, hg.table, pattern, hg.south_extra p] at h
  obtain ⟨a, b, c⟩ := h
  have d : bottomPerturb g s.i s.j = t * bottomPerturb g u.i u.j := by linarith
  unfold X Z at *
  apply Site.same (hg.south_inject p) p
  · simp only [horRatio, Slope.ratio, sample, ix_fin, a, b, mul_div_mul_left _ _ ht.ne']
  · simp only [Slope.ratio, sample, ix_fin, d, b, mul_div_mul_left _ _ ht.ne']

theorem west_unique (p : Half m k) {s u : Site m} {t : ℝ} (ht : 0 < t)
    (h : MatchShift (locate west s) (locate west u) t) : s = u := by
  obtain ⟨g, hg⟩ := green_exists m
  simp only [MatchShift, hg.table, pattern, hg.west_extra] at h
  obtain ⟨a, b, c⟩ := h
  have d : Z g s + Y g s = t * (Z g u + Y g u) := by linarith
  unfold X Y Z at *
  apply Site.same (hg.west_inject p) p
  · simp only [Slope.first, horRatio, diagRatio, Slope.ratio, sample, ix_fin, flipX,
      add_assoc, ← add_div, d, a, mul_div_mul_left _ _ ht.ne']
  · simp only [Slope.ratio, sample, ix_fin, c, a, mul_div_mul_left _ _ ht.ne']

end Fault.Grid

/- A finite list of possible unordered sector pairs for the odd case. -/
namespace Fault.Grid

open Region
variable {m k : ℕ}

inductive Pending : Region → Region → Prop where
  | nn : Pending north north
  | ns : Pending north south
  | ne : Pending north east
  | sw : Pending south west
  | se : Pending south east
  | we : Pending west east
  | ee : Pending east east

theorem nw_impossible {s u : Site m} {t : ℝ} (ht : 0 < t) :
    ¬ MatchShift (locate north s) (locate west u) t := by
  intro h
  obtain ⟨g, hg⟩ := green_exists m
  have a : 0 < Y g s := hg.side_pos _ s.upper
  have b : 0 < Z g s := hg.bottom_pos ..
  have c : 0 < t * Y g u := mul_pos ht (hg.side_pos _ u.upper)
  have d : 0 < t * Z g u := mul_pos ht (hg.bottom_pos ..)
  simp only [MatchShift, hg.table, pattern] at h
  linarith only [h.1, h.2.1, a, b, c, d]

theorem odd_cases (p : Half m k) {s u : Site m} {r q : Region}
    {t : ℝ} (ht : 0 < t) (h : MatchShift (locate r s) (locate q u) t) :
    locate r s = locate q u ∨ Pending r q ∨ Pending q r := by
  cases r <;> cases q
  · exact .inr (.inl .nn)
  · exact .inr (.inl .ns)
  · exact (nw_impossible ht h).elim
  · exact .inr (.inl .ne)
  · exact .inr (.inr .ns)
  · exact .inl (congrArg (locate south) (south_unique p ht h))
  · exact .inr (.inl .sw)
  · exact .inr (.inl .se)
  · exact (nw_impossible (inv_pos.mpr ht) (h.reverse ht)).elim
  · exact .inr (.inr .sw)
  · exact .inl (congrArg (locate west) (west_unique p ht h))
  · exact .inr (.inl .we)
  · exact .inr (.inr .ne)
  · exact .inr (.inr .se)
  · exact .inr (.inr .we)
  · exact .inr (.inl .ee)

theorem odd_sector_reduction (p : Half m k) :
    Claim m ↔ ∀ (r q : Region) (s u : Site m) (t : ℝ), Pending r q → 0 < t →
      MatchShift (locate r s) (locate q u) t → locate r s = locate q u := by
  have h₀ : (m + 2) % 2 ≠ 0 := by have := p.order; omega
  rw [odd_reduction h₀]
  constructor
  · intro a r q s u t _
    exact a _ _ t (locate_off ..) (locate_off ..)
  · intro a e f t he hf ht h
    obtain ⟨r, s, rfl⟩ := every_region he
    obtain ⟨q, u, rfl⟩ := every_region hf
    rcases odd_cases p ht h with eq | fwd | rev
    · exact eq
    · exact a _ _ _ _ _ fwd ht h
    · exact (a _ _ _ _ _ rev (inv_pos.mpr ht) (h.reverse ht)).symm

end Fault.Grid
