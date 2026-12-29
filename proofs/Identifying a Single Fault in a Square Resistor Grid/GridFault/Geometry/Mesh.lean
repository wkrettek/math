import GridFault.Network

/-!
# Positive oriented cells and a monotone boundary
-/

noncomputable section

/- An array of horizontal slopes and downward edge vectors. The last
row of vectors represents flux at the lower boundary. -/
namespace Fault.Slope

abbrev Array2 := ℕ → ℕ → ℝ

structure Mesh where
  s : Array2
  x : Array2
  y : Array2

def Mesh.g (M : Mesh) (i j : ℕ) (z : ℝ) : ℝ := z * M.x i j - M.y i j

/-- Horizontal edge (i,j) and downward edge (a,b) meet. -/
def Test (w h i j a b : ℕ) : Prop :=
  i < w ∧ j ≤ h ∧ (a = i ∨ a = i + 1) ∧ (b = j ∨ b + 1 = j)

def Cone (w h : ℕ) (M : Mesh) (P : ℝ → Prop) :=
  ∀ ⦃i j a b⦄, Test w h i j a b → P (M.g a b (M.s i j))

abbrev Weak (w h : ℕ) (M : Mesh) := Cone w h M (0 ≤ ·)
abbrev Strict (w h : ℕ) (M : Mesh) := Cone w h M (0 < ·)

/-- Only local relations between slopes are used. At each vertex the
projection in direction (z,−1) of the weighted outgoing vector equals
the projected incoming vector. The lower slope data are ordered. -/
structure Regular (w h : ℕ) (M : Mesh) : Prop where
  width : 0 < w
  low : ∀ i, i ≤ w → M.x i h = 1
  ordered : ∀ i, i < w → M.y i h < M.y (i + 1) h
  leftX : ∀ j, j < h → 0 < M.x 0 j
  left : ∀ j, j < h → M.g 0 j (M.s 0 (j + 1)) = 0 →
    M.g 0 (j + 1) (M.s 0 (j + 1)) ≤ 0
  rightXY : (∀ j, j ≤ h → 0 < M.x w j) ∨ (∀ j, j ≤ h → M.y w j < 0)
  corner : 0 < M.g w 0 (M.s (w - 1) 0)
  right : ∀ j, j < h → (M.g w j (M.s (w - 1) (j + 1)) = 0 ↔
      M.g w (j + 1) (M.s (w - 1) (j + 1)) = 0)
  face : ∀ i j, i < w → j < h → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      M.g i j (M.s i j) - M.g (i + 1) j (M.s i j) = b * (M.s i (j + 1) - M.s i j) ∧
      M.g i j (M.s i (j + 1)) - M.g (i + 1) j (M.s i (j + 1)) =
        a * (M.s i (j + 1) - M.s i j)
  balance : ∀ i j, i + 1 < w → j ≤ h →
    ∃ l r d : ℝ, 0 < l ∧ 0 < r ∧ 0 ≤ d ∧ (j = 0 → d = 0) ∧
      ∀ z, r * (z - M.s (i + 1) j) + M.g (i + 1) j z =
        l * (z - M.s i j) + d * M.g (i + 1) (j - 1) z

variable {w h i j : ℕ} {M : Mesh}

def Flat (M : Mesh) (i j : ℕ) : Prop :=
  M.s i (j + 1) = M.s i j ∧ M.g i j (M.s i j) = 0 ∧ M.g (i + 1) j (M.s i j) = 0

structure Local (M : Mesh) (i j : ℕ) : Prop where
  tl : 0 ≤ M.g i j (M.s i j)
  tr : 0 ≤ M.g (i + 1) j (M.s i j)
  bl : 0 ≤ M.g i j (M.s i (j + 1))
  br : 0 ≤ M.g (i + 1) j (M.s i (j + 1))

theorem box (hp : Weak w h M) (a : i < w) (b : j < h) : Local M i j := by
  constructor <;> apply hp <;> unfold Test <;> omega

theorem Mesh.le_slope {a b : ℝ} (hx : 0 < M.x i j)
    (ha : M.g i j a = 0) (hb : 0 ≤ M.g i j b) : a ≤ b := by
  apply le_of_mul_le_mul_right _ hx
  unfold Mesh.g at *
  linarith

theorem Mesh.ge_slope {a b : ℝ} (hx : M.x i j < 0)
    (ha : M.g i j a = 0) (hb : 0 ≤ M.g i j b) : b ≤ a := by
  apply le_of_mul_le_mul_right _ (neg_pos.mpr hx)
  unfold Mesh.g at *
  linarith

structure Stage (w h : ℕ) (M : Mesh) : Prop extends Regular w h M where
  weak : Weak w h M

namespace Stage

variable (F : Stage w h M)
include F

theorem cell_left (a : i < w) (b : j < h) (le : M.s i j ≤ M.s i (j + 1))
    (z : M.g i j (M.s i j) = 0 ∨ M.g i j (M.s i (j + 1)) = 0) : Flat M i j := by
  obtain ⟨u, v, hu, hv, e, k⟩ := F.face i j a b
  have L := box F.weak a b
  have eq : M.s i (j + 1) = M.s i j := by
    by_contra n
    have d := sub_pos.mpr (lt_of_le_of_ne le (Ne.symm n))
    rcases z with z | z
    · linarith only [mul_pos hv d, e, z, L.tr]
    · linarith only [mul_pos hu d, k, z, L.br]
  rw [eq, sub_self, mul_zero] at e
  rw [eq, or_self] at z
  exact ⟨eq, z, by linarith⟩

theorem cell_right (a : i < w) (b : j < h) (le : M.s i (j + 1) ≤ M.s i j)
    (z : M.g (i + 1) j (M.s i j) = 0 ∨ M.g (i + 1) j (M.s i (j + 1)) = 0) :
    Flat M i j := by
  obtain ⟨u, v, hu, hv, e, k⟩ := F.face i j a b
  have L := box F.weak a b
  have eq : M.s i (j + 1) = M.s i j := by
    by_contra n
    have d := sub_neg.mpr (lt_of_le_of_ne le n)
    rcases z with z | z
    · linarith only [mul_neg_of_pos_of_neg hv d, e, z, L.tl]
    · linarith only [mul_neg_of_pos_of_neg hu d, k, z, L.bl]
  rw [eq, sub_self, mul_zero] at e
  rw [eq, or_self] at z
  exact ⟨eq, by linarith, z⟩

theorem tl (a : i < w) (b : j < h) (hx : 0 < M.x i j)
    (z : M.g i j (M.s i j) = 0) : Flat M i j :=
  F.cell_left a b (Mesh.le_slope hx z (box F.weak a b).bl) (.inl z)

theorem bl (a : i < w) (b : j < h) (hx : M.x i j < 0)
    (z : M.g i j (M.s i (j + 1)) = 0) : Flat M i j :=
  F.cell_left a b (Mesh.ge_slope hx z (box F.weak a b).tl) (.inr z)

theorem tr (a : i < w) (b : j < h) (hx : M.x (i + 1) j < 0)
    (z : M.g (i + 1) j (M.s i j) = 0) : Flat M i j :=
  F.cell_right a b (Mesh.ge_slope hx z (box F.weak a b).br) (.inl z)

theorem br (a : i < w) (b : j < h) (hx : 0 < M.x (i + 1) j)
    (z : M.g (i + 1) j (M.s i (j + 1)) = 0) : Flat M i j :=
  F.cell_right a b (Mesh.le_slope hx z (box F.weak a b).tr) (.inr z)
end Stage

end Fault.Slope

/- Piecewise affine graphs with increasing abscissas and a final ray. -/
namespace Fault.Slope

structure Graph where
  x : ℕ → ℝ
  y : ℕ → ℝ
  s : ℕ → ℝ

def line (a b s z : ℝ) : ℝ := b + s * (z - a)

theorem line_left (a b s : ℝ) : line a b s a = b := by simp [line]

theorem line_move (a b s t z : ℝ) :
    line a b s z = line a b s t + s * (z - t) := by unfold line; ring

/-- Strict comparison at both endpoints extends to the closed interval. -/
theorem compare_lines {a b s u v r l h z : ℝ} (lo : l ≤ z) (hi : z ≤ h)
    (L : line a b s l < line u v r l) (H : line a b s h < line u v r h) :
    line a b s z < line u v r z := by
  rcases le_total s r with p | p
  · rw [line_move _ _ _ l, line_move u v _ l]
    exact add_lt_add_of_lt_of_le L (mul_le_mul_of_nonneg_right p (sub_nonneg.mpr lo))
  · rw [line_move _ _ _ h, line_move u v _ h]
    exact add_lt_add_of_lt_of_le H (mul_le_mul_of_nonpos_right p (sub_nonpos.mpr hi))

namespace Graph

variable {w i j : ℕ} {A : Graph} {z : ℝ}

def eval (P : Graph) (i : ℕ) := line (P.x i) (P.y i) (P.s i)
def flip (P : Graph) : Graph := ⟨P.x, fun i => -P.y i, fun i => -P.s i⟩

@[simp] theorem flip_eval : A.flip.eval i z = -A.eval i z := by simp [flip, eval, line, add_comm]

structure Row (w : ℕ) (P : Graph) : Prop where
  inc : ∀ i, i < w → P.x i < P.x (i + 1)
  step : ∀ i, i < w → P.eval i (P.x (i + 1)) = P.y (i + 1)

/-- Use the segment just before a vertex when there is a choice. -/
structure Meets (w : ℕ) (P : Graph) (i : ℕ) (z : ℝ) : Prop where
  bound : i ≤ w
  lower : P.x i ≤ z
  strict : 0 < i → P.x i < z
  upper : i < w → z ≤ P.x (i + 1)

@[simp] theorem start (P : Graph) (i) : P.eval i (P.x i) = P.y i := line_left ..

theorem Row.flip (a : Row w A) : Row w A.flip := by
  refine ⟨a.inc, fun j h => ?_⟩
  rw [flip_eval, show A.flip.x (j + 1) = A.x (j + 1) from rfl, a.step _ h]
  rfl

theorem Row.rise (a : Row w A) (h : i < j) (hj : j ≤ w) : A.x i < A.x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | h'
    · exact a.inc _ hj
    exact (ih h' (by omega)).trans (a.inc _ hj)

theorem Row.weak (a : Row w A) (h : i ≤ j) (hj : j ≤ w) : A.x i ≤ A.x j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (a.rise h hj).le

theorem Row.contains (a : Row w A) (b : i ≤ w) :
    ∃ j, Meets w A j (A.x i) ∧ A.eval j (A.x i) = A.y i := by
  cases i with
  | zero =>
    exact ⟨0, ⟨b, le_rfl, fun h => (Nat.lt_irrefl 0 h).elim, fun h => (a.inc _ h).le⟩, start ..⟩
  | succ i =>
    exact ⟨i, ⟨by omega, (a.inc i b).le, fun _ => a.inc i b, fun _ => le_rfl⟩, a.step i b⟩

theorem Row.cross (a : Row w A) (h : A.x 0 ≤ z) : ∃ i, Meets w A i z := by
  rcases h.eq_or_lt with rfl | h
  · obtain ⟨i, b, _⟩ := a.contains (Nat.zero_le w)
    exact ⟨i, b⟩
  suffices ∀ k, k ≤ w → A.x k < z → ∃ i, Meets w A i z from this 0 (by omega) h
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self =>
    intro hz
    exact ⟨_, le_rfl, hz.le, fun _ => hz, fun e => (lt_irrefl _ e).elim⟩
  | of_succ k hk ih =>
    intro hz
    rcases le_or_gt z (A.x (k + 1)) with q | q
    · exact ⟨k, hk.le, hz.le, fun _ => hz, fun _ => q⟩
    exact ih q

end Graph

end Fault.Slope

/- Two successive rows. The last rays have a common slope. -/
namespace Fault.Slope

open Graph

variable {w i j k : ℕ} {A B : Graph} {z : ℝ}

structure Band (w : ℕ) (A B : Graph) : Prop where
  top : Row w A
  bot : Row w B
  last : A.s w = B.s w
  gaps : ∀ i k, i ≤ w → k ≤ w → (k = i ∨ k = i + 1) →
    B.y k - A.y k < A.s i * (B.x k - A.x k) ∧
    B.y k - A.y k < B.s i * (B.x k - A.x k)

def rise (A B : Graph) (k : ℕ) := (B.y k - A.y k) / (B.x k - A.x k)
def height (A B : Graph) (k : ℕ) := line (A.x k) (A.y k) (rise A B k)

namespace Band

variable (F : Band w A B)
include F

theorem reverse : Band w B.flip A.flip := by
  refine ⟨F.bot.flip, F.top.flip, congrArg Neg.neg F.last.symm, ?_⟩
  intro i k a b h
  obtain ⟨p, q⟩ := F.gaps i k a b h
  simp only [Graph.flip]
  constructor <;> linarith

theorem above (a : i ≤ w) (b : k ≤ w) (h : k = i ∨ k = i + 1) :
    B.y k < A.eval i (B.x k) := by
  have e : A.eval i (A.x k) = A.y k := by
    rcases h with rfl | rfl
    · exact start ..
    exact F.top.step _ b
  have eq := (F.gaps i k a b h).1
  unfold Graph.eval at *
  rw [line_move _ _ _ (A.x k), e]
  linarith

theorem same (a : Meets w A i z) (b : Meets w B i z) : B.eval i z < A.eval i z := by
  have l := F.above a.bound a.bound (Or.inl rfl)
  rcases a.bound.eq_or_lt with rfl | hj
  · unfold Graph.eval at *
    rw [line_move (A.x i) _ _ (B.x i), F.last]
    rw [F.last] at l
    exact add_lt_add_right l (B.s i * (z - B.x i))
  have r := F.above a.bound hj (Or.inr rfl)
  exact compare_lines (a := B.x i) (b := B.y i) (s := B.s i)
    (u := A.x i) (v := A.y i) (r := A.s i) b.lower (b.upper hj)
    (by rw [line_left]; exact l) (by exact (F.bot.step i hj).trans_lt r)

theorem bounds (a : i ≤ w) (b : k ≤ w) (h : k = i ∨ k = i + 1)
    (q : A.x k < B.x k) : rise A B k < A.s i ∧ rise A B k < B.s i := by
  obtain ⟨u, v⟩ := F.gaps i k a b h
  exact ⟨(div_lt_iff₀ (sub_pos.mpr q)).mpr u, (div_lt_iff₀ (sub_pos.mpr q)).mpr v⟩

omit F in
theorem bottom (q : A.x k < B.x k) : height A B k (B.x k) = B.y k := by
  rw [height, line, rise, div_mul_cancel₀ _ (sub_pos.mpr q).ne']
  ring

theorem next (a : k < w) (l : A.x k < z) (r : z ≤ B.x k)
    (q : A.x (k + 1) < B.x (k + 1)) : height A B k z < height A B (k + 1) z := by
  obtain ⟨u, v⟩ := F.bounds a.le a (.inr rfl) q
  have top₁ : height A B k (A.x k) < height A B (k + 1) (A.x k) := by
    have s := mul_lt_mul_of_pos_right u (sub_pos.mpr (F.top.inc k a))
    have e := F.top.step k a
    unfold Graph.eval line at e
    rw [height, line_left, height, line]
    linarith
  have bot₁ : height A B k (B.x k) < height A B (k + 1) (B.x k) := by
    have s := mul_lt_mul_of_pos_right v (sub_pos.mpr (F.bot.inc k a))
    have e := F.bot.step k a
    unfold Graph.eval line at e
    rw [bottom (l.trans_le r)]
    have e' := bottom q
    unfold height at *
    rw [line_move _ _ _ (B.x (k + 1)), e']
    linarith
  exact compare_lines l.le r top₁ bot₁

/-- Between crossing horizontal segments, interpolate on the verticals
straddling z. Their heights are strictly ordered. -/
theorem earlier (a : Meets w A i z) (b : Meets w B j z) (p : j < i) :
    B.eval j z < A.eval i z := by
  have bw := p.trans_le a.bound
  have l (k) (h : j < k) (u : k ≤ i) : A.x k < z :=
    (F.top.weak u a.bound).trans_lt (a.strict (by omega))
  have r (k) (h : j < k) (u : k ≤ i) : z ≤ B.x k :=
    (b.upper bw).trans (F.bot.weak h (u.trans a.bound))
  have q (k) (h : j < k) (u : k ≤ i) := (l k h u).trans_le (r k h u)
  have t : height A B i z < A.eval i z := by
    have lt := (F.bounds a.bound a.bound (.inl rfl) (q i p le_rfl)).1
    exact add_lt_add_left (mul_lt_mul_of_pos_right lt (sub_pos.mpr (l _ p le_rfl))) (A.y i)
  have s : B.eval j z ≤ height A B (j + 1) z := by
    have qr := q (j + 1) (by omega) p
    have lt := (F.bounds bw.le bw (.inr rfl) qr).2
    have eq := bottom qr
    have u := F.bot.step _ bw
    unfold Graph.eval height at *
    rw [line_move _ _ _ (B.x (j + 1)), u, line_move (A.x (j + 1)) _ _ (B.x (j + 1)), eq]
    exact add_le_add_left (mul_le_mul_of_nonpos_right lt.le (sub_nonpos.mpr (b.upper bw))) _
  have g (k) (h : j < k) (u : k ≤ i) : B.eval j z ≤ height A B k z := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | h'
      · exact s
      have iw := a.bound
      exact (ih h' (by omega)).trans (F.next (by omega) (l k h' (by omega))
        (r k h' (by omega)) (q _ h u)).le
  exact (g _ p le_rfl).trans_lt t

theorem lower (a : Meets w A i z) (b : Meets w B j z) : B.eval j z < A.eval i z := by
  rcases lt_trichotomy j i with p | rfl | p
  · exact F.earlier a b p
  · exact F.same a b
  have u := F.reverse.earlier (i := j) (j := i) (z := z)
      ⟨b.bound, b.lower, b.strict, b.upper⟩ ⟨a.bound, a.lower, a.strict, a.upper⟩ p
  simpa using u

end Band

end Fault.Slope

/- Local slope inequalities imply distinct images of all grid vertices. -/
namespace Fault.Slope

open Graph

def dx (X : Array2) (i j : ℕ) := X (i + 1) j - X i j
def dy (X : Array2) (i j : ℕ) := X i (j + 1) - X i j

def chart (h : ℕ) (X Y : Array2) (r : ℕ → ℝ) : Mesh where
  s i j := dx Y i j / dx X i j
  x i j := if j < h then dy X i j else 1
  y i j := if j < h then dy Y i j else r i

variable {w h i j : ℕ} {X Y : Array2} {r : ℕ → ℝ}

def East (w h : ℕ) (X : Array2) := ∀ i j, i < w → j ≤ h → 0 < dx X i j

def track (w : ℕ) (X Y : Array2) (s : ℝ) (j : ℕ) : Graph where
  x i := X i j
  y i := Y i j
  s i := if i < w then dx Y i j / dx X i j else s

theorem row (a : East w h X) (b : j ≤ h) (s) : Row w (track w X Y s j) := by
  refine ⟨fun i hi => sub_pos.mp (a i j hi b), ?_⟩
  intro i hi
  simp only [track, Graph.eval, line, if_pos hi]
  rw [← dx, div_mul_cancel₀ _ (a i j hi b).ne', dx, add_sub_cancel]

theorem tail_slope (q : Regular w h (chart h X Y r)) :
    ∃ s, ∀ j, j < h → dy Y w j < s * dy X w j := by
  rcases q.rightXY with a | a
  · have pos (j) (b : j < h) : 0 < dy X w j := by simpa [chart, b] using a j b.le
    have bd (k) (hk : k ≤ h) : ∃ s, ∀ j, j < k → dy Y w j < s * dy X w j := by
      induction k with
      | zero => exact ⟨0, by intros; omega⟩
      | succ k ih =>
        obtain ⟨s, hs⟩ := ih (by omega)
        refine ⟨max s (dy Y w k / dy X w k + 1), ?_⟩
        intro j hj
        apply (div_lt_iff₀ (pos j (by omega))).mp
        rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | l
        · exact lt_max_of_lt_right (lt_add_one _)
        exact lt_max_of_lt_left ((div_lt_iff₀ (pos j (by omega))).mpr (hs _ l))
    exact bd h le_rfl
  exact ⟨0, fun j b => by simpa [chart, b] using a j b.le⟩

theorem band (a : East w h X) (g : Strict w h (chart h X Y r))
    {s : ℝ} (t : ∀ j, j < h → dy Y w j < s * dy X w j) (b : j < h) :
    Band w (track w X Y s j) (track w X Y s (j + 1)) := by
  refine ⟨row a b.le s, row a b s, by simp [track], ?_⟩
  intro i k hi hk e
  rcases hi.eq_or_lt with rfl | l
  · have eq : k = i := by omega
    subst k
    simpa [track, dy] using t j b
  have p : 0 < (chart h X Y r).g k j ((chart h X Y r).s i j) :=
    g (by unfold Test; omega)
  have q : 0 < (chart h X Y r).g k j ((chart h X Y r).s i (j + 1)) :=
    g (by unfold Test; omega)
  simp only [Mesh.g, chart, if_pos b] at p q
  simp only [track, if_pos l]
  exact ⟨sub_pos.mp p, sub_pos.mp q⟩

def Injects (w h : ℕ) (X Y : Array2) : Prop :=
  ∀ ⦃i j k l⦄, i ≤ w → j ≤ h → k ≤ w → l ≤ h →
    X i j = X k l → Y i j = Y k l → i = k ∧ j = l

theorem injects (a : East w h X) (g : Strict w h (chart h X Y r))
    (q : Regular w h (chart h X Y r)) : Injects w h X Y := by
  obtain ⟨s, hs⟩ := tail_slope q
  let T := track w X Y s
  have b (j) (hj : j < h) : Band w (T j) (T (j + 1)) := band a g hs hj
  have less (j) (hj : j < h) : (T j).x 0 < (T (j + 1)).x 0 := by
    have e := q.leftX j hj
    simp only [chart, if_pos hj, dy, sub_pos] at e
    exact e
  have chain {j l i k z} (jl : j < l) (lh : l ≤ h) (m : Meets w (T j) i z)
      (n : Meets w (T l) k z) : (T l).eval k z < (T j).eval i z := by
    induction l generalizing k with
    | zero => omega
    | succ l ih =>
      rcases eq_or_lt_of_le (show j ≤ l by omega) with rfl | lt
      · exact (b _ lh).lower m n
      have lo := (less l lh).trans_le
        (((row (Y := Y) a lh s).weak (Nat.zero_le k) n.bound).trans n.lower)
      obtain ⟨u, hu⟩ := (row (Y := Y) a (by omega : l ≤ h) s).cross lo.le
      exact ((b l lh).lower hu n).trans (ih lt (by omega) hu)
  intro i j k l iw jh kw lh ex ey
  have equal : j = l := by
    obtain ⟨v, hv, ev⟩ := (row (Y := Y) a jh s).contains iw
    obtain ⟨u, hu, eu⟩ := (row (Y := Y) a lh s).contains kw
    change Meets w (T j) v (X i j) at hv
    change (T j).eval v (X i j) = Y i j at ev
    rw [ex] at hv ev
    rw [ey] at ev
    rcases lt_trichotomy j l with d | d | d
    · exact (ne_of_lt (chain d lh hv hu) (eu.trans ev.symm)).elim
    · exact d
    · exact (ne_of_lt (chain d jh hu hv) (ev.trans eu.symm)).elim
  subst l
  have R := row (Y := Y) a jh s
  rcases lt_trichotomy i k with d | d | d
  · exact ((R.rise d kw).ne ex).elim
  · exact ⟨d, rfl⟩
  · exact ((R.rise d iw).ne ex.symm).elim

end Fault.Slope

/- The local equations on a weighted rectangle. The bottom flux is
recorded in the additional row of weights. -/
namespace Fault.Slope

/-- Weighted sum of neighbor minus present values, with specified bottom flux. -/
def net (w h : ℕ) (W Z : Array2) (r : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (if i < w then W (i + 1) j * dx Z i j else 0) -
  (if i = 0 then 0 else W (i - 1) j * dx Z (i - 1) j) +
  W i (j + 1) * (if j < h then dy Z i j else r i) -
  (if j = 0 then 0 else W i (j - 1) * dy Z i (j - 1))

def one : ℕ → ℝ := fun _ => 1

/-- There is no condition at the upper left. Elsewhere only a load at
the upper right and one-sided loads on the left boundary are allowed. -/
structure Balanced (w h : ℕ) (W X Y : Array2) (r : ℕ → ℝ) : Prop where
  width : 0 < w
  height : 0 < h
  pos : ∀ i j, i ≤ w → j ≤ h + 1 → 0 < W i j
  middle : ∀ i j, 0 < i → i < w → j ≤ h →
    net w h W X one i j = 0 ∧ net w h W Y r i j = 0
  left : ∀ j, 0 < j → j ≤ h → net w h W X one 0 j = 0 ∧ 0 ≤ net w h W Y r 0 j
  right : ∀ j, 0 < j → j ≤ h → net w h W X one w j = 0 ∧ net w h W Y r w j = 0
  corner :
    net w h W X one w 0 = 0 ∧ net w h W Y r w 0 < 0 ∨
    net w h W X one w 0 < 0 ∧ net w h W Y r w 0 = 0 ∧ dy Y w 0 < 0

variable {w h i j : ℕ} {W X Y : Array2} {r : ℕ → ℝ}

theorem project_dx (e : 0 < dx X i j) (z : ℝ) (h : ℕ) (r) :
    z * dx X i j - dx Y i j = dx X i j * (z - (chart h X Y r).s i j) := by
  simp only [chart, mul_sub, mul_div_cancel₀ _ e.ne']
  ring

theorem project (e : East w h X) (W Y : Array2) (r : ℕ → ℝ) (z : ℝ)
    (a : i ≤ w) (b : j ≤ h) :
    let M := chart h X Y r
    z * net w h W X one i j - net w h W Y r i j =
    (if i < w then W (i + 1) j * dx X i j * (z - M.s i j) else 0) -
    (if i = 0 then 0 else W (i - 1) j * dx X (i - 1) j * (z - M.s (i - 1) j)) +
    W i (j + 1) * M.g i j z - (if j = 0 then 0 else W i (j - 1) * M.g i (j - 1) z) := by
  have right :
      z * (if i < w then W (i + 1) j * dx X i j else 0) -
      (if i < w then W (i + 1) j * dx Y i j else 0) =
      if i < w then W (i + 1) j * dx X i j * (z - (chart h X Y r).s i j) else 0 := by
    split
    · rename_i l
      rw [mul_assoc, ← project_dx (e i j l b)]
      ring
    · ring
  have left :
      z * (if i = 0 then 0 else W (i - 1) j * dx X (i - 1) j) -
      (if i = 0 then 0 else W (i - 1) j * dx Y (i - 1) j) =
      if i = 0 then 0 else W (i - 1) j * dx X (i - 1) j * (z - (chart h X Y r).s (i - 1) j) := by
    split
    · ring
    · rw [mul_assoc, ← project_dx (e (i - 1) j (by omega) b)]
      ring
  have up :
      z * (if j = 0 then 0 else W i (j - 1) * dy X i (j - 1)) -
      (if j = 0 then 0 else W i (j - 1) * dy Y i (j - 1)) =
      if j = 0 then 0 else W i (j - 1) * (chart h X Y r).g i (j - 1) z := by
    split
    · ring
    · simp only [Mesh.g, chart, if_pos (show j - 1 < h by omega)]
      ring
  simp only [net]
  rw [← right, ← left, ← up]
  simp only [Mesh.g, chart, one]
  ring

theorem square (e : East w h X) (Y : Array2) (r) (z : ℝ) (a : i < w) (b : j < h) :
    let M := chart h X Y r
    M.g i j z - M.g (i + 1) j z =
      dx X i j * (z - M.s i j) - dx X i (j + 1) * (z - M.s i (j + 1)) := by
  dsimp only
  rw [← project_dx (e i j a b.le), ← project_dx (e i (j + 1) a b)]
  simp only [Mesh.g, chart, if_pos b, dx, dy]
  ring

theorem corner_pos (q : Balanced w h W X Y r) (e : East w h X) :
    let M := chart h X Y r
    0 < M.g w 0 (M.s (w - 1) 0) := by
  let M := chart h X Y r
  let s := M.s (w - 1) 0
  have nw := q.width
  have f := project e W Y r s (le_refl w) (Nat.zero_le h)
  change s * _ - _ = _ at f
  simp only [lt_self_iff_false, if_false, nw.ne', if_true, show (chart h X Y r).s (w - 1) 0 = s from rfl,
    sub_self, mul_zero, sub_zero, zero_add] at f
  have h₁ : 0 < W w (0 + 1) := q.pos _ _ le_rfl (by omega)
  apply pos_of_mul_pos_right _ h₁.le
  change 0 < W w 1 * M.g w 0 s
  change _ = W w 1 * M.g w 0 s at f
  rw [← f]
  rcases q.corner with ⟨x, y⟩ | ⟨x, y, d⟩
  · rw [x, mul_zero, zero_sub]
    exact neg_pos.mpr y
  · have t : W (w - 1) 0 * dx Y (w - 1) 0 = W w 1 * dy Y w 0 := by
      simp only [net, lt_self_iff_false, nw.ne', if_false, if_true, zero_sub,
        q.height, sub_zero] at y
      linarith
    have neg : dx Y (w - 1) 0 < 0 := by
      apply neg_of_mul_neg_right _ (q.pos (w - 1) 0 (by omega) (by omega)).le
      rw [t]
      exact mul_neg_of_pos_of_neg h₁ d
    have hs : s < 0 := div_neg_of_neg_of_pos neg (e _ _ (by omega) (by omega))
    rw [y, sub_zero]
    exact mul_pos_of_neg_of_neg hs x

end Fault.Slope

namespace Fault.Slope

variable {w h i j : ℕ} {W X Y : Array2} {r : ℕ → ℝ}

/-- Sufficient geometric boundary conditions. -/
structure Shape (w h : ℕ) (X Y : Array2) (r : ℕ → ℝ) : Prop where
  east : East w h X
  order : ∀ i, i < w → r i < r (i + 1)
  left : ∀ j, j < h → 0 < dy X 0 j
  right : (∀ j, j < h → 0 < dy X w j) ∨ (r w < 0 ∧ ∀ j, j < h → dy Y w j < 0)

theorem regular (q : Balanced w h W X Y r) (e : Shape w h X Y r) :
    Regular w h (chart h X Y r) := by
  let M := chart h X Y r
  have p := e.east
  have nw := q.width
  refine ⟨nw, fun _ _ => by simp [chart], ?_, ?_, ?_, ?_, corner_pos q p, ?_, ?_, ?_⟩
  · intro i hi
    simpa [chart] using e.order i hi
  · intro j hj
    simpa [chart, hj] using e.left j hj
  · intro j hj z
    obtain ⟨a, b⟩ := q.left (j + 1) (by omega) hj
    have f := project p W Y r (M.s 0 (j + 1)) (Nat.zero_le w) (show j + 1 ≤ h from hj)
    simp only [a, mul_zero, zero_sub, nw, if_true, if_false, Nat.succ_ne_zero,
      Nat.add_sub_cancel, sub_zero, z, show M.s 0 (j + 1) = (chart h X Y r).s 0 (j + 1) from rfl,
      sub_self] at f
    apply nonpos_of_mul_nonpos_right _ (q.pos 0 (j + 1 + 1) (by omega) (by omega))
    linarith only [b, f]
  · rcases e.right with a | ⟨a, b⟩
    · left
      intro j _
      simp only [chart]
      split
      · exact a _ (by assumption)
      · exact zero_lt_one
    · right
      intro j _
      simp only [chart]
      split
      · exact b _ (by assumption)
      · exact a
  · intro j hj
    obtain ⟨a, b⟩ := q.right (j + 1) (by omega) hj
    have f := project p W Y r (M.s (w - 1) (j + 1)) (le_refl w) (show j + 1 ≤ h from hj)
    simp only [a, b, mul_zero, sub_self, lt_self_iff_false, nw.ne', if_false, Nat.add_sub_cancel,
      Nat.succ_ne_zero, show M.s (w - 1) (j + 1) = (chart h X Y r).s (w - 1) (j + 1) from rfl, zero_add] at f
    have up := (q.pos w j le_rfl (by omega)).ne'
    have dn := (q.pos w (j + 1 + 1) le_rfl (by omega)).ne'
    rw [eq_comm, sub_eq_zero] at f
    rw [← mul_eq_zero_iff_left up, ← f, mul_eq_zero_iff_left dn]
  · intro i j hi hj
    have u := p i j hi hj.le
    have v := p i (j + 1) hi hj
    refine ⟨_, _, u, v, ?_, ?_⟩
    · rw [square p Y r _ hi hj]
      ring
    · rw [square p Y r _ hi hj]
      ring
  · intro i j hi hj
    have l := mul_pos (q.pos i j (by omega) (by omega)) (p i j (by omega) hj)
    have u := mul_pos (q.pos (i + 2) j (by omega) (by omega)) (p (i + 1) j hi hj)
    have dn := q.pos (i + 1) (j + 1) hi.le (by omega)
    let v := if j = 0 then 0 else W (i + 1) (j - 1)
    have hv : 0 ≤ v := by
      unfold v
      split
      · exact le_rfl
      · exact (q.pos _ _ hi.le (by omega)).le
    refine ⟨_, _, _, div_pos l dn, div_pos u dn, div_nonneg hv dn.le,
      fun eq => by simp [v, eq], ?_⟩
    intro z
    obtain ⟨a, b⟩ := q.middle (i + 1) j (by omega) hi hj
    have f := project p W Y r z hi.le hj
    simp only [a, b, mul_zero, sub_self, hi, if_true, if_false, Nat.add_sub_cancel,
      Nat.succ_ne_zero] at f
    apply mul_left_cancel₀ dn.ne'
    simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ dn.ne']
    unfold v
    split_ifs at f ⊢ <;> linarith only [f]

end Fault.Slope

/- Propagation through an interior column. -/
namespace Fault.Slope

namespace Stage

variable {w h i j : ℕ} {M : Mesh} (F : Stage w h M)
include F

/-- A zero against a downward vector bounds the two horizontal slopes. -/
theorem down (a : i + 1 < w) (b : j ≤ h)
    (z : M.g (i + 1) j (M.s i j) = 0 ∨ M.g (i + 1) j (M.s (i + 1) j) = 0) :
    M.s (i + 1) j ≤ M.s i j := by
  obtain ⟨l, r, d, hl, hr, hd, _, e⟩ := F.balance i j a b
  have n (u) (h' : u = i ∨ u = i + 1) : 0 ≤ d * M.g (i + 1) (j - 1) (M.s u j) := by
    apply mul_nonneg hd
    exact F.weak (by unfold Test; omega)
  rcases z with z | z
  · apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_left _ hr
    linarith only [e (M.s i j), z, n i (.inl rfl)]
  · apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_left _ hl
    linarith only [e (M.s (i + 1) j), z, n (i + 1) (.inr rfl)]

theorem up (a : i + 1 < w) (b : j < h)
    (z : M.g (i + 1) j (M.s i (j + 1)) = 0 ∨ M.g (i + 1) j (M.s (i + 1) (j + 1)) = 0) :
    M.s i (j + 1) ≤ M.s (i + 1) (j + 1) := by
  obtain ⟨l, r, d, hl, hr, _, _, e⟩ := F.balance i (j + 1) a b
  simp only [Nat.add_sub_cancel] at e
  rcases z with z | z
  · have a₀ : 0 ≤ M.g (i + 1) (j + 1) (M.s i (j + 1)) := F.weak (by unfold Test; omega)
    apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_left _ hr
    have eq := e (M.s i (j + 1))
    rw [z, mul_zero] at eq
    linarith only [eq, a₀]
  · have a₀ : 0 ≤ M.g (i + 1) (j + 1) (M.s (i + 1) (j + 1)) := F.weak (by unfold Test; omega)
    apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_left _ hl
    have eq := e (M.s (i + 1) (j + 1))
    rw [z, mul_zero] at eq
    linarith only [eq, a₀]

/-- A collapsed vertical segment forces a flat cell on its left. -/
theorem collapse (a : i + 1 < w) (b : j < h)
    (hx : M.x (i + 1) j = 0) (hy : M.y (i + 1) j = 0) : Flat M i j := by
  have z (s) : M.g (i + 1) j s = 0 := by simp [Mesh.g, hx, hy]
  have t := F.down a b.le (.inl (z _))
  have k := F.up a b (.inl (z _))
  have left := box F.weak (show i < w by omega) b
  have right := box F.weak a b
  obtain ⟨_, v, _, hv, u, _⟩ := F.face (i + 1) j a b
  rw [z, zero_sub] at u
  have q : M.s (i + 1) (j + 1) ≤ M.s (i + 1) j := by
    apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_left _ hv
    linarith only [u, right.tr]
  exact F.cell_right (by omega) b (k.trans (q.trans t)) (.inl (z _))

theorem from_right (a : i + 1 < w) (b : j < h) (hx : M.x (i + 1) j ≠ 0)
    (z : Flat M (i + 1) j) : Flat M i j := by
  rcases lt_or_gt_of_ne hx with n | n
  · have q := Mesh.ge_slope n z.2.1 (box F.weak (by omega : i < w) b).tr
    have eq := le_antisymm q (F.down a b.le (.inr z.2.1))
    exact F.tr (by omega) b n (eq.symm ▸ z.2.1)
  · have h₀ : M.g (i + 1) j (M.s (i + 1) (j + 1)) = 0 := by rw [z.1, z.2.1]
    have q := Mesh.le_slope n h₀ (box F.weak (by omega : i < w) b).br
    have eq := le_antisymm q (F.up a b (.inr h₀))
    exact F.br (by omega) b n (eq ▸ h₀)

theorem move_left (a : i + 1 < w) (b : j < h) (z : Flat M (i + 1) j) : Flat M i j := by
  by_cases h : M.x (i + 1) j = 0
  · have q := z.2.1
    simp only [Mesh.g, h, mul_zero, zero_sub, neg_eq_zero] at q
    exact F.collapse a b h q
  · exact F.from_right a b h z

theorem inside (a : i + 1 < w) (b : j < h)
    (z : M.g (i + 1) j (M.s i j) = 0 ∨ M.g (i + 1) j (M.s (i + 1) j) = 0 ∨
        M.g (i + 1) j (M.s i (j + 1)) = 0 ∨ M.g (i + 1) j (M.s (i + 1) (j + 1)) = 0) :
    Flat M i j := by
  have f := box F.weak (by omega : i < w) b
  have g := box F.weak a b
  rcases lt_trichotomy (M.x (i + 1) j) 0 with n | n | n
  · rcases z with z | z | z | z
    · exact F.tr (by omega) b n z
    · have l := Mesh.ge_slope n z f.tr
      have eq := le_antisymm l (F.down a b.le (.inr z))
      exact F.tr (by omega) b n (by rw [eq, z])
    · have l := Mesh.ge_slope n z g.bl
      have eq := le_antisymm l (F.up a b (.inl z))
      exact F.move_left a b (F.bl a b n (by rw [eq, z]))
    · exact F.move_left a b (F.bl a b n z)
  · simp only [Mesh.g, n, mul_zero, zero_sub, neg_eq_zero, or_self] at z
    exact F.collapse a b n z
  · rcases z with z | z | z | z
    · have l := Mesh.le_slope n z g.tl
      have eq := le_antisymm l (F.down a b.le (.inl z))
      exact F.move_left a b (F.tl a b n (by rw [← eq, z]))
    · exact F.move_left a b (F.tl a b n z)
    · exact F.br (by omega) b n z
    · have l := Mesh.le_slope n z f.br
      have eq := le_antisymm l (F.up a b (.inr z))
      exact F.br (by omega) b n (by rw [← eq, z])

end Stage

end Fault.Slope
