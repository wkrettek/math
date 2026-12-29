import GridFault.Problem

/-!
# Maximum principle, strictly positive minors and the difference equation

The first coordinate is a cut and the second a row. The two strict
minor inequalities compare distinct cuts. They control the ratios in
`GridFault.Currents`.
-/

noncomputable section

/- Discrete maximum principles on a rectangle. The same argument works
on two copies with ordered coordinates, used in the minor theorem. -/
namespace Fault.Grid

theorem first_minimum {α : Type} [Fintype α] (P : α → Prop) (f : α → ℝ) (d : α → ℕ)
    (x : α) (hx : P x) :
    ∃ a, P a ∧ (∀ b, P b → f a ≤ f b) ∧
      (∀ b, P b → f b ≤ f a → d a ≤ d b) := by
  classical
  let S := Finset.univ.filter P
  have hs (b) : b ∈ S ↔ P b := by simp [S]
  obtain ⟨v, hv, h⟩ := Finset.exists_min_image S f ⟨x, (hs x).mpr hx⟩
  obtain ⟨a, ha, hd⟩ := Finset.exists_min_image (S.filter fun b => f b ≤ f v) d
    ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl⟩⟩
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp ha
  exact ⟨a, (hs a).mp h₁, fun b hb => h₂.trans (h b ((hs b).mpr hb)),
    fun b hb hba => hd b (Finset.mem_filter.mpr ⟨(hs b).mpr hb, hba.trans h₂⟩)⟩

abbrev Row (r : ℕ) := Fin (r + 1)
abbrev Field (r s : ℕ) := Row r → Row s → ℝ

variable {r s : ℕ}

theorem prev_le (i : Row r) : prev i ≤ i := by
  induction i using Fin.cases with
  | zero => exact le_rfl
  | succ i => simpa using (Fin.castSucc_lt_succ i).le

theorem lt_next_bound {i k : Row r} (h : i < k) : next i ≤ k := by
  induction i using Fin.lastCases with
  | last => exact False.elim (not_lt_of_ge (Fin.le_last k) h)
  | cast i => rw [next_cast]; exact h

theorem prev_bound {i k : Row r} (h : i < k) : i ≤ prev k := by
  induction k using Fin.cases with
  | zero => exact False.elim (not_lt_of_ge (Fin.zero_le i) h)
  | succ k => rw [prev_succ]; exact Nat.le_of_lt_succ h

theorem le_next (i : Row r) : i ≤ next i := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simpa using (Fin.castSucc_lt_succ i).le

theorem prev_lt {i : Row r} (h : i ≠ 0) : prev i < i := by
  induction i using Fin.cases with
  | zero => contradiction
  | succ i => rw [prev_succ]; exact Fin.castSucc_lt_succ _

theorem rev_prev (i : Row r) : (prev i).rev = next i.rev := by
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.rev_castSucc, Fin.rev_succ]

theorem rev_next (i : Row r) : (next i).rev = prev i.rev := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [Fin.rev_castSucc, Fin.rev_succ]

/-- A path Laplacian. True means killed at the two exterior points.
False means reflection. -/
def line (kill : Bool) (f : Row r → ℝ) (i : Row r) : ℝ :=
  f i - f (prev i) + (f i - f (next i)) +
    (if kill ∧ i = 0 then f i else 0) +
    (if kill ∧ i = Fin.last r then f i else 0)

def rect (kill : Bool) (f : Field r s) (i : Row r) (j : Row s) : ℝ :=
  line true (fun t => f t j) i + line kill (f i) j

theorem line_min {f : Row r → ℝ} {i} (kill : Bool)
    (h : f i ≤ 0) (l : f i ≤ f (prev i)) (u : f i ≤ f (next i)) :
    line kill f i ≤ 0 ∧
    (0 ≤ line kill f i → f (prev i) ≤ f i ∧ (kill → i = 0 → 0 ≤ f i)) := by
  unfold line
  split_ifs with c d e
  · exact ⟨by linarith, fun h₀ => ⟨by linarith, fun _ _ => by linarith⟩⟩
  · exact ⟨by linarith, fun h₀ => ⟨by linarith, fun _ _ => by linarith⟩⟩
  · exact ⟨by linarith, fun h₀ => ⟨by linarith, fun x y => (c ⟨x, y⟩).elim⟩⟩
  · exact ⟨by linarith, fun h₀ => ⟨by linarith, fun x y => (c ⟨x, y⟩).elim⟩⟩

theorem rect_positive {f : Field r s} {kill}
    (h : ∀ i j, 0 ≤ rect kill f i j)
    (h0 : 0 < rect kill f 0 0) (x y) : 0 < f x y := by
  by_contra! hn
  obtain ⟨⟨i, j⟩, _, lo, st⟩ := first_minimum (fun _ => True)
    (fun p : Row r × Row s => f p.1 p.2) (fun p => p.1.val + p.2.val) (x, y) trivial
  have le (a b) : f i j ≤ f a b := lo (a, b) trivial
  have min0 := (le x y).trans hn
  have L := line_min (f := fun t => f t j) (i := i) true min0 (le _ j) (le _ j)
  have R := line_min (f := f i) (i := j) kill min0 (le i _) (le i _)
  have h₁ := h i j
  unfold rect at h₁ h0
  have ai := (L.2 (by linarith [R.1])).1
  have aj := (R.2 (by linarith [L.1])).1
  have pi : i.val + j.val ≤ (prev i).val + j.val := st (prev i, j) trivial ai
  have pj : i.val + j.val ≤ i.val + (prev j).val := st (i, prev j) trivial aj
  have iz : i = 0 := by by_contra hi; have := prev_lt hi; omega
  have jz : j = 0 := by by_contra hj; have := prev_lt hj; omega
  subst i j
  linarith [L.1, R.1]

theorem rect_nonneg {f : Field r s} {kill} (h : ∀ i j, 0 ≤ rect kill f i j) (x y) :
    0 ≤ f x y := by
  by_contra! hn
  obtain ⟨⟨i, j⟩, _, lo, st⟩ := first_minimum (fun _ => True)
    (fun p : Row r × Row s => f p.1 p.2) (fun p => p.1.val) (x, y) trivial
  have le (a b) : f i j ≤ f a b := lo (a, b) trivial
  have min0 := (le x y).trans hn.le
  have L := line_min (f := fun t => f t j) (i := i) true min0 (le _ j) (le _ j)
  have R := line_min (f := f i) (i := j) kill min0 (le i _) (le i _)
  have h₁ := h i j
  unfold rect at h₁
  have ⟨hl, hs⟩ := L.2 (by linarith [R.1])
  have pi : i.val ≤ (prev i).val := st (prev i, j) trivial hl
  have iz : i = 0 := by by_contra hi; exact not_lt_of_ge pi (prev_lt hi)
  exact not_lt_of_ge ((hs rfl iz).trans (le x y)) hn

theorem line_sub (d) (u v : Row r → ℝ) (i) :
    line d (fun t => u t - v t) i = line d u i - line d v i := by
  unfold line
  split_ifs <;> ring

theorem rect_sub (d) (f g : Field r s) (i j) :
    rect d (fun x y => f x y - g x y) i j = rect d f i j - rect d g i j := by
  simp only [rect, line_sub]
  ring

theorem line_add (d) (u v : Row r → ℝ) (i) :
    line d (fun t => u t + v t) i = line d u i + line d v i := by
  unfold line
  split_ifs <;> ring

theorem rect_add (d) (f g : Field r s) (i j) :
    rect d (fun x y => f x y + g x y) i j = rect d f i j + rect d g i j := by
  simp only [rect, line_add]
  ring

theorem line_mul (d) (u : Row r → ℝ) (a : ℝ) (i) :
    line d (fun t => u t * a) i = line d u i * a := by
  unfold line
  split_ifs <;> ring

theorem line_mul' (d) (u : Row r → ℝ) (a : ℝ) (i) :
    line d (fun t => a * u t) i = a * line d u i := by
  simp only [mul_comm a, line_mul]

theorem rect_unique {d} {f g : Field r s} (h : ∀ i j, rect d f i j = rect d g i j) :
    f = g := by
  have aux {a b : Field r s} (he : ∀ i j, rect d a i j = rect d b i j) (i j) :
      b i j ≤ a i j :=
    sub_nonneg.mp (rect_nonneg (f := fun i j => a i j - b i j) (kill := d)
      (fun x y => by rw [rect_sub, he, sub_self]) i j)
  exact funext fun i => funext fun j =>
    le_antisymm (aux (fun i j => (h i j).symm) i j) (aux h i j)

theorem line_rev (d) (u : Row r → ℝ) (i) :
    line d (fun t => u t.rev) i = line d u i.rev := by
  have l : i.rev = 0 ↔ i = Fin.last r := by
    constructor
    · intro h
      simpa using congrArg Fin.rev h
    · intro h
      simp [h]
  have h : i.rev = Fin.last r ↔ i = 0 := by
    constructor
    · intro h
      simpa using congrArg Fin.rev h
    · intro h
      simp [h]
  simp only [line, rev_prev, rev_next, l, h]
  ring

end Fault.Grid

/- Four-coordinate maximum principle. A two-by-two minor of the Green
function has zero boundary where the two ordered coordinates meet.
Its own sources all have the right sign. -/
namespace Fault.Grid

variable {r s : ℕ}
abbrev Four (r s : ℕ) := Row r → Row r → Row s → Row s → ℝ

def box (kill : Bool) (u : Four r s) (i k : Row r) (j l : Row s) : ℝ :=
  line true (fun a => u a k j l) i + line true (fun b => u i b j l) k +
  (line kill (fun a => u i k a l) j + line kill (u i k j) l)

def wedge (f g : Field r s) : Four r s := fun i k j l =>
  f i j * g k l - f k j * g i l

theorem box_wedge (kill : Bool) (f g : Field r s) (i k j l) :
    box kill (wedge f g) i k j l =
      rect kill f i j * g k l + f i j * rect kill g k l -
      (rect kill f k j * g i l + f k j * rect kill g i l) := by
  unfold box wedge
  simp only [line_sub, line_mul, line_mul', rect]
  ring

theorem box_pos (kill : Bool) (u : Four r s) (ord : Bool) (roof : Row s)
    (wall : ∀ i k j, u i k j (next roof) = u i k j (prev roof) ∨
                     u i k j (next roof) = u i k j roof ∨ u i k j (next roof) = 0 ∨
                     u i k j (next roof) = -u i k j roof)
    (sameX : ∀ i j l, u i i j l = 0)
    (sameY : ord → ∀ i k j, u i k j j = 0)
    (h : ∀ i k j l, i < k → (ord → j < l) → l ≤ roof → 0 ≤ box kill u i k j l)
    (h₀ : ∀ k l, 0 < k → (ord → 0 < l) → l ≤ roof → 0 < box kill u 0 k 0 l)
    (x z y w) (hx : x < z) (hy : ord → y < w) (hw : w ≤ roof) : 0 < u x z y w := by
  by_contra! hn
  let P (p : Row r × Row r × Row s × Row s) :=
    p.1 < p.2.1 ∧ (ord → p.2.2.1 < p.2.2.2) ∧ p.2.2.2 ≤ roof
  obtain ⟨⟨i, k, j, l⟩, ⟨ik, jl, hl⟩, lo, st⟩ := first_minimum P
    (fun p => u p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => p.1.val + p.2.2.1.val) (x, z, y, w) ⟨hx, hy, hw⟩
  change i < k at ik
  change ord → j < l at jl
  change l ≤ roof at hl
  have neg : u i k j l ≤ 0 := (lo (x, z, y, w) ⟨hx, hy, hw⟩).trans hn
  have le (a b c d) (h₁ : a ≤ b) (h₂ : ord → c ≤ d) (hd : d ≤ roof) : u i k j l ≤ u a b c d := by
    rcases h₁.eq_or_lt with rfl | h₁
    · rwa [sameX]
    by_cases hh : ord → c < d
    · exact lo (a, b, c, d) ⟨h₁, hh, hd⟩
    push_neg at hh
    have eq := le_antisymm (h₂ hh.1) hh.2
    rwa [eq, sameY hh.1]
  have A := line_min (f := fun t => u t k j l) (i := i) true neg
    (le _ _ _ _ ((prev_le i).trans ik.le) (fun e => (jl e).le) hl)
    (le _ _ _ _ (lt_next_bound ik) (fun e => (jl e).le) hl)
  have B := line_min (f := fun t => u i t j l) (i := k) true neg
    (le _ _ _ _ (prev_bound ik) (fun e => (jl e).le) hl)
    (le _ _ _ _ (ik.le.trans (le_next k)) (fun e => (jl e).le) hl)
  have C := line_min (f := fun t => u i k t l) (i := j) kill neg
    (le _ _ _ _ ik.le (fun e => (prev_le j).trans (jl e).le) hl)
    (le _ _ _ _ ik.le (fun e => lt_next_bound (jl e)) hl)
  have dl := le i k j (prev l) ik.le (fun e => prev_bound (jl e)) ((prev_le l).trans hl)
  have du : u i k j l ≤ u i k j (next l) := by
    rcases hl.eq_or_lt with rfl | hh
    · rcases wall i k j with e | e | e | e <;> rw [e]
      · exact dl
      · exact neg
      · exact neg.trans (neg_nonneg.mpr neg)
    · exact le _ _ _ _ ik.le (fun e => (jl e).le.trans (le_next l)) (lt_next_bound hh)
  have D := line_min (f := u i k j) (i := l) kill neg dl du
  have H := h i k j l ik jl hl
  unfold box at H
  have ai := (A.2 (by linarith only [H, B.1, C.1, D.1])).1
  have aj := (C.2 (by linarith only [H, A.1, B.1, D.1])).1
  have pi : i.val + j.val ≤ (prev i).val + j.val :=
    st (prev i, k, j, l) ⟨lt_of_le_of_lt (prev_le i) ik, jl, hl⟩ ai
  have pj : i.val + j.val ≤ i.val + (prev j).val :=
    st (i, k, prev j, l) ⟨ik, fun e => lt_of_le_of_lt (prev_le j) (jl e), hl⟩ aj
  have iz : i = 0 := by
    by_cases hi : i = 0
    · exact hi
    · have := prev_lt hi
      omega
  have jz : j = 0 := by
    by_cases hj : j = 0
    · exact hj
    · have := prev_lt hj
      omega
  subst i j
  have H₀ := h₀ k l ik jl hl
  unfold box at H₀
  linarith only [H₀, A.1, B.1, C.1, D.1]

def mass (x : Row r) (y : Row s) : Field r s :=
  fun i j => if x = i ∧ y = j then 1 else 0

theorem mass_nonneg (x : Row r) (y : Row s) (i j) :
    0 ≤ mass x y i j := by unfold mass; split <;> simp

def Kernel (kill : Bool) (f : Field r s) : Prop := ∀ i j, rect kill f i j = mass 0 0 i j

def Green (f : Field r s) : Prop := ∀ i j, rect false f i j = mass 0 0 i j

def flipX (f : Field r s) : Field r s := fun i j => f i.rev j
def flipY (f : Field r s) : Field r s := fun i j => f i j.rev

variable {f : Field r s}

theorem Green.pos (hf : Green f) (i j) : 0 < f i j :=
  rect_positive (kill := false) (fun i j => by rw [hf]; apply mass_nonneg)
    (by rw [hf]; simp [mass]) i j

theorem Kernel.pos {kill} (hf : Kernel kill f) (i j) : 0 < f i j :=
  rect_positive (kill := kill) (fun i j => by rw [hf]; apply mass_nonneg)
    (by rw [hf]; simp [mass]) i j

theorem rect_flipX (d) (g : Field r s) (i j) :
    rect d (flipX g) i j = rect d g i.rev j := by
  unfold rect flipX
  rw [line_rev _ (fun t => g t j)]

theorem rect_flipY (d) (g : Field r s) (i j) :
    rect d (flipY g) i j = rect d g i j.rev := by
  unfold rect flipY
  rw [line_rev]

variable {kill : Bool}

private theorem Kernel.minors (hf : Kernel kill f) (g : Field r s)
    (gp : ∀ i j, 0 < g i j) (gh : ∀ i j, 0 ≤ rect kill g i j)
    (ord : Bool) (hy : ord → f = g)
    (hz : ∀ (i k : Row r) (j l : Row s), i < k → (ord → j < l) → rect kill g i l = 0)
    {i k : Row r} {j l : Row s} (ik : i < k) (jl : ord → j < l) :
    f k j * g i l < f i j * g k l := by
  have eq (a b c d) (h₁ : a < b) (h₂ : ord → c < d) :
      box kill (wedge f g) a b c d =
        mass 0 0 a c * g b d + f a c * rect kill g b d := by
    have hb : (0 : Row r) ≠ b := ne_of_lt (lt_of_le_of_lt (Fin.zero_le a) h₁)
    rw [box_wedge, hf, hf, hz a b c d h₁ h₂]
    simp [mass, hb]
  apply sub_pos.mp
  apply box_pos kill (wedge f g) ord (Fin.last s) _ _ _ _ _ i k j l ik jl (Fin.le_last _)
  · intro a b c; right; left; rw [next_last]
  · intros; simp [wedge]
  · intro h
    rw [hy h]
    intros
    simp [wedge, mul_comm]
  · intro a b c d h₁ h₂ _
    rw [eq _ _ _ _ h₁ h₂]
    exact add_nonneg (mul_nonneg (mass_nonneg ..) (gp _ _).le)
      (mul_nonneg (hf.pos _ _).le (gh _ _))
  · intro b d h₁ h₂ _
    rw [eq _ _ _ _ h₁ h₂]
    exact add_pos_of_pos_of_nonneg (mul_pos (by simp [mass]) (gp _ _))
      (mul_nonneg (hf.pos _ _).le (gh _ _))

/-- Strict total positivity of order two. -/
theorem Kernel.tp (hf : Kernel kill f) {i k j l} (ik : i < k) (jl : j < l) :
    f k j * f i l < f i j * f k l :=
  hf.minors f hf.pos (fun i j => by rw [hf]; apply mass_nonneg)
    true (fun _ => rfl) (by
      intro a b c d _ h
      have hd := ne_of_lt (lt_of_le_of_lt (Fin.zero_le c) (h rfl))
      rw [hf]
      simp [mass, hd]) ik (fun _ => jl)

/-- Moving the second source across the rectangle removes the need to
order the other two coordinates. -/
theorem Kernel.mirror (hf : Kernel kill f) {i k} (ik : i < k) (j l) :
    f k j * f i.rev l < f i j * f k.rev l :=
  hf.minors (flipX f) (fun i j => hf.pos _ _)
    (fun i j => by rw [rect_flipX, hf]; apply mass_nonneg)
    false (by simp) (by
      intro a b c d h _
      have ha : (0 : Row r) ≠ a.rev := by
        intro e
        have he := congrArg Fin.rev e
        simp only [Fin.rev_zero, Fin.rev_rev] at he
        exact not_lt_of_ge (Fin.le_last b) (he.symm ▸ h)
      rw [rect_flipX, hf]
      simp [mass, ha]) ik (by simp)

theorem Green.tp (hf : Green f) {i k j l} (ik : i < k) (jl : j < l) :
    f k j * f i l < f i j * f k l := Kernel.tp (kill := false) hf ik jl

theorem Green.mirror (hf : Green f) {i k} (ik : i < k) (j l) :
    f k j * f i.rev l < f i j * f k.rev l := Kernel.mirror (kill := false) hf ik j l

end Fault.Grid

namespace Fault.Grid

variable {m : ℕ}

/-- A grid involution, allowing the designated orientation of a link to flip. -/
structure Reflection (m : ℕ) where
  node : Node m → Node m
  edge : Edge m → Edge m
  nodes : Function.Involutive node
  edges : Function.Involutive edge
  ends : ∀ e, let p := link m e
              let q := (node p.1, node p.2)
              link m (edge e) = q ∨ link m (edge e) = q.swap

def reflectX (m) : Reflection m where
  node p := (p.1.rev, p.2)
  edge
    | .inl (i, j) => .inl (i.rev, j)
    | .inr (i, j) => .inr (i, j.rev)
  nodes := by rintro ⟨i, j⟩; simp
  edges := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp
  ends := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp [link, Fin.rev_castSucc, Fin.rev_succ]

def reflectY (m) : Reflection m where
  node p := (p.1, p.2.rev)
  edge
    | .inl (i, j) => .inl (i, j.rev)
    | .inr (i, j) => .inr (i.rev, j)
  nodes := by rintro ⟨i, j⟩; simp
  edges := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp
  ends := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp [link, Fin.rev_castSucc, Fin.rev_succ]

def turn (m) : Reflection m where
  node p := (p.1.rev, p.2.rev)
  edge
    | .inl (i, j) => .inl (i.rev, j.rev)
    | .inr (i, j) => .inr (i.rev, j.rev)
  nodes := by rintro ⟨i, j⟩; simp
  edges := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp
  ends := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp [link, Fin.rev_castSucc, Fin.rev_succ]

def transposition (m) : Reflection m where
  node := Prod.swap
  edge := Sum.swap
  nodes := by rintro ⟨i, j⟩; rfl
  edges := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rfl
  ends := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> left <;> rfl

namespace Reflection

variable (S : Reflection m)

def pair (p : Port (Node m)) : Port (Node m) := (S.node p.1, S.node p.2)

theorem energy_invariant (u v : Potential (Node m)) :
    energy (link m) one (u ∘ S.node) (v ∘ S.node) = energy (link m) one u v := by
  rw [energy_apply, energy_apply]
  apply Fintype.sum_equiv (Function.Involutive.toPerm _ S.edges)
  intro e
  change _ = one _ * drop (link m (S.edge e)) u * drop (link m (S.edge e)) v
  rcases S.ends e with h | h <;> rw [h] <;> simp [one]
  ring

theorem move {p : Port (Node m)} {x : Potential (Node m)}
    (hx : Drives (link m) one p x) :
    Drives (link m) one (S.pair p) (x ∘ S.node) := by
  apply LinearMap.ext
  intro y
  have hy := S.energy_invariant x (y ∘ S.node)
  have h : (y ∘ S.node) ∘ S.node = y := by funext i; exact congrArg y (S.nodes i)
  rw [h, show energy (link m) one x = drop p from hx] at hy
  exact hy

theorem drop_sq (e : Edge m) (u : Potential (Node m)) :
    (drop (link m (S.edge e)) u)^2 = (drop (link m e) (u ∘ S.node))^2 := by
  rcases S.ends e with h | h <;> rw [h] <;> simp
  ring

/-- If a probe is fixed as an unordered pair, the two currents have equal magnitude. -/
theorem fixed_probe {p : Port (Node m)} {x : Potential (Node m)}
    (hx : Drives (link m) one p x) (hp : S.pair p = p ∨ S.pair p = p.swap)
    (e : Edge m) :
    (drop (link m e) x)^2 = (drop (link m (S.edge e)) x)^2 := by
  rw [S.drop_sq]
  obtain ⟨y, hy⟩ := healthy_exists _ (robust m) (link m e)
  rw [reciprocity _ _ hy hx, reciprocity _ _ hy (S.move hx)]
  rcases hp with h | h
  · rw [h]
  · rw [h]
    simp
    ring

end Reflection

variable {I : Type} {P : I → Port (Node m)}

def unit (p : Port (Node m)) : Potential (Node m) :=
  Classical.choose (healthy_exists _ (robust m) p)

theorem unit_spec (p : Port (Node m)) : Drives (link m) one p (unit p) :=
  Classical.choose_spec (healthy_exists _ (robust m) p)

def flow (p : Port (Node m)) (e : Edge m) : ℝ := drop (link m e) (unit p)

theorem flow_eq {p : Port (Node m)} {x : Potential (Node m)}
    (h : Drives (link m) one p x) (e : Edge m) : flow p e = drop (link m e) x := by
  unfold flow
  rw [reciprocity _ _ (unit_spec (link m e)) (unit_spec p),
    reciprocity _ _ h (unit_spec (link m e))]

/-- The location-only problem when the fault value is known. In particular
c = 0 corresponds to a single complete break. -/
def Locates (P : I → Port (Node m)) (c : ℝ) : Prop :=
  ∀ (e f : Edge m) (y : I → ℝ), Observes (link m) P e c y →
    Observes (link m) P f c y → e = f

theorem known_value (h : Identifies (link m) P) {c} (hc : Valid c) : Locates P c :=
  fun e f y he hf => (h e f c c y hc hc he hf).1

theorem locates_break (h : Identifies (link m) P) : Locates P 0 :=
  known_value h ⟨le_rfl, zero_ne_one⟩

def healthyR (p : Port (Node m)) := drop p (unit p)
def selfR (e : Edge m) := healthyR (link m e)

theorem healthyR_swap (p : Port (Node m)) : healthyR p.swap = healthyR p := by
  have h := reciprocity _ _ (unit_spec p) (unit_spec p.swap)
  simp only [healthyR, drop_apply, Prod.fst_swap, Prod.snd_swap] at *
  linarith

theorem Reflection.selfR_eq (S : Reflection m) (e : Edge m) :
    selfR (S.edge e) = selfR e := by
  have a (p : Port (Node m)) : healthyR (S.pair p) = healthyR p := by
    have h := S.move (unit_spec p)
    unfold healthyR
    rw [reciprocity _ _ h (unit_spec _)]
    simp [Reflection.pair, S.nodes _]
  unfold selfR
  rcases S.ends e with h | h
  · exact (congrArg healthyR h).trans (a _)
  · exact (congrArg healthyR h).trans ((healthyR_swap _).trans (a _))

theorem collision {c : ℝ} (hc : 0 ≤ c) {e f : Edge m} (hne : e ≠ f)
    (hr : selfR e = selfR f)
    (h : ∀ i x, Drives (link m) one (P i) x →
      (drop (link m e) x)^2 = (drop (link m f) x)^2) :
    ¬ Locates P c := by
  intro hid
  let result (a : Edge m) (i) :=
    healthyR (P i) + gain (selfR a) c * (flow (P i) a)^2
  have obs (a) : Observes (link m) P a c (result a) :=
    fun i => response _ (robust m) hc (unit_spec (P i)) (unit_spec _)
  apply hne
  apply hid e f (result e) (obs e)
  have eq : result e = result f := by
    funext i
    unfold result flow
    rw [hr, h i _ (unit_spec (P i))]
  rw [eq]
  exact obs f

theorem symmetric_failure {c : ℝ} (hc : 0 ≤ c)
    (S : Reflection m) (e : Edge m) (hne : e ≠ S.edge e)
    (h : ∀ i, S.pair (P i) = P i ∨ S.pair (P i) = (P i).swap) :
    ¬ Locates P c :=
  collision hc hne (S.selfR_eq e).symm fun i _ hx => S.fixed_probe hx (h i) e

end Fault.Grid

/- The first two drives give strict visibility everywhere.
Take a minimum of the horizontal voltage differences. A nonpositive
minimum propagates to the top left, where the source forces strictness. -/
namespace Fault.Grid

variable {m : ℕ}

def hor (x : Potential (Node m)) (i : Fin (m + 1)) (j : Axis m) :=
  x (i.castSucc, j) - x (i.succ, j)

private theorem left_min (x : Potential (Node m)) {a : ℝ} (ha : a ≤ 0)
    (h : ∀ i j, a ≤ hor x i j) (i j : Axis m) :
    a ≤ x (prev i, j) - x (i, j) := by
  induction i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa [hor] using h i j

private theorem right_min (x : Potential (Node m)) {a : ℝ} (ha : a ≤ 0)
    (h : ∀ i j, a ≤ hor x i j) (i j : Axis m) :
    a ≤ x (i, j) - x (next i, j) := by
  induction i using Fin.lastCases with
  | last => simpa using ha
  | cast i => simpa [hor] using h i j

private theorem main_equation {x : Potential (Node m)}
    (hx : Drives (link m) one (A m, B m) x) (i : Fin (m + 1)) (j : Axis m) :
    4 * hor x i j = (x (prev i.castSucc, j) - x (i.castSucc, j)) +
      (x (i.succ, j) - x (next i.succ, j)) + hor x i (prev j) + hor x i (next j) +
      ((if A m = (i.castSucc, j) then (1 : ℝ) else 0) +
       (if B m = (i.succ, j) then (1 : ℝ) else 0)) := by
  have h := (balance _ _).mp hx
  have h₁ := h (i.castSucc, j)
  have h₂ := h (i.succ, j)
  have ha : A m ≠ (i.succ, j) := fun h => Fin.succ_ne_zero i (congrArg Prod.fst h.symm)
  have hb : B m ≠ (i.castSucc, j) := fun h => Fin.castSucc_ne_last i (congrArg Prod.fst h.symm)
  simp only [supply, lap, prev_succ, next_cast, if_neg ha, if_neg hb] at h₁ h₂
  unfold hor
  linarith

theorem horizontal_positive {x : Potential (Node m)}
    (hx : Drives (link m) one (A m, B m) x) (u : Fin (m + 1)) (v : Axis m) :
    0 < hor x u v := by
  obtain ⟨⟨s, t⟩, _, h⟩ := Finset.exists_min_image Finset.univ
    (fun p : Slot m => hor x p.1 p.2) Finset.univ_nonempty
  let a := hor x s t
  have lower (i j) : a ≤ hor x i j := h (i, j) (Finset.mem_univ _)
  suffices 0 < a from this.trans_le (lower u v)
  by_contra! ha
  have step (i j) (hm : hor x i j = a) :
      x (prev i.castSucc, j) - x (i.castSucc, j) = a ∧
      hor x i (prev j) = a ∧ A m ≠ (i.castSucc, j) := by
    have e := main_equation hx i j
    have l := left_min x ha lower i.castSucc j
    have r := right_min x ha lower i.succ j
    have p := lower i (prev j)
    have q := lower i (next j)
    split_ifs at e <;> first | exfalso; linarith | exact ⟨by linarith, by linarith, by assumption⟩
  have top (j) : hor x s j = a → hor x s 0 = a := by
    induction j using Fin.induction with
    | zero => exact id
    | succ j ih =>
      intro h
      exact ih (by simpa using (step s j.succ h).2.1)
  have origin (i) : hor x i 0 = a → hor x 0 0 = a := by
    induction i using Fin.induction with
    | zero => exact id
    | succ i ih =>
      intro h
      apply ih
      simpa only [hor, ← Fin.succ_castSucc, prev_succ] using (step i.succ 0 h).1
  exact (step 0 0 (origin s (top t rfl))).2.2 rfl

theorem visible (m) (e : Edge m) : ∃ i, current m e i ≠ 0 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · exact ⟨0, (horizontal_positive (m := m) (x := healthy m 0)
      (healthy_spec m 0) i j).ne'⟩
  · exact ⟨1, (horizontal_positive (m := m) (x := healthy m 1 ∘ Prod.swap)
      ((transposition m).move (healthy_spec m 1)) i j).ne'⟩

theorem remaining (m) : Claim m ↔ ∀ (e f : Edge m) (k : ℝ), 0 < k →
    (∀ i, (current m e i)^2 = k * (current m f i)^2) → e = f := by
  rw [criterion]
  exact and_iff_right (visible m)

end Fault.Grid

/- Adjacent voltage differences satisfy the rectangle equation. Subtracting
once more shows that a corner Green function decreases down each column. -/
namespace Fault.Grid

variable {r s m : ℕ}

def diff (u : Row (r + 1) → ℝ) (i : Row r) : ℝ := u i.castSucc - u i.succ

theorem line_diff (u : Row (r + 1) → ℝ) (i : Row r) :
    line true (diff u) i = line false u i.castSucc - line false u i.succ := by
  have left (t : Row r) : u (prev t.castSucc) - u t.castSucc =
      diff u (prev t) - (if t = 0 then diff u t else 0) := by
    induction t using Fin.cases with
    | zero => simp
    | succ t => simp [diff, ← Fin.succ_castSucc]
  have right (t : Row r) : u t.succ - u (next t.succ) =
      diff u (next t) - (if t = Fin.last r then diff u t else 0) := by
    induction t using Fin.lastCases with
    | last => simp
    | cast t => simp [diff, Fin.succ_castSucc, Fin.castSucc_ne_last]
  simp [line] at *
  specialize left i
  specialize right i
  unfold diff at *
  linarith

theorem h_difference (x : Potential (Node m)) (i : Row m) (j : Axis m) :
    rect false (hor x) i j = lap x (i.castSucc, j) - lap x (i.succ, j) := by
  have h := line_diff (fun t => x (t, j)) i
  unfold diff at h
  unfold rect hor lap
  rw [h]
  simp [line]
  ring

theorem v_difference (f : Field r (s + 1)) (i : Row r) (j : Row s) :
    rect true (fun a => diff (f a)) i j =
    rect false f i j.castSucc - rect false f i j.succ := by
  unfold rect
  rw [line_diff]
  simp only [diff, line_sub]
  ring

theorem Green.dirichlet {f : Field r (s + 1)} (hf : Green f) :
    Kernel true (fun a => diff (f a)) := by
  intro x y
  rw [v_difference, hf, hf]
  have h₁ : (0 : Row (s + 1)) ≠ y.succ := (Fin.succ_ne_zero y).symm
  have h₂ : (0 : Row (s + 1)) = y.castSucc ↔ (0 : Row s) = y := by
    rw [← Fin.castSucc_zero (n := s)]
    exact Fin.castSucc_inj
  simp only [mass, h₁, h₂, and_false, if_false, sub_zero]

theorem Green.decreases {f : Field r (s + 1)} (hf : Green f)
    (i) {j l} (h : j < l) : f i l < f i j := by
  have step (a : Row r) (b : Row s) : 0 < diff (f a) b := by
    exact hf.dirichlet.pos a b
  induction l using Fin.induction with
  | zero => exact False.elim (not_lt_of_ge (Fin.zero_le j) h)
  | succ l ih =>
    have h₁ := sub_pos.mp (step i l)
    rcases (show j ≤ l.castSucc from Nat.le_of_lt_succ h).eq_or_lt with h₂ | h₂
    · rwa [h₂]
    · exact h₁.trans (ih h₂)

/-- Average the healthy solutions with the sink on the top edge.
The horizontal source difference of a uniform sink is zero. -/
theorem green_exists (m : ℕ) : ∃ f : Field m (m + 1), Green f := by
  choose u hu using fun i : Axis m => healthy_exists _ (robust m) (A m, (i, 0))
  let N := (Fintype.card (Axis m) : ℝ)
  have hn : N ≠ 0 := by unfold N; positivity
  let x (v) := (∑ i, u i v) / N
  have atNode (a b : Axis m) :
      lap x (a, b) = (if A m = (a, b) then 1 else 0) - (if 0 = b then 1 else 0) / N := by
    have e : lap x (a, b) = (∑ i, lap (u i) (a, b)) / N := by
      simp only [lap, x, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div, sub_div]
    rw [e]
    simp_rw [fun i => (balance _ _).mp (hu i) (a, b), supply]
    rw [Finset.sum_sub_distrib, sub_div]
    change (∑ _ : Axis m, if A m = (a, b) then (1 : ℝ) else 0) / N -
      (∑ i : Axis m, if (i, (0 : Axis m)) = (a, b) then (1 : ℝ) else 0) / N = _
    simp only [Prod.mk.injEq, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hn]
  refine ⟨hor x, fun i j => ?_⟩
  have ha : A m ≠ (i.succ, j) := fun h => Fin.succ_ne_zero i (congrArg Prod.fst h.symm)
  have hb : A m = (i.castSucc, j) ↔ (0 : Row m) = i ∧ 0 = j := by
    change ((0 : Axis m), (0 : Axis m)) = (i.castSucc, j) ↔ _
    rw [Prod.mk.injEq, ← Fin.castSucc_zero (n := m), Fin.castSucc_inj]
  rw [h_difference, atNode, atNode, if_neg ha]
  simp only [mass, hb]
  ring

end Fault.Grid

namespace Fault.Grid.Rim

variable {n : ℕ}

theorem left_val (i : Row n) : (prev i).val = i.val - 1 := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp
end Fault.Grid.Rim

namespace Fault.Grid.Rim

variable {m n : ℕ}

theorem times (F : Field m n) (c : ℝ) (i j) :
    rect false (fun x y => c * F x y) i j = c * rect false F i j := by
  rw [rect, line_mul', line_mul', ← mul_add]
  rfl

theorem right_val (i : Row n) : (next i).val = if i.val < n then i.val + 1 else i.val := by
  unfold next; split <;> rfl
end Fault.Grid.Rim
