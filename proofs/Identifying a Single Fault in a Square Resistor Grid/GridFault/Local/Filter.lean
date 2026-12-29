import GridFault.Local.Roots
import GridFault.Parity.Selection

/-!
# Residue filter checked on the base grid
-/

noncomputable section

/- Under the bridge condition, any match is horizontal and satisfies two residue tests. -/
namespace Fault.Lattice.Deep
open Arithmetic

open Grid Region
variable {m u : ℕ} {f : Grid.Field m (m + 1)} {g : Grid.Field 126 (126 + 1)}

def unlit (s : Site m) := dark (s.i.val + 1) s.j.val

theorem lit_or_gap (q : Bridge 128 257 u) (n : m + 2 = 128 * u)
    (a : Green f) (b : Green g) (c : mask g) (s : Site m) :
    Seen 257 (radial f s) (axial f s) ∨ (unlit s ∧ ¬markedRow (64 * u) s) := by
  let i := s.i.val + 1
  let j := s.j.val
  have hi : i < m + 2 := Nat.succ_lt_succ s.i.isLt
  have hj : j < m + 2 := s.j.isLt
  have hj' : j < 64 * u := by
    have h := s.upper
    rw [Fin.lt_def, Fin.val_rev] at h
    unfold j; omega
  have sel : markedRow (64 * u) s → red (i % 128) (j % 128) := by
    intro d
    unfold markedRow Arithmetic.Q2.Cut.selected shortCut at d
    rw [Fin.val_rev] at d
    unfold red i j
    have x : s.j.val < 64 * u := hj'
    rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 128), Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 128)]
    omega
  by_cases h : i % 128 = 0
  · exact .inr ⟨.inl h, fun e => by have r := (sel e).1; rw [h] at r; contradiction⟩
  have hi' := Nat.mod_lt i (by decide : 0 < 128)
  let x : Row 126 := ⟨i % 128 - 1, by omega⟩
  let y : Axis 126 := ⟨j % 128, Nat.mod_lt _ (by decide)⟩
  have ri : i % 128 = x.val + 1 := by change i % 128 = i % 128 - 1 + 1; omega
  rcases c x y with l|w
  · left
    rw [← (wired_coordinates f s).1, ← (wired_coordinates f s).2]
    exact propagate (z := 126) q a b n i j (by unfold i; omega) hi hj ri (by rfl) l
  · rw [← ri] at w
    exact .inr ⟨.inr w.1, fun h => w.2 (sel h)⟩

def leftOver (u : ℕ) (s v : Site m) :=
  (markedRow (64 * u) s ∧ unlit v) ∨ (unlit s ∧ markedRow (64 * u) v)

theorem only_horizontal (q : Bridge 128 257 u) (n : m + 2 = 128 * u) (b : Green g) (c : mask g)
    {r : Region} {s v : Site m} {t : ℝ} (hr : r ≠ south) (ht : 0 < t)
    (e : Match3 (locate south s) (locate r v) t) : r = north ∧ leftOver u s v := by
  obtain ⟨f, a⟩ := green_exists m
  have h : m + 2 = 2 * (64 * u) := by omega
  have d : 16 ∣ 64 * u := by omega
  have p : ¬((257 : ℕ) : ℤ) ∣ 2 := by decide
  have S := lit_or_gap q n a b c s
  have V := lit_or_gap q n a b c v
  rcases restricted_pair h d hr ht e with ⟨rfl, j⟩|⟨x, y, z⟩
  · refine ⟨rfl, ?_⟩
    rcases S with S|S <;> rcases V with V|V
    · exact (S.along p V (a.along ht e).1).elim
    · exact .inl ⟨j.resolve_right V.2, V.1⟩
    · exact .inr ⟨S.1, j.resolve_left S.2⟩
    · exact (j.elim S.2 V.2).elim
  · exact ((S.resolve_right (fun w => w.2 y)).across p
      (V.resolve_right (fun w => w.2 z)) (a.across x e)).elim

end Fault.Lattice.Deep

/- Descent of the three unchanged corner drives using only the active traces. -/
namespace Fault.Lattice.Mask
open Arithmetic Deep

variable {K : Type} [Field K] {p N u : ℕ}

theorem by_block [Fact p.Prime] [IsAlgClosed K] [CharP K p] (b : Block K p (2 * N) u (N * u)) (hp : 2 < p)
    (hN : 2 ≤ N) (cN : p.Coprime (2 * N)) (hu : Odd u) (cu : p.Coprime u) :
    Bridge N p u := by
  have h : p.Prime := Fact.out
  refine ⟨h, hu, cu, ?_⟩
  intro x y f g s a t l e i j
  have r : Regular p (u : ℝ)⁻¹ := by
    simpa using Regular.inv_int h (mt Int.natCast_dvd_natCast.mp (h.coprime_iff_not_dvd.mp cu))
  have r' : Regular p (meanScale u) := by unfold meanScale; rw [← inv_pow]; exact r.pow 2
  have hn : 2 ≤ N * u := hN.trans (Nat.le_mul_of_pos_right N hu.pos)
  have hc := cN.mul_right cu
  obtain ⟨z, hz⟩ := root_exists (K := K) h (by have := hu.pos; positivity) hc
  obtain ⟨k, rfl⟩ := hu
  have w := (a.scaleDiff (t.stride s k) (meanScale (2 * k + 1))).period s
  rw [← mul_assoc] at w
  apply active_integral hz hc b ((a.scaleDiff (t.stride s k) (meanScale (2 * k + 1))).anti s)
      w _ (projected hN s a t l e) i j
  intro i j
  rw [force_difference]
  exact (l.normal s a (by omega) h hp _ _).sub (r'.mul (e.normal s t (by omega) h hp _ _))

end Fault.Lattice.Mask

/- At 257 the active double-pole pairs already occur on side 128, provided the odd multiplier is prime
to 43. -/
namespace Fault.Lattice.Mask
open Arithmetic Deep

variable {K : Type} [Field K] [CharP K 257] [Fact (Nat.Prime 257)]
    {x y : K} {u : ℕ}

structure Checks (K : Type) [Field K] [CharP K 257] [Fact (Nat.Prime 257)] : Prop where
  divides : ∀ z : K, substZ z (digit 257) = 0 → ev ((z - 2)^2) (product factors) = 0
  cubic : ∀ z : K, ev z f2 = 0 → z^((257^3 - 1 : ℕ) / 4) = 1
  third : ∀ z : K, ev z f3 = 0 → z^((257^3 - 1 : ℕ) / 4) = 16
  fourth : ∀ z : K, ev z f4 = 0 → z^((257^4 - 1 : ℕ) / 4) = 16
  long : ∀ z : K, ev z f5 = 0 → z^((257^22 - 1 : ℕ) / 4) = 241
  last : ∀ z : K, ev z f6 = 0 → z^((257^26 - 1 : ℕ) / 4) = 256

omit [CharP K 257] [Fact (Nat.Prime 257)] in
theorem mono (z : K) (n : ℕ) : ev z (List.replicate n 0 ++ [1]) = z^n := by
  induction n with
  | zero => simp [ev]
  | succ n e => rw [List.replicate_succ, List.cons_append, ev, e, pow_succ', Int.cast_zero, zero_add]

theorem screen (q : Checks K) (o : Odd u) (h : Nat.Coprime 43 u)
    (a : x^(256 * u) = 1) (b : y^(256 * u) = 1) (w : x^(128 * u) = -1)
    (e : tr x + tr y = 4) (c : substZ (tr x) (digit 257) = 0) : x^256 = 1 ∧ y^256 = 1 := by
  have t : delta y = -delta x := by unfold delta; linear_combination e
  have ok (v : ev (delta x^2) [84, 1] = 0) : x^256 = 1 ∧ y^256 = 1 := by
    have nz := o.pos
    exact ⟨ground (power_unit (by positivity) a) v, ground (power_unit (by positivity) b)
      (by rwa [t, neg_sq])⟩
  obtain ⟨l, r, p⟩ := piece (q.divides _ c)
  change ev (delta x^2) l = 0 at p
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have v : ((4 : ℕ) : K) = 0 := by simpa [ev] using p
    exact ((by decide : ¬257 ∣ 4) ((CharP.cast_eq_zero_iff K 257 _).mp v)).elim
  · rw [power65, mono] at p
    exact (pow_ne_zero _ (pow_ne_zero _ (nontrivial w).2.2) p).elim
  · exact ok p
  · exact ok p
  · exact (no0 a b h o.pos t p).elim
  · exact (no1 a b h o.pos t p).elim
  · have r := quartic_sign (k := (257^3 - 1) / 256) (d := 3) w o (q.cubic _ p)
      (by decide) (by decide) (by norm_num)
    have s : Odd ((257^3 - 1) / 256 : ℕ) := Nat.odd_iff.mpr (by decide)
    rw [s.neg_one_pow] at r
    exact (minus K r.symm).elim
  · exact (nonsquare (d := 3) w o (q.third _ p) (m16 K) (by decide)).elim
  · exact (nonsquare (d := 4) w o (q.fourth _ p) (m16 K) (by decide)).elim
  · exact (nonsquare (d := 22) w o (q.long _ p) (m241 K) (by decide)).elim
  · have r := q.last _ p
    rw [m256] at r
    have v := quartic_sign (k := (257^26 - 1) / 256) (d := 26) w o r
      (by decide) (by decide) (by norm_num)
    have s : Even ((257^26 - 1) / 256 : ℕ) := Nat.even_iff.mpr (by decide)
    rw [s.neg_one_pow] at v
    exact (minus K v).elim

theorem block128 (q : Checks K) (o : Odd u) (h : Nat.Coprime 43 u) :
    Block K 257 256 u (128 * u) := by
  intro x y a b l e v w
  rcases l with l|l
  · exact screen q o h a b l e v
  exact (screen q o h b a l ((add_comm _ _).trans e) w).symm

end Fault.Lattice.Mask

/- Integer carry certificate for p=257. The seven residual factors need no irreducibility proof. -/
namespace Fault.Lattice.Mask

set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

theorem div_check : carry = quotient.map (257*·) := by decide +kernel

theorem mul_check : modP quotient = modP (lift2 (product factors)++[0]) := by decide +kernel

end Fault.Lattice.Mask
