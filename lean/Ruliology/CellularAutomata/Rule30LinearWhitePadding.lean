module

public import Ruliology.CellularAutomata.Rule30StripTrees
public import Ruliology.CellularAutomata.Rule30BlocksBeforeWhite
public import Ruliology.CellularAutomata.Rule30WhitePulse
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30IgnitionRelay
public import Ruliology.CellularAutomata.Rule30BlackAncestorCensus
public import Ruliology.CellularAutomata.Rule30ParametricStripCertificates
public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingTests

/-!
# Linear white padding

A repeating list of blocks `0^r u` is excluded if every `u` has at most `N` cells and every `r` is at least

* `width N + 47`, for `N ≤ 300` (`excluded_of_clears` with `clears_near`), which is at most `17 N / 2 + 38` from `25` cells on. `Rule30MixedWhitePadding`
  improves this for at most ten cells and states the result.
* `44 N + 200`, for `N ≤ 5770` (`excluded_medium_blocks`).
* `12 N + 1357269`, for `N ≤ 1000000` (`excluded_long_blocks`).

The endings `u` and the white runs may all be different, and no other long run is needed. The result holds in every column of every
row with a leftmost black cell, whatever the right half is, and for the mixtures of rules on the left of `Rule30StripTrees`
(`Excluded`). `not_gaps` states it for the column alone: every group of black cells takes at most `N` ticks and is followed by a
long white run.

**Proof.** While the column is white, a black neighbor stays black and builds the stripe `1010…` to its right, two cells in nine
ticks (`stripe_of_black`). Suppose that the neighbor stays white for long after a block. Then the row at the last black tick before is black
on many cells (`black_row`). But the white run before ended with a stripe, or had a wide white interval shortly before its end
(`after_run`), and neither can become a wide black row (`Clears`). For long blocks this follows from
`Rule30BlackAncestorCensus.black_slab_period`: the rows before a wide black interval repeat every 192 cells, so 194 cells of the stripe, or 194
white cells, would fill the whole interval and never turn black (`not_stationary`). For short blocks a certificate (`rows` in
`Rule30Certificates/LinearWhitePadding`) lists these rows and gives a much smaller constant (`clears_near`): none of them fits beside a column that
has been white for up to 32 ticks, checked on at most 18 cells with the column (`Rule30Certificates/LinearWhitePaddingTests`).
Hence from the second white run on the neighbor is black at most `B` ticks after the block before (`Block.neighbor`), and stays black.

**The climb.** The white run need not pay for a late black neighbor and for the full time `7 ⌈N / 2⌉ + 1` below at once. If the neighbor was black
for `7 m + H` ticks only, the stripe reaches the cell `2 m` right of the column just before the block does. So that cell is white for `H` ticks and then
black (`Held.edge`), and beside it stands a block that is `2 m` ticks shorter, for which a smaller width is enough (`Block.held_shift`). Hence the
neighbor is black for longer before the next block, and so on (`black_climb`).

In the end it is black for `7 ⌈N / 2⌉ + 1` ticks before every block (`Held`). Two rows with the same column have the same readings for `4 j + 2` ticks
after `cost j - 1 ≤ 7 j + 1` such ticks (`Held.same`, from `Rule30IgnitionRelay.transfer`). Beside the stripe `1010…` the neighbor is black again at most
`2 ⌈N / 2⌉` ticks after a block, so it is so in every row (`Block.soon`). Hence the readings in a block depend on the block only (`Block.agree`), the
neighbor repeats, and masked Jen excludes the column (`Row.masked`).

For medium blocks (`Block.held_of_edge`) two white runs in a row with a white neighbor are impossible for another reason, as in
`Rule30BlocksBeforeWhite.no_two_triangles`: the first black cell right of the first white triangle moves to the column as a left edge, and behind a left
edge there are no `34` white cells (`Rule30BlocksBeforeWhite.no_gap`), so the second triangle does not occur. `Rule30BlocksBeforeWhite` needs
`100 N + 256` for this, because there the stripe must be wider than the block when the white run ends.

The limits on `N` come from the depth to which the rows before a black row, or the cells behind a left edge, are known. A linear bound for all `N` would need a law
for all depths.

`Rule30WhitePaddingMixtures` has the same blocks for every `N` with linear gaps, but needs two gaps of exponential length to enter
the stripe. `Rule30LinearShieldMixtures` and `Rule30MultiGapCrystalBridge` have linear bounds if there are long black runs or a
fixed word that starts the stripe.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LinearWhitePadding
open Rule30StripTrees Rule30WhitePulse Rule30FiniteBlackRuns
open Rule30Realization hiding run
open Rule30Jen (rule)
open Rule30IgnitionRelay (cost transfer)
open Rule30Certificates.LinearWhitePadding

/-! ### Cells right of a column -/

/-- `y t k` is the cell `k` places right of a column at tick `t`; Rule 30 holds right of the column. -/
def East (y : Nat → Nat → Bool) : Prop :=
  ∀ t k, y (t+1) (k+1) = xor (y t k) (y t (k+1) || y t (k+2))

section
variable {y : Nat → Nat → Bool}

/-- Beside a white column with a white neighbor there is a white triangle. -/
theorem East.triangle (h : East y) {s j : Nat} (h0 : ∀ i, i < j → y (s+i) 0 = false)
    (h1 : ∀ i, i ≤ j → y (s+i) 1 = false) :
    ∀ k i, i + k ≤ j → y (s+i) (k+1) = false := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    match k, ih with
    | 0, _ => exact h1 i hi
    | k+1, ih =>
      have e := h (s+i) k
      have a := ih k (by omega) (i+1) (by omega)
      have b := ih k (by omega) i (by omega)
      have c : y (s+i) k = false := by
        cases k with
        | zero => exact h0 i (by omega)
        | succ k => exact ih k (by omega) i (by omega)
      rw [show s+(i+1) = s+i+1 by omega] at a
      rw [a, b, c] at e
      simpa using e.symm

/-- The row before a white window is black if the column is black. -/
theorem East.before_white (h : East y) {b m : Nat} (h0 : y b 0 = true)
    (hw : ∀ k, k ≤ m → y (b+1) (k+1) = false) : ∀ k, k ≤ m → y b k = true := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    have a := h b k
    have c := h b (k+1)
    rw [hw k (by omega), ih (by omega)] at a
    rw [hw (k+1) hk] at c
    revert a c
    cases y b (k+1) <;> cases y b (k+2) <;> simp

end

private theorem evol_later (z : Int → Bool) (s : Nat) : ∀ t, evol z (s+t) = evol (evol z s) t
  | 0 => rfl
  | t+1 => by
    funext p
    show rule (evol z (s+t) (p-1)) (evol z (s+t) p) (evol z (s+t) (p+1)) = _
    rw [evol_later z s t]; rfl

/-- The cells right of column `0` of a Rule 30 row. -/
def side (z : Int → Bool) (t k : Nat) : Bool := evol z t k

theorem side_east (z : Int → Bool) : East (side z) := fun t k => by
  show rule (evol z t (((k+1 : Nat) : Int)-1)) (evol z t ((k+1 : Nat) : Int)) (evol z t (((k+1 : Nat) : Int)+1)) = _
  rw [show ((k+1 : Nat) : Int)-1 = k by omega, show ((k+1 : Nat) : Int)+1 = ((k+2 : Nat) : Int) by omega]
  rfl

/-- Beside any mixture of rules, the column and the cells right of it occur in a row with Rule 30 at every cell
(`Rule30Realization.realize`). -/
theorem exists_side {x : Nat → Int → Bool} {i lo : Int} {G : Int → Bool → Bool → Bool} (r : Row x i lo G) :
    ∃ z, ∀ t (k : Nat), x t (i+k) = side z t k := by
  obtain ⟨h1, h2⟩ := realize (fun p => x 0 (i+p)) (fun t => x t i)
  refine ⟨conf (fun p => x 0 (i+p)) fun t => x t i, fun t => ?_⟩
  have h0 : ∀ t, x t (i+(0 : Nat)) = side (conf (fun p => x 0 (i+p)) fun t => x t i) t 0 := fun t => by
    simpa [side] using (h2 t).symm
  induction t with
  | zero =>
    intro k
    cases k with
    | zero => exact h0 0
    | succ k => exact (h1 _ (by omega)).symm
  | succ t ih =>
    intro k
    cases k with
    | zero => exact h0 _
    | succ k =>
      rw [side_east, ← ih, ← ih, ← ih, r.east t _ (by omega), show i+((k+1 : Nat) : Int)-1 = i+k by omega,
        show i+((k+1 : Nat) : Int)+1 = i+((k+2 : Nat) : Int) by omega]

section
variable {z : Int → Bool}

/-- A black neighbor of a white column stays black. -/
theorem side_stays {s : Nat} (h1 : side z s 1 = true) (n : Nat) (h0 : ∀ i, i < n → side z (s+i) 0 = false) :
    side z (s+n) 1 = true :=
  black_stays z 0 s n h0 h1 n (Nat.le_refl _)

/-- The first `2 n + 1` cells right of the column are the stripe `1010…`. -/
def Stripe (z : Int → Bool) (n t : Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ 2*n+1 → side z t k = stripe 0 k

/-- A neighbor that is black for `9 n` ticks leaves the stripe. -/
theorem stripe_of_black {s e n : Nat} (hb : ∀ t, s ≤ t → t ≤ e → side z t 1 = true) (hn : s + 9*n ≤ e) :
    Stripe z n e := fun k h1 h2 => by
  by_cases hk : k = 1
  · subst hk; exact hb e (by omega) (Nat.le_refl _)
  · have := shield_stripe z 0 (e-9*n) n (fun s hs => hb _ (by omega) (by omega)) k (by omega) (by omega)
    rwa [show e-9*n+9*n = e by omega] at this

/-- The column has been white for the last `a` ticks, and its neighbor black. -/
structure Held (z : Int → Bool) (a E : Nat) : Prop where
  early : a ≤ E
  white : ∀ t, E ≤ t+a → t < E → side z t 0 = false
  black : ∀ t, E ≤ t+a → t ≤ E → side z t 1 = true

/-- **The stripe grows on during the next block.** What the column does from tick `E` on moves right by one cell per tick. Ahead of it the cells
are as if the column stayed white, so at tick `E + s` the stripe reaches as far as after `a + s` ticks. -/
theorem Held.ahead {a E : Nat} (h : Held z a E) {s k m : Nat} (h1 : s < k) (h2 : k ≤ 2*m+1) (h3 : 9*m ≤ a+s) :
    side z (E+s) k = stripe 0 k := by
  obtain ⟨c1, c0⟩ := realize (evol z (E-a)) fun _ => false
  generalize conf (evol z (E-a)) (fun _ => false) = z' at c0 c1
  have c0 : ∀ t, side z' t 0 = false := c0
  have he := h.early
  have same : ∀ t, t ≤ a → ∀ k, side z' t (k+1) = side z (E-a+t) (k+1) := by
    intro t
    induction t with
    | zero => exact fun _ k => c1 ((k+1 : Nat) : Int) (by omega)
    | succ t ih =>
      intro ht k
      rw [← Nat.add_assoc, side_east, side_east, ih (by omega) k, ih (by omega) (k+1)]
      cases k with
      | zero => rw [c0, h.white _ (by omega) (by omega)]
      | succ k => rw [ih (by omega) k]
  have later : ∀ s k, s < k → side z' (a+s) k = side z (E+s) k := by
    intro s
    induction s with
    | zero =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      have := same a (Nat.le_refl _) k
      rwa [show E-a+a = E by omega] at this
    | succ s ih =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      rw [← Nat.add_assoc, ← Nat.add_assoc, side_east, side_east, ih k (by omega), ih (k+1) (by omega), ih (k+2) (by omega)]
  have black : ∀ t, side z' t 1 = true := fun t => by
    have h0 : side z' 0 1 = true := (same 0 (by omega) 0).trans (h.black _ (by omega) (by omega))
    have := side_stays h0 t fun i _ => c0 _
    rwa [Nat.zero_add] at this
  rw [← later s k h1]
  exact stripe_of_black (s := 0) (fun t _ _ => black t) (by omega) k (by omega) h2

end

/-! ### The rows before a black row -/

/-- The cells `1` to `w` are a row of the list, and `w` is at least `B` minus the allowed loss. -/
def Near (y : Nat → Nat → Bool) (B t : Nat) (L : List Entry) : Prop :=
  ∃ e, e ∈ L ∧ ∃ w, B ≤ w + e.2.2.2.1 ∧ ∀ i, i < w → y t (w-i) = bit e i

theorem periodic_bit (e : Entry) {i p : Nat} (hi : e.2.1 ≤ i) (hp : e.1 ∣ p) : bit e (i+p) = bit e i := by
  obtain ⟨r, rfl⟩ := hp
  have hb : ∀ j, e.2.1 ≤ j → bit e j = Nat.beq (Nat.land (Nat.shiftRight e.2.2.1 (e.2.1 + (j-e.2.1)%e.1)) 1) 1 := by
    intro j hj
    unfold bit
    rw [show Nat.blt j e.2.1 = false by rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h; omega]
    rfl
  rw [hb _ (by omega), hb _ hi, show i+e.1*r-e.2.1 = i-e.2.1+e.1*r by omega, Nat.add_mul_mod_self_left]

theorem fits_all {e z : Entry} {d : Nat} {a : Bool} (h : fits e z d a = true) (i : Nat) :
    bit z (i+1) = xor (bit e (d+i)) (bit z i || prev z a i) := by
  simp only [fits, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hz, hd⟩, h⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < max e.2.1 (z.2.1+1) + z.1
    · exact h i hi
    let j := i-z.1
    have hj : i = j+z.1 := by unfold j; omega
    have h1 : z.2.1+1 ≤ j := by omega
    have h2 : e.2.1 ≤ j := by omega
    have hf := ih j (by omega)
    rw [hj, show j+z.1+1 = j+1+z.1 by omega, ← Nat.add_assoc d,
      periodic_bit z (by omega) (Nat.dvd_refl _), periodic_bit e (by omega) (Nat.dvd_of_mod_eq_zero hd),
      periodic_bit z (by omega) (Nat.dvd_refl _)]
    have hprev : ∀ n, 0 < n → prev z a n = bit z (n-1) := by
      intro n hn
      cases n with
      | zero => omega
      | succ n => rfl
    rw [hprev _ (by omega)] at hf
    rw [hprev _ (by omega), show j+z.1-1 = j-1+z.1 by omega, periodic_bit z (by omega) (Nat.dvd_refl _)]
    exact hf

section
variable {y : Nat → Nat → Bool}

theorem run_loss {e : Entry} {next : List Entry} : ∀ f d a c, run e next f d a c = true →
    ∃ z, z ∈ next ∧ e.2.2.2.1 + d ≤ z.2.2.2.1
  | 0, d, a, c, h => by
    simp only [run, found, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨z, hz, h⟩ := h
    exact ⟨z, hz, h.1.1⟩
  | f+1, d, a, c, h => by
    rw [run] at h
    obtain ⟨z, hz, h⟩ := run_loss f _ _ _ h
    exact ⟨z, hz, by omega⟩

/-- One row back at one cell. -/
theorem East.back (h : East y) (t k : Nat) : y t k = xor (y (t+1) (k+1)) (y t (k+1) || y t (k+2)) := by
  rw [h t k]; cases y t k <;> cases (y t (k+1) || y t (k+2)) <;> rfl

theorem near_run (h : East y) {B t w : Nat} {e : Entry} {next : List Entry} (hB : B ≤ w + e.2.2.2.1)
    (hr : ∀ i, i < w → y (t+1) (w-i) = bit e i) : ∀ f d, d ≤ w →
    run e next f d (y t (w-d+1)) (y t (w-d)) = true → Near y B t next
  | 0, d, hd, hf => by
      simp only [run, found, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hf
      obtain ⟨z, hz, ⟨hl, hc⟩, hfit⟩ := hf
      have key : ∀ i, i ≤ w-d → y t (w-d-i) = bit z i ∧ y t (w-d-i+1) = prev z (y t (w-d+1)) i := by
        intro i
        induction i with
        | zero => intro _; exact ⟨hc.symm, rfl⟩
        | succ i ih =>
          intro hi
          obtain ⟨p, q⟩ := ih (by omega)
          have b := h.back t (w-d-(i+1))
          have r := hr (d+i) (by omega)
          rw [show w-(d+i) = w-d-(i+1)+1 by omega] at r
          rw [show w-d-i = w-d-(i+1)+1 by omega] at p q
          refine ⟨?_, ?_⟩
          · rw [b, r, p, q, fits_all hfit i]
          · rw [p]
            simp [prev]
      exact ⟨z, hz, w-d, by omega, fun i hi => (key i (by omega)).1⟩
  | f+1, d, hd, hf => by
      by_cases hdw : d = w
      · obtain ⟨z, hz, hl⟩ := run_loss _ _ _ _ hf
        exact ⟨z, hz, 0, by omega, fun i hi => by omega⟩
      rw [run] at hf
      refine near_run h hB hr f (d+1) (by omega) ?_
      have b := h.back t (w-(d+1))
      have r := hr d (by omega)
      rw [show w-d = w-(d+1)+1 by omega] at r hf
      rw [b, r, Bool.or_comm]
      exact hf

theorem near_link (h : East y) {B t : Nat} {L next : List Entry} (ok : link L next = true)
    (hn : Near y B (t+1) L) : Near y B t next := by
  obtain ⟨e, he, w, hB, hr⟩ := hn
  simp only [link, List.all_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := ok e he
  suffices ∃ f, run e next f 0 (y t (w+1)) (y t w) = true by
    obtain ⟨f,hf⟩ := this
    exact near_run h hB hr f 0 (Nat.zero_le _) hf
  generalize y t (w+1) = p
  generalize y t w = q
  cases p <;> cases q
  · exact ⟨_, a⟩
  · exact ⟨_, b⟩
  · exact ⟨_, c⟩
  · exact ⟨_, d⟩

theorem chain_link : ∀ {L : List (List Entry)}, chain L = true → ∀ q, q+1 < L.length →
    link (L.getD q []) (L.getD (q+1) []) = true
  | [], _, q, h => by simp at h
  | [_], _, q, h => by simp at h
  | a :: b :: r, ok, q, h => by
    rw [chain, Bool.and_eq_true] at ok
    cases q with
    | zero => exact ok.1
    | succ q =>
      have := chain_link ok.2 q (by simpa using h)
      simpa using this

theorem near_chain (h : East y) {B : Nat} {L : List (List Entry)} (ok : chain L = true) :
    ∀ q t, q < L.length → Near y B (t+q) (L.getD 0 []) → Near y B t (L.getD q [])
  | 0, _, _, hn => hn
  | q+1, t, hq, hn => near_link h (chain_link ok q hq) (near_chain h ok q (t+1) (by omega) (by
      rwa [show t+1+q = t+(q+1) by omega]))

end

theorem code_bit (f : Nat → Bool) : ∀ K i, (code f K).testBit i = (decide (i < K) && f i)
  | 0, i => by simp [code]
  | K+1, i => by
    rw [code, Nat.testBit_or, code_bit f K i, Nat.testBit_shiftLeft]
    rcases Nat.lt_trichotomy i K with h | h | h
    · simp [h, show i < K+1 by omega, show ¬ i ≥ K by omega]
    · subst h; cases f i <;> simp
    · have : (f K).toNat < 2^(i-K) := Nat.lt_of_lt_of_le (Bool.toNat_lt _) (Nat.le_self_pow (by omega) 2)
      simp [show ¬ i < K by omega, show ¬ i < K+1 by omega, Nat.testBit_lt_two_pow this]

theorem code_size (f : Nat → Bool) (K : Nat) : code f K < 2^K :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [code_bit]; simp [show ¬ i < K by omega]

theorem code_congr {f g : Nat → Bool} : ∀ {K : Nat}, (∀ k, k < K → f k = g k) → code f K = code g K
  | 0, _ => rfl
  | K+1, h => by rw [code, code, code_congr fun k hk => h k (by omega), h K (by omega)]

theorem code_strip (z : Int → Bool) (t : Nat) : ∀ K, Rule30ParametricStripCertificates.encRowAt z t 0 K = code (fun k => side z t (k+1)) K
  | 0 => rfl
  | K+1 => by
    rw [Rule30ParametricStripCertificates.encRowAt, code, code_strip z t K]
    rw [side, show ((K+1 : Nat) : Int) = 0+1+(K : Int) by omega]

/-- The strip of `K` cells at tick `t` is in the set `S`. -/
def InS (z : Int → Bool) (K t S : Nat) : Prop := S.testBit (code (fun k => side z t (k+1)) K) = true

theorem code_lt (z : Int → Bool) (K t : Nat) : code (fun k => side z t (k+1)) K < 2^K := by
  rw [← code_strip]; exact (Rule30ParametricStripCertificates.encAt_encRowAt z K t 0).1

theorem InS.step {K t S : Nat} {c : Bool} (h : InS z K t S) (hc : side z t 0 = c) : InS z K (t+1) (Rule30FastImage.fimage K c S) := by
  have e := Rule30ParametricStripCertificates.encAt_encRowAt z K t 0
  have hr := Rule30ParametricStripCertificates.encAt_step e
  have e' := Rule30ParametricStripCertificates.encAt_encRowAt z K (t+1) 0
  have h' := Rule30FastImage.fimage_mem (a := c) e.1 (by rw [code_strip]; exact h) (evol z t (0+1+K))
  rw [show evol z t 0 = c from hc] at hr
  unfold InS
  rw [← code_strip]
  have eq : Rule30StripCertificates.stripStep K c (evol z t (0+1+K)) (Rule30ParametricStripCertificates.encRowAt z t 0 K) =
      Rule30ParametricStripCertificates.encRowAt z (t+1) 0 K := Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < K
    · rw [hr.2 i hi, e'.2 i hi]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr.1 (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e'.1 (Nat.pow_le_pow_right (by decide) (by omega)))]
  rwa [eq] at h'

/-- Right of a column that has been white for `h` ticks, the strip of `K` cells is in `strips K h`. -/
theorem strips_mem {s : Nat} (K : Nat) : ∀ h, (∀ i, i < h → side z (s+i) 0 = false) → InS z K (s+h) (strips K h)
  | 0, _ => by
    show (Rule30StripCertificates.fullSet K).testBit _ = true
    rw [Rule30FastImage.testBit_fullSet]; exact decide_eq_true (code_lt z K _)
  | h+1, hw => by
    have := (strips_mem K h fun i hi => hw i (by omega)).step (hw h (by omega))
    rwa [strips, List.replicate_succ', List.foldl_append]

theorem width_large {N : Nat} (h : 24 < N) : width N = 12*N-9-7*((N+1)/2) := by
  simp only [width, show ¬ N ≤ 10 by omega, show ¬ N ≤ 12 by omega, show ¬ N ≤ 14 by omega, show ¬ N ≤ 16 by omega, show ¬ N ≤ 18 by omega,
    show ¬ N ≤ 20 by omega, show ¬ N ≤ 22 by omega, show ¬ N ≤ 24 by omega, ite_false]

theorem width_mono {l N : Nat} (h : l < N) : width (l+1) ≤ width N := by
  by_cases h1 : N ≤ 24
  · exact (by decide +kernel : ∀ N, N < 25 → ∀ l, l < N → width (l+1) ≤ width N) N (by omega) l h
  · rw [width_large (by omega : 24 < N)]
    by_cases h2 : l+1 ≤ 24
    · have := (by decide +kernel : ∀ n, n < 25 → width n ≤ 168) (l+1) (by omega)
      omega
    · rw [width_large (by omega)]; omega

/-! ### One block -/

/-- A block from tick `E`: `R` white ticks before it, its last black tick `E + l`, then white ticks until the next block at tick `E'`. -/
structure Block (c : Nat → Bool) (N R E l E' : Nat) : Prop where
  early : R ≤ E
  before : ∀ t, E ≤ t+R → t < E → c t = false
  start : c E = true
  short : l < N
  last : c (E+l) = true
  after : ∀ t, E+l < t → t < E' → c t = false
  long : E+l+1+R ≤ E'
  next : c E' = true

/-- If the neighbor is still white `j` ticks after the last black tick, the row at that tick is black on `j` cells. -/
theorem black_row {y : Nat → Nat → Bool} (h : East y) {b j : Nat} (h0 : y b 0 = true) (hw : ∀ i, i < j → y (b+1+i) 0 = false)
    (h1 : ∀ i, i ≤ j → y (b+1+i) 1 = false) : ∀ k, k ≤ j → y b k = true :=
  h.before_white h0 fun k hk => by simpa using h.triangle hw h1 k 0 (by omega)

/-- After `R` white ticks and fewer than `N` more ticks, no row is black on `B` cells. -/
def Clears (N R B : Nat) : Prop :=
  ∀ (z : Int → Bool) (E l : Nat), R ≤ E → l < N → (∀ t, E ≤ t+R → t < E → side z t 0 = false) →
    side z E 0 = true → (∀ k, k ≤ B → side z (E+l) k = true) → False

/-- After a long white run, the neighbor has been black for the last `a` ticks, or there were `j + 1` white cells `a + j` ticks earlier. -/
theorem after_run {z : Int → Bool} {E R : Nat} (a j : Nat) (hE : R ≤ E) (hR : a+j ≤ R)
    (hw : ∀ t, E ≤ t+R → t < E → side z t 0 = false) :
    (∀ t, E ≤ t+a → t ≤ E → side z t 1 = true) ∨ ∀ k, k ≤ j → side z (E-(a+j)) (k+1) = false := by
  by_cases cap : ∃ s, E ≤ s+R ∧ s+a ≤ E ∧ side z s 1 = true
  · obtain ⟨s, h1, h2, hs⟩ := cap
    refine Or.inl fun t ha hb => ?_
    have := side_stays hs (t-s) fun i hi => hw _ (by omega) (by omega)
    rwa [show s+(t-s) = t by omega] at this
  · refine Or.inr fun k hk => ?_
    refine (side_east z).triangle (s := E-(a+j)) (j := j) (fun i hi => hw _ (by omega) (by omega)) (fun i hi => ?_) k 0 (by omega)
    cases c : side z (E-(a+j)+i) 1
    · rfl
    · exact absurd ⟨_, by omega, by omega, c⟩ cap

/-- **Short blocks**, from a certificate: a row before a wide black row does not occur beside a long white column. -/
theorem clears_near {L : List (List Entry)} {G : List Group} {M : Nat} (ok : valid L G M = true) {N R : Nat} (hM : N ≤ M)
    (hR : 40 ≤ R) : Clears N R (width N) := fun z E l hE hl hw hb row => by
  -- the cells from the column on are the cells `1, 2, …` right of cell `-1`
  generalize hy : (fun (t k : Nat) => evol z t ((k : Int)-1)) = y
  have h : East y := fun t k => by
    subst hy
    show rule (evol z t (((k+1 : Nat) : Int)-1-1)) (evol z t (((k+1 : Nat) : Int)-1)) (evol z t (((k+1 : Nat) : Int)-1+1)) = _
    rw [show ((k+1 : Nat) : Int)-1-1 = (k : Int)-1 by omega, show ((k+1 : Nat) : Int)-1+1 = ((k+2 : Nat) : Int)-1 by omega]; rfl
  have hs : ∀ t k, y t (k+1) = side z t k := fun t k => by
    subst hy
    show evol z t (((k+1 : Nat) : Int)-1) = evol z t k
    rw [show ((k+1 : Nat) : Int)-1 = k by omega]
  simp only [valid, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨_, first⟩, ch⟩, ps⟩, ts⟩ := ok
  have near0 : Near y (width N+1) (E+l) (L.getD 0 []) := by
    rw [first]
    refine ⟨(1, 0, 1, 0, 0), by simp, width N+1, by simp, fun i hi => ?_⟩
    rw [show width N+1-i = width N-i+1 by omega, hs, row _ (by omega)]; simp [bit, show Nat.mod i 1 = 0 from Nat.mod_one i]
  have mono := width_mono hl
  have t := List.all_eq_true.1 ts l (List.mem_range.2 (by omega))
  simp only [List.any_eq_true] at t
  obtain ⟨⟨K, a, q⟩, hg, ⟨l', i⟩, hq, hll⟩ := t
  obtain rfl : l = l' := (Nat.eq_of_beq_eq_true hll).symm
  have t := List.all_eq_true.1 (List.all_eq_true.1 ps _ hg) _ hq
  simp only [test, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at t
  obtain ⟨⟨hai, hlen⟩, t⟩ := t
  obtain ⟨e, he, w, hB, hw'⟩ := near_chain h ch (l+i) (E-i) hlen (by rwa [show E-i+(l+i) = E+l by omega])
  have t := List.all_eq_true.1 t e he
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at t
  obtain ⟨⟨hp, hV⟩, hf⟩ := t
  let j := w-(K+1)-e.2.1
  have cell : ∀ k, k ≤ K → bit e (e.2.1+j % e.1 + k) = side z (E-i) (K-k) := fun k hk => by
    have hj : e.2.1 + j = w-(K+1) := by unfold j; omega
    have eq : e.2.1 + j % e.1 + k + e.1 * (j / e.1) = w-(K+1)+k := by
      have := Nat.mod_add_div j e.1
      omega
    rw [← periodic_bit e (by omega) (show e.1 ∣ e.1 * (j/e.1) from ⟨_, rfl⟩), eq, ← hw' _ (by omega),
      show w-(w-(K+1)+k) = K-k+1 by omega, hs]
  have col : side z (E-i) 0 = Nat.beq i 0 := by
    cases i with
    | zero => exact hb
    | succ i => exact hw _ (by omega) (by omega)
  rcases hf _ (Nat.mod_lt j hp) with g | g
  · refine g ?_
    rw [cell K (Nat.le_refl _), Nat.sub_self, col]
  · rw [code_congr (g := fun k => side z (E-i) (k+1)) fun k hk => by
      show bit e (e.2.1+j % e.1 + (K-1-k)) = _
      rw [cell _ (by omega), show K-(K-1-k) = k+1 by omega]] at g
    have := strips_mem (z := z) (s := E-i-a) (h := a) K fun q hq => hw _ (by omega) (by omega)
    rw [show E-i-a+a = E-i by omega, InS, g] at this; cases this

/-- A stationary row of period 192 that is not black stays apart from the rows before a wide black interval: these repeat every
192 cells (`Rule30BlackAncestorCensus.black_slab_period`), so 194 equal cells would spread over the whole interval. -/
theorem not_stationary {z f : Int → Bool} (hf : ∀ p, rule (f (p-1)) (f p) (f (p+1)) = f p) (per : ∀ p, f (p+192) = f p)
    (h2 : f 2 = false) {B : Nat} : ∀ h s : Nat, h ≤ 1015809 → 12*h+1343416 ≤ B →
    (∀ p : Int, 0 ≤ p → p ≤ B → evol z (s+h) p = true) → (∀ p : Int, 1 ≤ p → p ≤ 194 → evol z s p = f p) → False
  | 0, s, _, hB, bl, eq => by
    have := bl 2 (by omega) (by omega)
    rw [Nat.add_zero, eq 2 (by omega) (by omega), h2] at this
    cases this
  | h+1, s, hh, hB, bl, eq => by
    have P := Rule30BlackAncestorCensus.black_slab_period (x := evol z s) (h := h+1) (l := 0) (r := B) (by omega) hh (by omega)
      fun p a b => by rw [← evol_later]; exact bl p a b
    have e0 : evol z s 0 = f 0 := by
      have a := P 0 (by omega) (by omega)
      have b := eq 192 (by omega) (by omega)
      exact a.symm.trans (b.trans (per 0))
    have e1 : evol z s 195 = f 195 := by
      have a := P 3 (by omega) (by omega)
      have b := eq 3 (by omega) (by omega)
      exact a.trans (b.trans (per 3).symm)
    have all : ∀ p : Int, 0 ≤ p → p ≤ 195 → evol z s p = f p := fun p a b => by
      rcases (show p = 0 ∨ p = 195 ∨ 1 ≤ p ∧ p ≤ 194 by omega) with c | c | c
      · subst c; exact e0
      · subst c; exact e1
      · exact eq p c.1 c.2
    refine not_stationary (z := z) hf per h2 (B := B) h (s+1) (by omega) (by omega) (fun p a b => ?_) fun p a b => ?_
    · rw [show s+1+h = s+(h+1) by omega]; exact bl p a b
    · show rule (evol z s (p-1)) (evol z s p) (evol z s (p+1)) = f p
      rw [all _ (by omega) (by omega), all _ (by omega) (by omega), all _ (by omega) (by omega), hf]

/-- **Long blocks**, from the period 192 of the rows before a wide black interval. -/
theorem clears_far {N R : Nat} (hN : N ≤ 1000000) (hR : 1066 ≤ R) : Clears N R (12*N+1356196) := fun z E l hE hl hw _ row => by
  have black : ∀ s h, s+h = E+l → ∀ p : Int, 0 ≤ p → p ≤ ((12*N+1356196 : Nat) : Int) → evol z (s+h) p = true := fun s h e p a b => by
    have := row p.toNat (by omega)
    rwa [side, show ((p.toNat : Nat) : Int) = p by omega, ← e] at this
  rcases after_run (9*97) 193 hE (by omega) hw with bl | tri
  · have str : Stripe z 97 E := stripe_of_black (s := E-9*97) (fun t h1 h2 => bl t (by omega) h2) (by omega)
    refine not_stationary (f := stripe 0) (stripe_step 0) (fun p => ?_) (by decide) l E (by omega) (by omega) (black E l rfl) fun p a b => ?_
    · simp only [stripe]; congr 1; apply propext; omega
    · have := str p.toNat (by omega) (by omega)
      rwa [side, show ((p.toNat : Nat) : Int) = p by omega] at this
  · refine not_stationary (f := fun _ => false) (fun _ => rfl) (fun _ => rfl) rfl (l+1066) (E-(9*97+193)) (by omega) (by omega)
      (black _ _ (by omega)) fun p a b => ?_
    have := tri (p.toNat-1) (by omega)
    rwa [side, show ((p.toNat-1+1 : Nat) : Int) = p by omega] at this

section
variable {z : Int → Bool} {N R B E l E' : Nat}

/-- The neighbor is black at most `B` ticks after the block. -/
theorem Block.neighbor (cl : Clears N R B) (hB : B ≤ R) (b : Block (side z · 0) N R E l E') : ∃ i, i ≤ B ∧ side z (E+l+1+i) 1 = true :=
  have hlong := b.long
  Classical.byContradiction fun hno =>
    cl z E l b.early b.short b.before b.start (black_row (side_east z) b.last (fun i hi => b.after _ (by omega) (by omega)) fun i hi => by
      cases c : side z (E+l+1+i) 1
      · rfl
      · exact absurd ⟨i, hi, c⟩ hno)

/-- If the neighbor is black early after a block, it is black long enough at the end of the white run. -/
theorem Block.held {a i : Nat} (b : Block (side z · 0) N R E l E') (hR : a+i ≤ R) (hb : side z (E+l+1+i) 1 = true) : Held z a E' := by
  have hlong := b.long
  refine ⟨by omega, fun t _ _ => b.after t (by omega) (by omega), fun t _ _ => ?_⟩
  have := side_stays hb (t-(E+l+1+i)) fun k hk => b.after _ (by omega) (by omega)
  rwa [show E+l+1+i+(t-(E+l+1+i)) = t by omega] at this

/-- Beside a column that is white for `s` ticks the stripe stays; later it is unchanged ahead of what the column does. -/
theorem stripe_ahead {y : Int → Bool} {s : Nat} (h0 : ∀ k : Nat, 1 ≤ k → side y 0 k = stripe 0 k) (hw : ∀ t, t < s → side y t 0 = false) :
    ∀ t k : Nat, 1 ≤ k → t < s+k → side y t k = stripe 0 k
  | 0, k, hk, _ => h0 k hk
  | t+1, k+1, _, ht => by
    have h1 := stripe_ahead h0 hw t (k+1) (by omega) (by omega)
    have h2 := stripe_ahead h0 hw t (k+2) (by omega) (by omega)
    have h3 : side y t k = stripe 0 k := by
      cases k with
      | zero => exact hw t (by omega)
      | succ k => exact stripe_ahead h0 hw t (k+1) (by omega) (by omega)
    rw [side_east, h1, h2, h3]
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [show stripe 0 ((k : Nat) : Int) = false from decide_eq_false (by omega), show stripe 0 ((k+1 : Nat) : Int) = true from decide_eq_true (by omega)]
      rfl
    · rw [show stripe 0 ((k : Nat) : Int) = true from decide_eq_true (by omega), show stripe 0 ((k+1 : Nat) : Int) = false from decide_eq_false (by omega),
        show stripe 0 ((k+2 : Nat) : Int) = true from decide_eq_true (by omega)]
      rfl

/-- **The same readings** in two rows for `4 j + 2` ticks, if the column is the same and the neighbor was black for `cost j - 1` ticks before
(`Rule30IgnitionRelay.transfer`). -/
theorem Held.same {y : Int → Bool} {s j : Nat} (hc : cost j ≤ s+1) (h : Held z s E) (h' : Held y s E')
    (col : ∀ n, side y (E'+n) 0 = side z (E+n) 0) {n : Nat} (hn : n ≤ 4*j+1) : side y (E'+n) 1 = side z (E+n) 1 := by
  have e := h.early; have e' := h'.early
  have := transfer (x := z) (y := y) (m := 0) (a := E-s) (b := E'-s) (s := s) (j := j) (fun i => by
      show side z (E-s+i) 0 = side y (E'-s+i) 0
      by_cases hi : i < s
      · rw [h.white _ (by omega) (by omega), h'.white _ (by omega) (by omega)]
      · have := col (i-s)
        rw [show E'+(i-s) = E'-s+i by omega, show E+(i-s) = E-s+i by omega] at this
        exact this.symm)
    (h.black _ (by omega) (by omega)) (h'.black _ (by omega) (by omega)) (fun i hi => h.white _ (by omega) (by omega)) hc (s+n) (by omega)
  rw [show E-s+(s+n) = E+n by omega, show E'-s+(s+n) = E'+n by omega] at this
  exact this.symm

/-- After a block of at most `2 n` ticks the neighbor is black again at most `2 n` ticks later, as beside the ideal stripe. -/
theorem Block.soon {n s : Nat} (hN : N ≤ 2*n) (hc : cost n ≤ s+1) (hR : 2*n+1 ≤ R) (b : Block (side z · 0) N R E l E') (h : Held z s E) :
    ∃ i, i ≤ 2*n ∧ side z (E+l+1+i) 1 = true := by
  have hl := b.short; have hlong := b.long; have he := h.early
  obtain ⟨c1, c0⟩ := realize (stripe 0) fun t => side z (E-s+t) 0
  generalize conf (stripe 0) (fun t => side z (E-s+t) 0) = y at c0 c1
  have c0 : ∀ t, side y t 0 = side z (E-s+t) 0 := c0
  have white : ∀ t, t < s → side y t 0 = false := fun t ht => by rw [c0, h.white _ (by omega) (by omega)]
  have ahead := stripe_ahead (y := y) (s := s) (fun k hk => c1 (k : Int) (by omega)) white
  have hy : Held y s s := ⟨Nat.le_refl _, fun t _ ht => white t ht, fun t _ ht => ahead t 1 (Nat.le_refl _) (by omega)⟩
  have col : ∀ n, side y (s+n) 0 = side z (E+n) 0 := fun n => by rw [c0, show E-s+(s+n) = E+n by omega]
  refine Classical.byContradiction fun no => ?_
  have row := black_row (y := side y) (b := s+l) (j := 2*n) (side_east y) (by rw [col]; exact b.last)
    (fun i hi => by rw [show s+l+1+i = s+(l+1+i) by omega, col]; exact b.after _ (by omega) (by omega)) fun i hi => by
      rw [show s+l+1+i = s+(l+1+i) by omega, h.same hc hy col (by omega), show E+(l+1+i) = E+l+1+i by omega]
      cases c : side z (E+l+1+i) 1
      · rfl
      · exact absurd ⟨i, hi, c⟩ no
  rcases Nat.mod_two_eq_zero_or_one l with e | e
  · have := (row (l+2) (by omega)).symm.trans (ahead (s+l) (l+2) (by omega) (by omega))
    rw [show stripe 0 ((l+2 : Nat) : Int) = false from decide_eq_false (by omega)] at this
    cases this
  · have := (row (l+1) (by omega)).symm.trans (ahead (s+l) (l+1) (by omega) (by omega))
    rw [show stripe 0 ((l+1 : Nat) : Int) = false from decide_eq_false (by omega)] at this
    cases this

/-- It is then black long enough at the end of the next white run too. -/
theorem Block.held_again {n s : Nat} (hN : N ≤ 2*n) (hc : cost n ≤ s+1) (hs : 0 < s) (hR : s+2*n ≤ R) (b : Block (side z · 0) N R E l E') (h : Held z s E) :
    Held z s E' := by
  obtain ⟨i, hi, hb⟩ := b.soon hN hc (by omega) h
  exact b.held (by omega) hb

/-- `7 n + 1` ticks are always enough. -/
theorem cost_le (n : Nat) : 2 ≤ cost n ∧ cost n ≤ 7*n+2 := by unfold cost; omega

/-- The same block `P` ticks later has the same readings, if the neighbor is black by offset `D` after both. -/
theorem Block.agree {P s j D : Nat} (hc : cost j ≤ s+1) (hj : N+D ≤ 4*j+1) (col : ∀ n, side z (E+P+n) 0 = side z (E+n) 0)
    (b : Block (side z · 0) N R E l E') (b' : Block (side z · 0) N R (E+P) l (E'+P)) (h : Held z s E) (h' : Held z s (E+P))
    (d : ∃ i, i ≤ D ∧ side z (E+l+1+i) 1 = true) {t : Nat} (h1 : E ≤ t) (h2 : t < E') : side z (t+P) 1 = side z t 1 := by
  have hl := b.short
  have same : ∀ n, n ≤ 4*j+1 → side z (E+P+n) 1 = side z (E+n) 1 := fun n hn => h.same hc h' col hn
  by_cases ht : t ≤ E+(4*j+1)
  · have := same (t-E) (by omega)
    rwa [show E+P+(t-E) = t+P by omega, show E+(t-E) = t by omega] at this
  obtain ⟨i, hi, hb⟩ := d
  have hb' : side z (E+P+l+1+i) 1 = true := by
    have := same (l+1+i) (by omega)
    rw [show E+P+(l+1+i) = E+P+l+1+i by omega, show E+(l+1+i) = E+l+1+i by omega, hb] at this; exact this
  have a1 := side_stays hb (t-(E+l+1+i)) fun k hk => b.after _ (by omega) (by omega)
  have a2 := side_stays hb' (t-(E+l+1+i)) fun k hk => b'.after _ (by omega) (by omega)
  rw [show E+l+1+i+(t-(E+l+1+i)) = t by omega] at a1
  rw [show E+P+l+1+i+(t-(E+l+1+i)) = t+P by omega] at a2
  rw [a1, a2]

end

/-! ### The whole column -/

theorem exists_first (c : Nat → Bool) (a : Nat) : ∀ n, c (a+n) = true → ∃ e, a ≤ e ∧ c e = true ∧ ∀ t, a ≤ t → t < e → c t = false
  | 0, h => ⟨a, Nat.le_refl _, h, fun t h1 h2 => by omega⟩
  | n+1, h => by
    by_cases h0 : c a = true
    · exact ⟨a, Nat.le_refl _, h0, fun t h1 h2 => by omega⟩
    · obtain ⟨e, h1, h2, h3⟩ := exists_first c (a+1) n (by rwa [show a+1+n = a+(n+1) by omega])
      refine ⟨e, by omega, h2, fun t h4 h5 => ?_⟩
      by_cases ht : t = a
      · subst ht; simpa using h0
      · exact h3 t (by omega) h5

section
variable {z : Int → Bool} {N R E l E' : Nat}

theorem Clears.mono {H B : Nat} (cl : Clears N H B) (h : H ≤ R) : Clears N R B :=
  fun z E l hE hl hw => cl z E l (by omega) hl fun t _ _ => hw t (by omega) (by omega)

/-- **The black tick that starts a block goes to the right as the edge of the disturbance.** On it every cell has the color opposite to the stripe. -/
theorem Held.edge {a m : Nat} (h : Held z a E) (ha : 7*m+2 ≤ a) (hb : side z E 0 = true) : ∀ j, j ≤ 2*m → side z (E+j) j = !stripe 0 j
  | 0, _ => by rw [Nat.add_zero, hb]; decide
  | j+1, hj => by
    rw [← Nat.add_assoc, side_east, h.edge ha hb j (by omega), h.ahead (m := (j+2)/2) (by omega) (by omega) (by omega),
      h.ahead (m := (j+2)/2) (by omega) (by omega) (by omega)]
    simp only [stripe]
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · rw [decide_eq_false (by omega), decide_eq_true (p := (((j+1 : Nat) : Int)-0)%2 = 1) (by omega)]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false (p := (((j+1 : Nat) : Int)-0)%2 = 1) (by omega),
        decide_eq_true (p := (((j+2 : Nat) : Int)-0)%2 = 1) (by omega)]; rfl

/-- **A short stripe shortens the block.** If the neighbor was black for `7 m + H` ticks, the cell `2 m` right of the column is white for the last `H`
ticks before the block reaches it, and then black. So beside that cell there is a block that is `2 m` ticks shorter, and `Clears` holds for it. -/
theorem Block.held_shift {a a' m H W : Nat} (b : Block (side z · 0) N R E l E') (h : Held z a E) (hH : 2 ≤ H) (ha : 7*m+H ≤ a)
    (cl : Clears (N-2*m) H W) (hR : 2*m+W+a' ≤ R) (hR' : 2*m+1+a' ≤ R) : Held z a' E' := by
  have hl := b.short; have hE := b.early; have hlong := b.long; have he := h.early
  by_cases hm : l < 2*m
  · obtain ⟨i, hi, hb⟩ := Block.soon (N := l+1) (n := m) (by omega) (by have := cost_le m; omega) (by omega) { b with short := by omega } h
    exact b.held (by omega) hb
  obtain ⟨i, hi, hb⟩ : ∃ i, i ≤ 2*m+W ∧ side z (E+l+1+i) 1 = true := Classical.byContradiction fun hno => by
    have row := black_row (j := 2*m+W) (side_east z) b.last (fun i hi => b.after _ (by omega) (by omega)) fun i hi => by
      cases c : side z (E+l+1+i) 1
      · rfl
      · exact absurd ⟨i, hi, c⟩ hno
    have sh : ∀ t k, side (Rule30FiniteConfigs.shiftConfig z ((2*m : Nat) : Int)) t k = side z t (2*m+k) := fun t k => by
      rw [side, Rule30FiniteConfigs.evol_shiftConfig, side]; congr 1; omega
    refine cl (Rule30FiniteConfigs.shiftConfig z ((2*m : Nat) : Int)) (E+2*m) (l-2*m) (by omega) (by omega) (fun t h1 h2 => ?_) ?_ fun k hk => ?_
    · rw [sh, Nat.add_zero]
      by_cases ht : t < E
      · by_cases h0 : m = 0
        · subst h0; exact h.white t (by omega) ht
        · rw [stripe_of_black (n := m) (s := t-9*m) (fun t' h1 h2 => h.black t' (by omega) (by omega)) (by omega) (2*m) (by omega) (by omega)]
          exact decide_eq_false (by omega)
      · have := h.ahead (s := t-E) (k := 2*m) (m := m) (by omega) (by omega) (by omega)
        rw [show E+(t-E) = t by omega] at this
        rw [this]; exact decide_eq_false (by omega)
    · rw [sh, Nat.add_zero, h.edge (by omega) b.start _ (Nat.le_refl _)]
      have : stripe 0 ((2*m : Nat) : Int) = false := decide_eq_false (by omega)
      rw [this]; rfl
    · rw [sh, show E+2*m+(l-2*m) = E+l by omega]; exact row _ (by omega)
  exact b.held (by omega) hb

end

section
variable {z : Int → Bool} {N R E l E' : Nat}

/-- **Two white runs with a white neighbor are impossible**, for every right half. If the neighbor is not black for the last `7 n + 1` ticks of
the white run before a block, it is white at the start of that run, and the cells right of it are white too (`East.triangle`). The first black cell
right of them moves to the column as a left edge (`Rule30BlocksBeforeWhite.cut_agrees`). Behind a left edge there are no `34` white cells
(`Rule30BlocksBeforeWhite.no_gap`), so there is no such triangle after the block. -/
theorem Block.held_of_edge {n : Nat} (hn : N ≤ 2*n) (hd : N+7*n ≤ 25979) (hR : 70*n+9*N+165 ≤ R) (b : Block (side z · 0) N R E l E') :
    Held z (7*n+1) E' := by
  have hl := b.short; have hE := b.early; have hlong := b.long
  refine Classical.byContradiction fun no => ?_
  have no1 : ∀ i, i ≤ R-(7*n+1) → side z (E-R+i) 1 = false := fun i hi => by
    cases c : side z (E-R+i) 1
    · rfl
    · refine absurd (b.held_again hn (cost_le n).2 (by omega) (by omega) ⟨by omega, fun t _ _ => b.before t (by omega) (by omega), fun t _ _ => ?_⟩) no
      have := side_stays c (t-(E-R+i)) fun k hk => b.before _ (by omega) (by omega)
      rwa [show E-R+i+(t-(E-R+i)) = t by omega] at this
  have no2 : ∀ i, i ≤ R-(7*n+1) → side z (E+l+1+i) 1 = false := fun i hi => by
    cases c : side z (E+l+1+i) 1
    · rfl
    · exact absurd (b.held (by omega) c) no
  have white : ∀ s, s < R → evol z (E-R+s) 0 = false := fun s hs => b.before _ (by omega) (by omega)
  have tri1 : ∀ p : Nat, 1 ≤ p → p ≤ R-(7*n+1)+1 → evol z (E-R) p = false := fun p h1 h2 => by
    have := (side_east z).triangle (s := E-R) (j := R-(7*n+1)) (fun i hi => white i (by omega)) no1 (p-1) 0 (by omega)
    rwa [Nat.add_zero, show p-1+1 = p by omega] at this
  have tri2 : ∀ p : Nat, 1 ≤ p → p ≤ R-(7*n+1)+1 → evol z (E+l+1) p = false := fun p h1 h2 => by
    have := (side_east z).triangle (s := E+l+1) (j := R-(7*n+1)) (fun i hi => b.after _ (by omega) (by omega)) no2 (p-1) 0 (by omega)
    rwa [Nat.add_zero, show p-1+1 = p by omega] at this
  by_cases far : ∀ p : Nat, 1 ≤ p → p ≤ R+2*N → evol z (E-R) p = false
  · -- the block sends a black cell to the right
    have h := (Rule30BlocksBeforeWhite.front (x := z) (i := 0) (t := E) (X := 2*N) b.start (fun p h1 h2 => by
      have := Rule30BlocksBeforeWhite.cone (x := z) (i := 0) (t := E-R) (q := R) (W := R+2*N) white
        (fun p h1 h2 => by simpa using far p h1 h2) R (Nat.le_refl _) p h1 (by omega)
      rwa [show E-R+R = E by omega] at this) (l+1) (by omega)).1
    have := tri2 (l+1) (by omega) (by omega)
    rw [Int.zero_add, ← Nat.add_assoc, this] at h
    cases h
  · -- the first black cell `e` moves to the left as an edge
    obtain ⟨e, he1, he2, hbe, hwe⟩ : ∃ e, 1 ≤ e ∧ e ≤ R+2*N ∧ evol z (E-R) (e : Int) = true ∧ ∀ p : Nat, 1 ≤ p → p < e → evol z (E-R) p = false := by
      refine Classical.byContradiction fun hno => far fun p h1 h2 => ?_
      cases c : evol z (E-R) p
      · rfl
      · obtain ⟨e, a1, a2, a3⟩ := exists_first (fun p => evol z (E-R) (p : Nat)) 1 (p-1) (by rw [show 1+(p-1) = p by omega]; exact c)
        refine absurd ⟨e, a1, Nat.le_trans (Nat.le_of_not_lt fun h => ?_) h2, a2, a3⟩ hno
        have := a3 p h1 h
        rw [c] at this; cases this
    have he3 : R-(7*n+1)+2 ≤ e := Nat.le_of_not_lt fun h => by rw [tri1 e he1 (by omega)] at hbe; cases hbe
    have cone := Rule30BlocksBeforeWhite.cone (x := z) (i := 0) (t := E-R) (q := R) (W := e-1) white
      (fun p h1 h2 => by simpa using hwe p h1 (by omega))
    obtain ⟨S, s1, s2, s3⟩ : ∃ S, S ≤ e-1 ∧ S ≤ R ∧ (S = e-1 ∨ S = R) := by
      rcases Nat.le_total (e-1) R with h | h
      · exact ⟨e-1, Nat.le_refl _, h, Or.inl rfl⟩
      · exact ⟨R, h, Nat.le_refl _, Or.inr rfl⟩
    have agree := Rule30BlocksBeforeWhite.cut_agrees (x := z) (t := E-R) (S := S) (e := (e : Int)) (fun s hs => by
      constructor
      · have := cone s (by omega) (e-1-s) (by omega) (by omega)
        rwa [show (0 : Int)+((e-1-s : Nat) : Int) = (e : Int)-(s : Int)-1 by omega] at this
      · by_cases h : s+2 < e
        · have := cone s (by omega) (e-2-s) (by omega) (by omega)
          rwa [show (0 : Int)+((e-2-s : Nat) : Int) = (e : Int)-(s : Int)-2 by omega] at this
        · rw [show (e : Int)-(s : Int)-2 = 0 by omega]; exact white s (by omega))
    obtain ⟨r, hr⟩ : ∃ r, S+r = R+l+1 := ⟨R+l+1-S, by omega⟩
    obtain ⟨d, h1, h2⟩ := Rule30BlocksBeforeWhite.no_gap (Rule30BlocksBeforeWhite.edge_of (x := Rule30BlocksBeforeWhite.cut z (E-R) e) (lo := e)
      (by unfold Rule30BlocksBeforeWhite.cut; rw [ite_eq_right (by omega)]; exact hbe)
      (fun p hp => by unfold Rule30BlocksBeforeWhite.cut; rw [ite_eq_left hp])) (m := 2*r) (s := S+r) (by omega) (by omega)
    have h3 := agree r ((e : Int)-((S+r : Nat) : Int)+((2*r+d : Nat) : Int)) (by omega)
    rw [h2, show E-R+S+r = E+l+1 by omega, show (e : Int)-((S+r : Nat) : Int)+((2*r+d : Nat) : Int) = ((e+r+d-S : Nat) : Int) by omega,
      tri2 _ (by omega) (by omega)] at h3
    cases h3

end

/-- From every black tick on, the column is black for the last time after fewer than `N` ticks, and then white for `R` ticks. -/
def Gaps (c : Nat → Bool) (N R T : Nat) : Prop :=
  ∀ a, T ≤ a → c a = true → ∃ l, l < N ∧ c (a+l) = true ∧ ∀ s, s < R → c (a+l+1+s) = false

section
variable {c : Nat → Bool} {N R T P : Nat}

theorem repeats (per : ∀ t, T ≤ t → c (t+P) = c t) (n : Nat) {t : Nat} (ht : T ≤ t) : c (t+P*n) = c t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]

/-- After a long white run the next black tick exists, in a repeating column with a black tick. -/
theorem next_black (hP : 0 < P) (per : ∀ t, T ≤ t → c (t+P) = c t) {a : Nat} (ha : T ≤ a) (h1 : c a = true)
    (hw : ∀ s, s < R → c (a+1+s) = false) : ∃ E, a+1+R ≤ E ∧ c E = true ∧ ∀ t, a+1 ≤ t → t < E → c t = false := by
  obtain ⟨E, h3, h4, h5⟩ := exists_first c (a+1) (P-1) (by rw [show a+1+(P-1) = a+P by omega, per a ha]; exact h1)
  refine ⟨E, Nat.le_of_not_lt fun hlt => ?_, h4, h5⟩
  have := hw (E-(a+1)) (by omega)
  rw [show a+1+(E-(a+1)) = E by omega, h4] at this
  cases this

/-- The block that starts at a black tick after a long white run. -/
theorem Gaps.block (hP : 0 < P) (per : ∀ t, T ≤ t → c (t+P) = c t) (gaps : Gaps c N R T) {E : Nat} (hE : T+R ≤ E)
    (hw : ∀ t, E ≤ t+R → t < E → c t = false) (h : c E = true) : ∃ l E', Block c N R E l E' := by
  obtain ⟨l, hl, h1, h2⟩ := gaps E (by omega) h
  obtain ⟨E', h3, h4, h5⟩ := next_black hP per (a := E+l) (by omega) h1 h2
  exact ⟨l, E', by omega, hw, h, hl, h1, fun t a b => h5 t (by omega) b, by omega, h4⟩

theorem Block.shift (per : ∀ t, T ≤ t → c (t+P) = c t) {E l E' : Nat} (hE : T+R ≤ E) (b : Block c N R E l E') :
    Block c N R (E+P) l (E'+P) := by
  have back : ∀ t, T+P ≤ t → c t = c (t-P) := fun t ht => by
    have := per (t-P) (by omega)
    rwa [show t-P+P = t by omega] at this
  have := b.long; have := b.early
  exact ⟨by omega, fun t p q => (back t (by omega)).trans (b.before _ (by omega) (by omega)),
    (back _ (by omega)).trans (by rw [show E+P-P = E by omega]; exact b.start), b.short,
    (back _ (by omega)).trans (by rw [show E+P+l-P = E+l by omega]; exact b.last),
    fun t p q => (back t (by omega)).trans (b.after _ (by omega) (by omega)), by omega, (per _ (by omega)).trans b.next⟩

end

/-- **The condition on the column alone**, for any property `S` of the row at the start of a block that holds at some start and one
period later, is kept by every block, and fixes the readings of the next block. -/
theorem not_gaps_from {x : Nat → Int → Bool} {i lo : Int} {G : Int → Bool → Bool → Bool} (r : Row x i lo G)
    {N R T P : Nat} (S : (Int → Bool) → Nat → Prop)
    (start : ∀ z : Int → Bool, (∀ t, side z t 0 = x t i) → (∃ a, T ≤ a ∧ side z a 0 = true) →
      ∃ E, T+R ≤ E ∧ (∀ t, E ≤ t+R → t < E → side z t 0 = false) ∧ side z E 0 = true ∧ S z E ∧ S z (E+P))
    (keep : ∀ {z : Int → Bool} {E l E'}, Block (side z · 0) N R E l E' → S z E → S z E')
    (agree : ∀ {z : Int → Bool} {E l E'}, (∀ s, side z (E+P+s) 0 = side z (E+s) 0) → Block (side z · 0) N R E l E' →
      Block (side z · 0) N R (E+P) l (E'+P) → S z E → S z (E+P) → ∀ {t}, E ≤ t → t < E' → side z t 0 = false →
        side z (t+P) 1 = side z t 1) (hP : 0 < P)
    (per : ∀ t, T ≤ t → x (t+P) i = x t i) (gaps : Gaps (x · i) N R T) : False := by
  obtain ⟨z, hz⟩ := exists_side r
  have start := start z fun t => by simpa using (hz t 0).symm
  generalize hy : side z = y at hz start
  have hi : ∀ t, y t 0 = x t i := fun t => by simpa using (hz t 0).symm
  have hi1 : ∀ t, y t 1 = x t (i+1) := fun t => by simpa using (hz t 1).symm
  have gaps : Gaps (y · 0) N R T := by simpa only [Gaps, hi] using gaps
  have per' : ∀ t, T ≤ t → y (t+P) 0 = y t 0 := fun t ht => by rw [hi, hi, per t ht]
  by_cases hb : ∃ a, T ≤ a ∧ y a 0 = true
  · have next : ∀ E, T+R ≤ E → (∀ t, E ≤ t+R → t < E → y t 0 = false) → y E 0 = true →
        ∃ l E', Block (y · 0) N R E l E' := fun E hE hw h => gaps.block hP per' hE hw h
    have shift : ∀ {E l E'}, T+R ≤ E → Block (y · 0) N R E l E' → Block (y · 0) N R (E+P) l (E'+P) := fun hE b => b.shift per' hE
    have onward : ∀ {E l E'}, T+R ≤ E → Block (y · 0) N R E l E' → S z E → S z (E+P) →
        T+R ≤ E' ∧ S z E' ∧ S z (E'+P) ∧ ∃ l' E'', Block (y · 0) N R E' l' E'' := fun {E l E'} hE b s s' => by
      have := b.long
      exact ⟨by omega, by subst hy; exact keep b s, by subst hy; exact keep (shift hE b) s',
        next E' (by omega) (fun t p q => b.after t (by omega) q) b.next⟩
    obtain ⟨E1, hE1, hw1, hb1, s1, s1'⟩ := start hb
    have cover : ∀ m, ∃ E l E', T+R ≤ E ∧ Block (y · 0) N R E l E' ∧ S z E ∧ S z (E+P) ∧ E ≤ E1+m ∧ E1+m < E' := by
      intro m
      induction m with
      | zero =>
        obtain ⟨l, E', b⟩ := next E1 hE1 hw1 hb1
        exact ⟨E1, l, E', hE1, b, s1, s1', Nat.le_refl _, by have := b.long; omega⟩
      | succ m ih =>
        obtain ⟨E, l, E', hE, b, s, s', h1, h2⟩ := ih
        by_cases hh : E1+(m+1) < E'
        · exact ⟨E, l, E', hE, b, s, s', by omega, hh⟩
        · obtain ⟨p, q, s, l', E'', b'⟩ := onward hE b s s'
          exact ⟨E', l', E'', p, b', q, s, by omega, by have := b'.long; omega⟩
    refine r.masked (T := T+E1) hP (fun t ht => per t (by omega)) fun t ht ht0 => ?_
    obtain ⟨E, l, E', hE, b, s, s', h1, h2⟩ := cover (t-E1)
    rw [show E1+(t-E1) = t by omega] at h1 h2
    have b' := shift hE b
    subst hy
    have := agree (fun s => by rw [show E+P+s = E+s+P by omega]; exact per' _ (by omega)) b b' s s' h1 h2 (by rw [hi]; exact ht0)
    rw [← hi1, ← hi1]; exact this
  · -- a column that is white for ever
    have w : ∀ t, T ≤ t → y t 0 = false := fun t ht => by
      cases c : y t 0
      · rfl
      · exact absurd ⟨t, ht, c⟩ hb
    by_cases hc : ∃ s, T ≤ s ∧ y s 1 = true
    · obtain ⟨s, hs, h1⟩ := hc
      have bl : ∀ t, s ≤ t → y t 1 = true := fun t ht => by
        subst hy
        have := side_stays h1 (t-s) fun i _ => w _ (by omega)
        rwa [show s+(t-s) = t by omega] at this
      exact r.masked (T := s) hP (fun t ht => per t (by omega)) fun t ht _ => by
        rw [← hi1, ← hi1, bl _ ht, bl _ (by omega)]
    · have wh : ∀ t, T ≤ t → y t 1 = false := fun t ht => by
        cases c : y t 1
        · rfl
        · exact absurd ⟨t, ht, c⟩ hc
      exact r.masked (T := T) hP per fun t ht _ => by
        rw [← hi1, ← hi1, wh _ ht, wh _ (by omega)]

/-- Properties of the row at the start of a block that are reached block by block: `base` holds after every block, and `step` improves a
property that was reached before. -/
inductive Reached (N R : Nat) : ((Int → Bool) → Nat → Prop) → Prop
  | base {S : (Int → Bool) → Nat → Prop} (h : ∀ {z E l E'}, Block (side z · 0) N R E l E' → S z E') : Reached N R S
  | step {S S' : (Int → Bool) → Nat → Prop} (g : Reached N R S) (le : ∀ {z E}, S' z E → S z E)
      (h : ∀ {z E l E'}, Block (side z · 0) N R E l E' → S z E → S' z E') : Reached N R S'

theorem Reached.keep {N R : Nat} {S : (Int → Bool) → Nat → Prop} (g : Reached N R S) {z : Int → Bool} {E l E' : Nat}
    (b : Block (side z · 0) N R E l E') (s : S z E) : S z E' := by
  cases g with
  | base h => exact h b
  | step _ le h => exact h b (le s)

/-- **The condition on the column alone**, for a property that is reached block by block and fixes the readings of the next block. -/
theorem not_gaps_of {x : Nat → Int → Bool} {i lo : Int} {G : Int → Bool → Bool → Bool} (r : Row x i lo G)
    {N R T P : Nat} {S : (Int → Bool) → Nat → Prop} (g : Reached N R S)
    (agree : ∀ {z : Int → Bool} {E l E'}, (∀ s, side z (E+P+s) 0 = side z (E+s) 0) → Block (side z · 0) N R E l E' →
      Block (side z · 0) N R (E+P) l (E'+P) → S z E → S z (E+P) → ∀ {t}, E ≤ t → t < E' → side z t 0 = false →
        side z (t+P) 1 = side z t 1) (hP : 0 < P)
    (per : ∀ t, T ≤ t → x (t+P) i = x t i) (gaps : Gaps (x · i) N R T) : False := by
  refine not_gaps_from r S (fun z hz hb => ?_) (fun b s => g.keep b s) agree hP per gaps
  have gaps : Gaps (side z · 0) N R T := by simpa only [Gaps, hz] using gaps
  have per : ∀ t, T ≤ t → side z (t+P) 0 = side z t 0 := fun t ht => by rw [hz, hz, per t ht]
  clear agree
  induction g with
  | base settle =>
    obtain ⟨a, ha, h1⟩ := hb
    obtain ⟨l, _, h2, h3⟩ := gaps a ha h1
    obtain ⟨E, h4, h5, h6⟩ := next_black (c := (side z · 0)) hP per (by omega) h2 h3
    obtain ⟨l', E', b⟩ := gaps.block hP per (E := E) (by omega) (fun t _ _ => h6 t (by omega) (by omega)) h5
    have := b.long
    exact ⟨E', by omega, fun t _ _ => b.after t (by omega) (by omega), b.next, settle b, settle (b.shift per (by omega))⟩
  | step _ _ h ih =>
    obtain ⟨E, hE, hw, h1, s, s'⟩ := ih
    obtain ⟨l, E', b⟩ := gaps.block hP per hE hw h1
    have := b.long
    exact ⟨E', by omega, fun t _ _ => b.after t (by omega) (by omega), b.next, h b s, h (b.shift per hE) s'⟩

/-- After every block the neighbor is black for `a` ticks before the next one. -/
abbrev Black (N R a : Nat) : Prop := Reached N R (Held · a)

/-- **The climb.** If the neighbor is black for some ticks before every block, a shorter block has to be cleared, so it is black for longer before the next
block, and so on up to `7 n + 1` ticks. -/
theorem black_climb {N n R H : Nat} {W : Nat → Nat} (hn : N ≤ 2*n) (hH : 2 ≤ H) (cl : ∀ k, 0 < k → k ≤ N → Clears k H (W k)) (hN : 0 < N)
    (hR : ∀ m, 2*m < N → 2*m + W (N-2*m) + min (7*n+1) (H+7*(m+1)) ≤ R) (hR' : 9*n+2 ≤ R) (hH' : H ≤ R) (hN' : 2*n ≤ N+1) :
    ∀ m, Black N R (min (7*n+1) (H+7*(m+1)))
  | 0 => by
    have h := hR 0 (by omega)
    refine .base fun b => ?_
    obtain ⟨i, hi, hb⟩ := b.neighbor ((cl N hN (Nat.le_refl _)).mono hH') (by simp at h; omega)
    exact b.held (by simp at h; omega) hb
  | m+1 => by
    refine .step (black_climb hn hH cl hN hR hR' hH' hN' m) (fun h => ⟨by have := h.early; omega, fun t _ _ => h.white t (by omega) (by omega),
      fun t _ _ => h.black t (by omega) (by omega)⟩) fun {z E l E'} b h => ?_
    by_cases top : 7*n+1 ≤ H+7*(m+1)
    · rw [Nat.min_eq_left (by omega)] at h ⊢
      exact b.held_again hn (cost_le n).2 (by omega) (by omega) h
    · have := hR (m+1) (by omega)
      exact b.held_shift (m := m+1) h hH (by omega) (cl _ (by omega) (by omega)) (by omega) (by omega)

/-! ### Words made of blocks -/

private theorem app_left {a b : List Bool} {s : Nat} (h : s < a.length) : (a ++ b).getD s false = a.getD s false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem app_right (a b : List Bool) (s : Nat) : (a ++ b).getD (a.length+s) false = b.getD s false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

private theorem rep (n s : Nat) : (List.replicate n false).getD s false = false := by
  by_cases h : s < n <;> simp [List.getD_eq_getElem?_getD, h]

private theorem last_black {R : Nat} {rest : List Bool} (hr : ∀ s, s < R → rest.getD s false = false) (hlen : R ≤ rest.length) :
    ∀ (u : List Bool) (a : Nat), a < u.length → u.getD a false = true → ∃ l, a+l < u.length ∧ u.getD (a+l) false = true ∧
      ∀ s, s < R → (u ++ rest).getD (a+l+1+s) false = false
  | [], a, h, _ => by simp at h
  | c :: u, a+1, h, hb => by
    obtain ⟨l, h1, h2, h3⟩ := last_black hr hlen u a (by simpa using h) (by simpa using hb)
    refine ⟨l, by simp; omega, ?_, fun s hs => ?_⟩
    · rw [show a+1+l = a+l+1 by omega]; simpa using h2
    · rw [show a+1+l+1+s = a+l+1+s+1 by omega]; simpa using h3 s hs
  | c :: u, 0, h, hb => by
    by_cases hu : ∃ a, a < u.length ∧ u.getD a false = true
    · obtain ⟨a, ha, hba⟩ := hu
      obtain ⟨l, h1, h2, h3⟩ := last_black hr hlen u a ha hba
      refine ⟨a+l+1, by simp; omega, ?_, fun s hs => ?_⟩
      · rw [Nat.zero_add]; simpa using h2
      · rw [show 0+(a+l+1)+1+s = a+l+1+s+1 by omega]; simpa using h3 s hs
    · refine ⟨0, by simp, hb, fun s hs => ?_⟩
      rw [show 0+0+1+s = s+1 by omega]
      show (u ++ rest).getD s false = false
      by_cases hsu : s < u.length
      · rw [app_left hsu]
        cases e : u.getD s false
        · rfl
        · exact absurd ⟨s, hsu, e⟩ hu
      · rw [show s = u.length+(s-u.length) by omega, app_right, hr _ (by omega)]

private theorem gaps_list {N R : Nat} : ∀ bs : List (Nat × List Bool), (∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N) →
    let v := (bs.flatMap fun b => padded b.1 b.2) ++ List.replicate R false
    (∀ s, s < R → v.getD s false = false) ∧ R ≤ v.length ∧
      ∀ a, v.getD a false = true → ∃ l, l < N ∧ v.getD (a+l) false = true ∧ a+l+1+R ≤ v.length ∧
        ∀ s, s < R → v.getD (a+l+1+s) false = false
  | [], _ => ⟨fun s _ => rep _ _, by simp, fun a h => by
      have : (List.replicate R false).getD a false = true := h
      rw [rep] at this; cases this⟩
  | (r, u) :: bs, hbs => by
    obtain ⟨h1, h2, h3⟩ := gaps_list bs fun b hb => hbs b (by simp [hb])
    obtain ⟨hr, hu⟩ := hbs (r, u) (by simp)
    intro v
    generalize hrest : (bs.flatMap fun b => padded b.1 b.2) ++ List.replicate R false = rest at h1 h2 h3
    have hv : v = List.replicate r false ++ (u ++ rest) := by simp [v, padded, ← hrest]
    have hlen : v.length = r+(u.length+rest.length) := by simp [hv]
    have get : ∀ s, v.getD (r+s) false = (u ++ rest).getD s false := fun s => by
      have := app_right (List.replicate r false) (u ++ rest) s
      rwa [List.length_replicate, ← hv] at this
    have low : ∀ s, s < r → v.getD s false = false := fun s hs => by
      rw [hv, app_left (by simpa using hs), rep]
    refine ⟨fun s hs => low s (by dsimp at hr; omega), by dsimp at hr; omega, fun a ha => ?_⟩
    have har : r ≤ a := Nat.le_of_not_lt fun h => by rw [low a h] at ha; cases ha
    obtain ⟨a, rfl⟩ : ∃ a', a = r+a' := ⟨a-r, by omega⟩
    rw [get] at ha
    by_cases hau : a < u.length
    · rw [app_left hau] at ha
      obtain ⟨l, p, q, s⟩ := last_black h1 h2 u a hau ha
      refine ⟨l, by dsimp at hu; omega, ?_, by omega, fun t ht => ?_⟩
      · rw [Nat.add_assoc, get, app_left p, q]
      · rw [show r+a+l+1+t = r+(a+l+1+t) by omega, get, s t ht]
    · obtain ⟨a, rfl⟩ : ∃ a', a = u.length+a' := ⟨a-u.length, by omega⟩
      rw [app_right] at ha
      obtain ⟨l, p, q, z, s⟩ := h3 a ha
      refine ⟨l, p, ?_, by omega, fun t ht => ?_⟩
      · rw [show r+(u.length+a)+l = r+(u.length+(a+l)) by omega, get, app_right, q]
      · rw [show r+(u.length+a)+l+1+t = r+(u.length+(a+l+1+t)) by omega, get, app_right, s t ht]

/-- The cells of an ending, read backwards from its last black cell. -/
def fromLast (u : List Bool) (q : Nat) : Bool := (u.reverse.dropWhile (! ·)).getD q false

/-- If the cell `c` of `u` is its last black cell, `fromLast u` reads `u` backwards from there. -/
theorem fromLast_eq {u : List Bool} {c : Nat} (hc : u.getD c false = true) (hw : ∀ s, u.getD (c+1+s) false = false) (q : Nat) :
    fromLast u q = if q ≤ c then u.getD (c-q) false else false := by
  have hl : c < u.length := Nat.lt_of_not_le fun h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hc; cases hc
  have e : u = u.take c ++ true :: List.replicate (u.length-(c+1)) false := by
    apply List.ext_getElem?
    intro i
    by_cases h1 : i < c
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1]
    rw [List.getElem?_append_right (by simp; omega), List.length_take, Nat.min_eq_left (by omega)]
    by_cases h2 : i = c
    · subst h2
      rw [Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem hl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at hc
      exact congrArg some hc
    · rw [show i-c = i-(c+1)+1 by omega, List.getElem?_cons_succ]
      by_cases h3 : i < u.length
      · have := hw (i-(c+1))
        rw [show c+1+(i-(c+1)) = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3] at this
        rw [List.getElem?_eq_getElem h3, List.getElem?_replicate, ite_eq_left (by omega)]
        exact congrArg some this
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  have hd : u.reverse.dropWhile (! ·) = true :: (u.take c).reverse := by
    conv => lhs; rw [e]
    simp
  rw [fromLast, hd]
  cases q with
  | zero => simpa using hc.symm
  | succ q =>
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD]
    by_cases h : q+1 ≤ c
    · rw [ite_eq_left h, List.getElem?_reverse (by simp; omega), List.length_take, Nat.min_eq_left (by omega), List.getElem?_take_of_lt (by omega),
        List.getD_eq_getElem?_getD, show c-1-q = c-(q+1) by omega]
    · rw [ite_eq_right h, List.getElem?_eq_none (by simp; omega)]; rfl

/-- The block that holds a position of the list. -/
theorem block_at : ∀ (bs : List (Nat × List Bool)) (a : Nat), a < (bs.flatMap fun b => padded b.1 b.2).length →
    ∃ pre b post c, bs = pre ++ b :: post ∧ c < (padded b.1 b.2).length ∧ a = (pre.flatMap fun b => padded b.1 b.2).length+c
  | [], a, h => by simp at h
  | b :: bs, a, h => by
    by_cases hb : a < (padded b.1 b.2).length
    · exact ⟨[], b, bs, a, rfl, hb, by simp⟩
    · rw [List.flatMap_cons, List.length_append] at h
      obtain ⟨pre, b', post, c, e, hc, ha⟩ := block_at bs (a-(padded b.1 b.2).length) (by omega)
      exact ⟨b :: pre, b', post, c, by rw [e]; rfl, hc, by rw [List.flatMap_cons, List.length_append]; omega⟩

/-- A black cell of the list with `R` white cells after it is the last black cell of one of the endings. -/
theorem end_reads {N R : Nat} {bs : List (Nat × List Bool)} (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N) (hN : N ≤ R+1) {a : Nat}
    (ha : a < (bs.flatMap fun b => padded b.1 b.2).length) (h1 : (bs.flatMap fun b => padded b.1 b.2).getD a false = true)
    (h2 : ∀ s, s < R → a+1+s < (bs.flatMap fun b => padded b.1 b.2).length → (bs.flatMap fun b => padded b.1 b.2).getD (a+1+s) false = false) :
    R ≤ a ∧ ∃ b, b ∈ bs ∧ ∀ q, q ≤ R → (bs.flatMap fun b => padded b.1 b.2).getD (a-q) false = fromLast b.2 q := by
  obtain ⟨pre, b, post, c, e, hc, rfl⟩ := block_at bs a ha
  have hb : b ∈ bs := by rw [e]; simp
  obtain ⟨r1, r2⟩ := hbs b hb
  rw [padded, List.length_append, List.length_replicate] at hc
  have get : ∀ i, i < b.1+b.2.length → (bs.flatMap fun b => padded b.1 b.2).getD ((pre.flatMap fun b => padded b.1 b.2).length+i) false =
      if i < b.1 then false else b.2.getD (i-b.1) false := fun i hi => by
    rw [e, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [padded, List.length_append, List.length_replicate]; exact hi), padded]
    split
    · rename_i h; rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate, ite_eq_left h]; rfl
    · rename_i h; rw [List.getElem?_append_right (by simpa using h), List.length_replicate, ← List.getD_eq_getElem?_getD]
  have len : (pre.flatMap fun b => padded b.1 b.2).length+(b.1+b.2.length) ≤ (bs.flatMap fun b => padded b.1 b.2).length := by
    rw [e, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append, padded, List.length_append, List.length_replicate]; omega
  have hc1 : b.1 ≤ c := Nat.le_of_not_lt fun h => by rw [get c hc, ite_eq_left h] at h1; cases h1
  rw [get c hc, ite_eq_right (by omega)] at h1
  have white : ∀ s, b.2.getD (c-b.1+1+s) false = false := fun s => by
    by_cases hs : c-b.1+1+s < b.2.length
    · have := h2 s (by omega) (by omega)
      rw [show (pre.flatMap fun b => padded b.1 b.2).length+c+1+s = (pre.flatMap fun b => padded b.1 b.2).length+(c+1+s) by omega,
        get _ (by omega), ite_eq_right (by omega), show c+1+s-b.1 = c-b.1+1+s by omega] at this
      exact this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  refine ⟨by omega, b, hb, fun q hq => ?_⟩
  rw [fromLast_eq h1 white, show (pre.flatMap fun b => padded b.1 b.2).length+c-q = (pre.flatMap fun b => padded b.1 b.2).length+(c-q) by omega,
    get _ (by omega)]
  by_cases h : q ≤ c-b.1
  · rw [ite_eq_right (by omega), ite_eq_left h, show c-q-b.1 = c-b.1-q by omega]
  · rw [ite_eq_left (by omega), ite_eq_right h]

/-- A column that repeats the list has a period, `Gaps`, and every late black tick before `R` white ticks is the end of one of the blocks. -/
theorem of_word {c : Nat → Bool} {T N R : Nat} {bs : List (Nat × List Bool)} (hne : bs ≠ []) (h0 : 0 < R)
    (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N)
    (hT : ∀ t, T ≤ t → c t = (bs.flatMap fun b => padded b.1 b.2).getD ((t-T) % (bs.flatMap fun b => padded b.1 b.2).length) false) :
    ∃ P, 0 < P ∧ (∀ t, T ≤ t → c (t+P) = c t) ∧ Gaps c N R T ∧ (N ≤ R+1 → ∀ e, T ≤ e → c e = true → (∀ s, s < R → c (e+1+s) = false) →
      T+R ≤ e ∧ ∃ b, b ∈ bs ∧ ∀ q, q ≤ R → c (e-q) = fromLast b.2 q) := by
  obtain ⟨h1, h2, h3⟩ := gaps_list bs hbs
  have ends := @end_reads N R bs hbs
  generalize hw : (bs.flatMap fun b => padded b.1 b.2) = w at h1 h2 h3 hT ends
  have hwR : R ≤ w.length := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons b bs =>
      have := (hbs b (by simp)).1
      rw [← hw]; simp [padded]; omega
  have read : ∀ m a, a < w.length+R → c (T+w.length*m+a) = (w ++ List.replicate R false).getD a false := fun m a ha => by
    rw [hT _ (by omega), show T+w.length*m+a-T = a+w.length*m by omega, Nat.add_mul_mod_self_left]
    by_cases haw : a < w.length
    · rw [Nat.mod_eq_of_lt haw, app_left haw]
    · obtain ⟨s, rfl⟩ : ∃ s, a = w.length+s := ⟨a-w.length, by omega⟩
      rw [app_right, rep, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), ← app_left (b := List.replicate R false) (by omega),
        h1 s (by omega)]
  have place : ∀ t, T ≤ t → ∃ m a, a < w.length ∧ t = T+w.length*m+a := fun t ht =>
    ⟨(t-T)/w.length, (t-T)%w.length, Nat.mod_lt _ (by omega), by have := Nat.div_add_mod (t-T) w.length; omega⟩
  refine ⟨w.length, by omega, fun t ht => ?_, fun t ht hb => ?_, fun hN e he hb hs => ?_⟩
  · rw [hT _ (by omega), hT _ ht, show t+w.length-T = t-T+w.length by omega, Nat.add_mod_right]
  · obtain ⟨m, a, ha, rfl⟩ := place t ht
    rw [read m a (by omega)] at hb
    obtain ⟨l, hl, p, q, s⟩ := h3 a hb
    rw [List.length_append, List.length_replicate] at q
    refine ⟨l, hl, ?_, fun k hk => ?_⟩
    · rw [Nat.add_assoc, read m _ (by omega), p]
    · rw [show T+w.length*m+a+l+1+k = T+w.length*m+(a+l+1+k) by omega, read m _ (by omega), s k hk]
  · obtain ⟨m, a, ha, rfl⟩ := place e he
    rw [read m a (by omega), app_left ha] at hb
    obtain ⟨h, b, hm, f⟩ := ends hN ha hb fun s h h' => by
      have := hs s h
      rwa [show T+w.length*m+a+1+s = T+w.length*m+(a+1+s) by omega, read m _ (by omega), app_left h'] at this
    refine ⟨by omega, b, hm, fun q hq => ?_⟩
    rw [← f q hq, show T+w.length*m+a-q = T+w.length*m+(a-q) by omega, read m _ (by omega), app_left (by omega)]

/-- Every list of blocks `0^r u` with `|u| ≤ N` and `r ≥ R` is excluded, if no repeating column satisfies `Gaps` with `N` and `R`. -/
theorem excluded_of_gaps {N R : Nat} (no : ∀ {x : Nat → Int → Bool} {i lo : Int} {G : Int → Bool → Bool → Bool}, Row x i lo G →
      ∀ {T P : Nat}, 0 < P → (∀ t, T ≤ t → x (t+P) i = x t i) → Gaps (x · i) N R T → False) (h0 : 0 < R)
    (bs : List (Nat × List Bool)) (hne : bs ≠ []) (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N) :
    Excluded (bs.flatMap fun b => padded b.1 b.2) := fun x i _ _ r ⟨_, hT⟩ =>
  have ⟨_, hP, per, gaps, _⟩ := of_word (c := (x · i)) hne h0 hbs hT
  no r hP per gaps

private theorem split_last : ∀ l : List Bool, true ∈ l → ∃ k q, l = List.replicate k false ++ true :: q ∧ l.dropWhile (! ·) = true :: q
  | true :: l, _ => ⟨0, l, by simp, by simp⟩
  | false :: l, h => by
    obtain ⟨k, q, e, d⟩ := split_last l (by simpa using h)
    exact ⟨k+1, q, by rw [e, List.replicate_succ, List.cons_append], by simpa using d⟩

private theorem block_end {N R : Nat} {bs : List (Nat × List Bool)} (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N) {b : Nat × List Bool}
    (hb : b ∈ bs) (black : true ∈ b.2) :
    let w := bs.flatMap fun b => padded b.1 b.2
    let v := w ++ List.replicate R false
    ∃ a, a < w.length ∧ R ≤ a ∧ v.getD a false = true ∧ (∀ s, s < R → v.getD (a+1+s) false = false) ∧
      ∀ q, q ≤ R → v.getD (a-q) false = fromLast b.2 q := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem hb
  obtain ⟨k, c, hc, hd⟩ := split_last b.2.reverse (by simpa using black)
  have hu : b.2 = c.reverse ++ (true :: List.replicate k false) := by
    have := congrArg List.reverse hc
    simpa using this
  obtain ⟨h1, _, _⟩ := gaps_list post fun b hb => hbs b (by rw [e]; simp [hb])
  have hr := (hbs b hb).1
  intro w v
  generalize hrest : (post.flatMap fun b => padded b.1 b.2) ++ List.replicate R false = rest at h1
  generalize hp : (pre.flatMap fun b => padded b.1 b.2) = p
  have hv : v = (p ++ (List.replicate b.1 false ++ c.reverse)) ++ (true :: (List.replicate k false ++ rest)) := by
    simp only [v, w, e, List.flatMap_append, List.flatMap_cons, hp, ← hrest, show padded b.1 b.2 = List.replicate b.1 false ++ b.2 from rfl]
    conv => lhs; rw [hu]
    simp
  have hw : w.length = p.length+(b.1+(c.length+(1+k)))+(post.flatMap fun b => padded b.1 b.2).length := by
    simp only [w, e, List.flatMap_append, List.flatMap_cons, hp, show padded b.1 b.2 = List.replicate b.1 false ++ b.2 from rfl, List.length_append, List.length_replicate]
    have := congrArg List.length hu
    simp at this
    omega
  have hl : (p ++ (List.replicate b.1 false ++ c.reverse)).length = p.length+(b.1+c.length) := by simp
  refine ⟨p.length+(b.1+c.length), by omega, by omega, ?_, fun s hs => ?_, fun q hq => ?_⟩
  · rw [hv, ← hl, ← Nat.add_zero (List.length _), app_right]; rfl
  · rw [hv, ← hl, Nat.add_assoc, app_right, Nat.add_comm 1 s, List.getD_cons_succ]
    by_cases hk : s < k
    · rw [app_left (by simpa using hk), rep]
    · have := app_right (List.replicate k false) rest (s-k)
      rw [List.length_replicate, show k+(s-k) = s by omega] at this
      rw [this]; exact h1 _ (by omega)
  · rw [fromLast, hd]
    cases q with
    | zero => rw [Nat.sub_zero, hv, ← hl, ← Nat.add_zero (List.length _), app_right]; rfl
    | succ q =>
      rw [List.getD_cons_succ, hv, app_left (by rw [hl]; omega), show p.length+(b.1+c.length)-(q+1) = p.length+(b.1+c.length-(q+1)) by omega,
        app_right]
      by_cases hqc : q < c.length
      · have := app_right (List.replicate b.1 false) c.reverse (c.length-(q+1))
        rw [List.length_replicate, show b.1+(c.length-(q+1)) = b.1+c.length-(q+1) by omega] at this
        rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
        congr 2; omega
      · rw [app_left (by rw [List.length_replicate]; omega), rep, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- Every list of blocks `0^r u` with `|u| ≤ N` and `r ≥ R` is excluded, if no repeating column satisfies `Gaps` with `N` and `R` and has
late ends of the block `b`, for one block `b` of the list. -/
theorem excluded_of_one {N R : Nat} {bs : List (Nat × List Bool)} {b : Nat × List Bool} (hb : b ∈ bs) (black : true ∈ b.2)
    (no : ∀ {x : Nat → Int → Bool} {i lo : Int} {G : Int → Bool → Bool → Bool}, Row x i lo G →
      ∀ {T P : Nat}, 0 < P → (∀ t, T ≤ t → x (t+P) i = x t i) → Gaps (x · i) N R T →
        (∃ e, T+R ≤ e ∧ x e i = true ∧ (∀ s, s < R → x (e+1+s) i = false) ∧ ∀ q, q ≤ R → x (e-q) i = fromLast b.2 q) → False)
    (h0 : 0 < R) (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N) :
    Excluded (bs.flatMap fun b => padded b.1 b.2) := fun x i lo G r ⟨T, hT⟩ => by
  have hne : bs ≠ [] := fun h => by subst h; cases hb
  obtain ⟨a0, e1, e2, e3, e4, e5⟩ := block_end hbs hb black
  obtain ⟨h1, h2, h3⟩ := gaps_list bs hbs
  generalize hw : (bs.flatMap fun b => padded b.1 b.2) = w at h1 h2 h3 hT e1 e3 e4 e5
  have hwR : R ≤ w.length := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons b bs =>
      have := (hbs b (by simp)).1
      rw [← hw]; simp [padded]; omega
  have read : ∀ m a, a < w.length+R →
      x (T+w.length*m+a) i = (w ++ List.replicate R false).getD a false := fun m a ha => by
    rw [hT _ (by omega), show T+w.length*m+a-T = a+w.length*m by omega, Nat.add_mul_mod_self_left]
    by_cases haw : a < w.length
    · rw [Nat.mod_eq_of_lt haw, app_left haw]
    · obtain ⟨s, rfl⟩ : ∃ s, a = w.length+s := ⟨a-w.length, by omega⟩
      rw [app_right, rep, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), ← app_left (b := List.replicate R false) (by omega),
        h1 s (by omega)]
  refine no r (P := w.length) (T := T) (by omega) (fun t ht => ?_) (fun t ht hb => ?_) ⟨T+w.length*1+a0, by omega, ?_, fun s hs => ?_, fun q hq => ?_⟩
  · rw [hT _ (by omega), hT _ ht, show t+w.length-T = t-T+w.length by omega, Nat.add_mod_right]
  · have dm := Nat.div_add_mod (t-T) w.length
    have lt := Nat.mod_lt (t-T) (show 0 < w.length by omega)
    have ht' : t = T+w.length*((t-T)/w.length)+(t-T)%w.length := by omega
    generalize (t-T)/w.length = m at ht' dm
    generalize (t-T)%w.length = a at ht' dm lt
    subst ht'
    have hb : x (T+w.length*m+a) i = true := hb
    rw [read m a (by omega)] at hb
    obtain ⟨l, hl, p, q, s⟩ := h3 a hb
    rw [List.length_append, List.length_replicate] at q
    refine ⟨l, hl, ?_, fun k hk => ?_⟩
    · show x (T+w.length*m+a+l) i = true
      rw [Nat.add_assoc, read m _ (by omega), p]
    · show x (T+w.length*m+a+l+1+k) i = false
      rw [show T+w.length*m+a+l+1+k = T+w.length*m+(a+l+1+k) by omega, read m _ (by omega), s k hk]
  · rw [read 1 _ (by omega)]; exact e3
  · rw [show T+w.length*1+a0+1+s = T+w.length*1+(a0+1+s) by omega, read 1 _ (by omega)]; exact e4 s hs
  · rw [show T+w.length*1+a0-q = T+w.length*1+(a0-q) by omega, read 1 _ (by omega)]; exact e5 q hq

/-- Every list of blocks `0^r u` with `|u| ≤ N` and `r ≥ R` is excluded, if the neighbor is black for `7 n + 1` ticks before every block and `2 n ≥ N`. -/
theorem excluded_of_black {N n R : Nat} (hn : N ≤ 2*n) (hR : 2*n+1 ≤ R) (g : Black N R (7*n+1))
    (bs : List (Nat × List Bool)) (hne : bs ≠ []) (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N) :
    Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_of_gaps (fun r _ _ hP per gaps => not_gaps_of r g
    (fun hc b b' h h' _ h1 h2 _ => b.agree (j := n) (cost_le n).2 (D := 2*n) (by omega) hc b' h h' (b.soon hn (cost_le n).2 hR h) h1 h2) hP per gaps) (by omega) bs hne hbs

/-- **From `Clears` to an exclusion**, with `n = ⌈N / 2⌉`: the white runs must be long enough for every step of the climb. -/
theorem excluded_of_clears {N R H : Nat} {W : Nat → Nat} (hN : 0 < N) (hH : 2 ≤ H) (cl : ∀ k, 0 < k → k ≤ N → Clears k H (W k))
    (hR : ∀ m, 2*m < N → 2*m + W (N-2*m) + min (7*((N+1)/2)+1) (H+7*(m+1)) ≤ R) (hR' : 9*((N+1)/2)+2 ≤ R) (hH' : H ≤ R)
    (bs : List (Nat × List Bool)) (hne : bs ≠ []) (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N) :
    Excluded (bs.flatMap fun b => padded b.1 b.2) := by
  have g := black_climb (n := (N+1)/2) (by omega) hH cl hN hR hR' hH' (by omega) ((N+1)/2)
  rw [Nat.min_eq_left (by omega)] at g
  exact excluded_of_black (by omega) (by omega) g bs hne hbs

/-- **Linear white padding, long endings.** The same for all `N ≤ 1000000`, if every `r` is at least `12 N + 1357269`. -/
theorem excluded_long_blocks {N : Nat} (h0 : 0 < N) (hN : N ≤ 1000000) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → 12*N+1357269 ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_of_clears (H := 1066) (W := fun k => 12*k+1356196) h0 (by decide) (fun k _ hk => clears_far (by omega) (Nat.le_refl _))
    (fun m hm => by omega) (by omega) (by omega) bs hne hbs

/-- **Linear white padding, blocks of medium length.** The same for all `N ≤ 5770`, if every `r` is at least `44 N + 200`. -/
theorem excluded_medium_blocks {N : Nat} (hN : N ≤ 5770) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → 44*N+200 ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_of_gaps (fun r _ _ hP per gaps => not_gaps_of r (S := fun z E => Held z (7*((N+1)/2)+1) E)
    (.base fun b => b.held_of_edge (n := (N+1)/2) (by omega) (by omega) (by omega))
    (fun hc b b' h h' _ h1 h2 _ => b.agree (j := (N+1)/2) (cost_le _).2 (D := 2*((N+1)/2)) (by omega) hc b' h h'
      (b.soon (by omega) (cost_le _).2 (by omega) h) h1 h2) hP per gaps) (by omega) bs hne hbs

end Ruliology.CellularAutomata.Rule30LinearWhitePadding
