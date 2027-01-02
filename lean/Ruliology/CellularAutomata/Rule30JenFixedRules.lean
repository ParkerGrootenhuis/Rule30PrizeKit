module

public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Jen's theorem with one fixed rule per cell

Jen's argument for Rule 30 (`Rule30Jen.jen`) uses little of the rule. Here every cell may have a rule of its own.

* `jen`: let every cell left of `k` have its own fixed rule, and let the cells up to `j < k` add their left neighbor to something. If the leftmost black cell moves left by one
  cell in every tick, then the columns `j` and `k` are not both eventually periodic. Nothing is assumed about the cells from `k` on.
* `neighbors`: the case of two neighboring columns. The rules may also change with the tick, if they repeat from some tick on.
* `between`: if two columns repeat and the cells between them have fixed rules, then the column right of the first one repeats too.

**Proof.** The strip between two repeating columns is a finite machine with repeating inputs, so it repeats as well (`between`). Two neighboring columns that repeat make all
columns left of them repeat, with the same period and from the same tick on. But far to the left the edge reaches a column later than that.

Source: E. Jen, *Global properties of cellular automata*, J. Stat. Phys. 43 (1986) 219–242, for Jen's argument.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30JenFixedRules

open Rule30Jen (EventuallyPeriodic periodic_mul common_period pigeonhole)

/-- **Two neighboring columns.** Up to cell `K` every cell adds its left neighbor to some function of itself, its right neighbor, its place and the tick, and these functions
repeat with the tick from some tick on. If the leftmost black cell moves left by one cell in every tick, then no two neighboring columns up to `K + 1` are both eventually
periodic. -/
theorem neighbors {x : Nat → Int → Bool} {G : Nat → Int → Bool → Bool → Bool} {K e : Int}
    (step : ∀ t p, p ≤ K → x (t+1) p = xor (x t (p-1)) (G t p (x t p) (x t (p+1))))
    {S Q : Nat} (hQ : 0 < Q) (loop : ∀ p a b t, S ≤ t → G (t+Q) p a b = G t p a b)
    (edge : ∀ t : Nat, x t (e-t) = true ∧ ∀ p, p < e-t → x t p = false) {p : Int} (hp : p ≤ K)
    (h0 : EventuallyPeriodic fun t => x t p) (h1 : EventuallyPeriodic fun t => x t (p+1)) : False := by
  obtain ⟨T, P, hP, c0, c1⟩ := common_period h0 h1
  have g : ∀ p a b t, S + T ≤ t → G (t+P*Q) p a b = G t p a b := fun p a b t ht => periodic_mul (f := fun t => G t p a b) (loop p a b) P t (by omega)
  have all : ∀ n : Nat, (∀ t, S + T ≤ t → x (t+P*Q) (p-n) = x t (p-n)) ∧ ∀ t, S + T ≤ t → x (t+P*Q) (p-n+1) = x t (p-n+1) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.mul_comm P Q, show p - ((0 : Nat):Int) = p by omega]
      exact ⟨fun t ht => periodic_mul (f := fun t => x t p) c0 Q t (by omega), fun t ht => periodic_mul (f := fun t => x t (p+1)) c1 Q t (by omega)⟩
    | succ n ih =>
      rw [show p - ((n+1 : Nat):Int) = p-n-1 by omega, show p-n-1+1 = p-n by omega]
      refine ⟨fun t ht => ?_, ih.1⟩
      have s := step t (p-n) (by omega)
      have s' := step (t+P*Q) (p-n) (by omega)
      rw [show t+P*Q+1 = t+1+P*Q by omega, ih.1 (t+1) (by omega), ih.1 t ht, ih.2 t ht, g _ _ _ t ht, s] at s'
      exact (Bool.xor_left_inj.1 s').symm
  obtain ⟨n, t, hn, ht⟩ : ∃ n t : Nat, p - n = e - t ∧ S + T + P*Q ≤ t :=
    ⟨(p-e).toNat + S + T + P*Q, (e-p).toNat + S + T + P*Q, by omega, by omega⟩
  have := (all n).1 (t-P*Q) (by omega)
  have pos := Nat.mul_pos hP hQ
  rw [show t-P*Q+P*Q = t by omega, hn, (edge t).1, (edge (t-P*Q)).2 _ (by omega)] at this
  cases this

/-- **Between two columns that repeat everything repeats**, if the cells between them follow fixed rules. -/
theorem between {x : Nat → Int → Bool} {F : Int → Bool → Bool → Bool → Bool} {j k : Int} (hjk : j+1 < k)
    (step : ∀ t p, j < p → p < k → x (t+1) p = F p (x t (p-1)) (x t p) (x t (p+1)))
    (hj : EventuallyPeriodic fun t => x t j) (hk : EventuallyPeriodic fun t => x t k) : EventuallyPeriodic fun t => x t (j+1) := by
  obtain ⟨T, P, hP, pj, pk⟩ := common_period hj hk
  obtain ⟨a, b, hab, -, he⟩ := pigeonhole (k-j-1).toNat (fun q => (List.range (k-j-1).toNat).map fun i : Nat => x (T+q*P) (j+1+i)) fun _ => by simp
  have he := List.map_inj_left.1 he
  have le : a*P ≤ b*P := Nat.mul_le_mul_right _ (by omega)
  have far : ∀ t, T+b*P+t = T+a*P+t+(b-a)*P := fun t => by rw [Nat.sub_mul]; omega
  have ends : ∀ t p, p = j ∨ p = k → x (T+b*P+t) p = x (T+a*P+t) p := fun t p hp => by
    rw [far]; rcases hp with rfl | rfl
    · exact periodic_mul (f := fun t => x t p) pj _ _ (by omega)
    · exact periodic_mul (f := fun t => x t p) pk _ _ (by omega)
  have key : ∀ t p, j ≤ p → p ≤ k → x (T+b*P+t) p = x (T+a*P+t) p := by
    intro t
    induction t with
    | zero =>
      intro p h1 h2
      by_cases e : p = j ∨ p = k
      · exact ends 0 p e
      · have := he (p-j-1).toNat (List.mem_range.2 (by omega))
        rw [show j+1+(((p-j-1).toNat : Nat):Int) = p by omega] at this
        exact this.symm
    | succ t ih =>
      intro p h1 h2
      by_cases e : p = j ∨ p = k
      · exact ends _ p e
      · rw [← Nat.add_assoc, ← Nat.add_assoc, step _ p (by omega) (by omega), step _ p (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega),
          ih _ (by omega) (by omega)]
  refine ⟨T+a*P, (b-a)*P, Nat.mul_pos (by omega) hP, fun t ht => ?_⟩
  have := key (t-(T+a*P)) (j+1) (by omega) (by omega)
  rw [far, show T+a*P+(t-(T+a*P)) = t by omega] at this
  exact this

/-- **Jen's theorem, general form.** Let every cell left of `k` have its own fixed rule, and let the cells up to `j < k` add their left neighbor to something. If the leftmost
black cell moves left by one cell in every tick, then the columns `j` and `k` are not both eventually periodic. -/
theorem jen {x : Nat → Int → Bool} {F : Int → Bool → Bool → Bool → Bool} {e j k : Int} (hjk : j < k)
    (step : ∀ t p, p < k → x (t+1) p = F p (x t (p-1)) (x t p) (x t (p+1))) (additive : ∀ p, p ≤ j → ∀ l a b, F p l a b = xor l (F p false a b))
    (edge : ∀ t : Nat, x t (e-t) = true ∧ ∀ p, p < e-t → x t p = false)
    (h0 : EventuallyPeriodic fun t => x t j) (h1 : EventuallyPeriodic fun t => x t k) : False := by
  have next : EventuallyPeriodic fun t => x t (j+1) := by
    by_cases e : k = j+1
    · rwa [e] at h1
    · exact between (by omega) (fun t p _ hp => step t p hp) h0 h1
  exact neighbors (K := j) (S := 0) (Q := 1) (G := fun _ p a b => F p false a b) (fun t p hp => by rw [step t p (by omega), additive p hp]) (by omega)
    (fun _ _ _ _ _ => rfl) edge (Int.le_refl j) h0 next

end Ruliology.CellularAutomata.Rule30JenFixedRules
