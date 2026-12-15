import YesMetaZFC.Tactic.TableMem
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectPacketGraph

/-! # 有界数字与固定进位基数的接受和拒绝证书 -/
namespace YesMetaZFC.Automation.ObjectPacket
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem ProofT NatPacket IntrinsicQuotation
open ObjectHorn
set_option autoImplicit false

noncomputable def radix (wide : Bool) : Nat := if wide then 256 else 128
noncomputable def relation (wide : Bool) : Nat := if wide then 1 else 0

theoremₛ radix_pos (wide : Bool) : 0 < radix wide := by cases wide <;> decide

theoremₛ affine_rules (wide) : rulesFor rules (relation wide) =
    [affineBase (relation wide) (radix wide), affineStep (relation wide) (radix wide)] := by
  cases wide <;> rfl

theoremₛ accept_head (rule : Rule) (hRule : rule ∈ rules) (values : Fin rule.arity → Nat)
    (hVariables : ∀ i, i ∈ rule.head.variables)
    (hGuards : ∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values)
    (hPremises : ∀ premise, premise ∈ rule.premises → Acceptance rules (premise.eval values)) :
    Acceptance rules (rule.head.eval values) :=
  Acceptance.of_rule rule hRule values (fun i => rule.head.variable_le values (hVariables i)) hGuards hPremises

theoremₛ affine_accept (wide) (digit tail : Nat) (hDigit : digit < radix wide) :
    Acceptance rules (nodeValue (relation wide) [digit, tail, digit + radix wide * tail]) := by
  induction tail with
  | zero =>
    exact accept_head (affineBase (relation wide) (radix wide))
      (by cases wide <;> dsimp [relation, radix] <;> table_mem) (fun _ => digit)
      (by cases wide <;> decide) (List.forall_mem_singleton.mpr hDigit) nofun
  | succ tail ih =>
    have h := accept_head (affineStep (relation wide) (radix wide))
      (by cases wide <;> dsimp [relation, radix] <;> table_mem)
      (fun i : Fin 3 => [digit, tail, digit + radix wide * tail][i])
      (by cases wide <;> decide) nofun (List.forall_mem_singleton.mpr ih)
    simp only [affineStep, node, Expr.node_eval, Expr.addConst_eval, Expr.eval, List.map_cons, List.map_nil] at h
    change Acceptance rules (nodeValue (relation wide) [digit, tail + 1, (digit + radix wide * tail) + radix wide]) at h
    simpa [Nat.mul_succ, Nat.add_assoc] using h

/-- 数字范围和数值结果均纳入拒绝，不接受超出基数的非规范数字。 -/
theoremₛ affine_reject (wide) (digit tail output : Nat)
    (hBad : ¬ (digit < radix wide ∧ digit + radix wide * tail = output)) :
    Rejection rules (nodeValue (relation wide) [digit, tail, output]) := by
  induction tail using Nat.strongRecOn generalizing output with
  | ind tail ih =>
    refine_balance [Rejection.of_tagged heads_tagged]
    intro rule hRule values _ hHead hGuards
    rw [affine_rules] at hRule
    rcases List.mem_cons.mp hRule with rfl | hRule
    · dsimp only [affineBase] at values hHead hGuards ⊢
      have h := ((nodeValue_eq_iff _ _ [digit, tail, output] [values 0, 0, values 0]).mp hHead).2
      simp only [List.cons.injEq, and_true] at h
      have hGuard := hGuards (.var 0, .literal (radix wide)) List.mem_cons_self
      exact False.elim (hBad ⟨h.1.symm ▸ hGuard, by rw [h.2.1]; simpa using h.1.trans h.2.2.symm⟩)
    · have hRule := List.mem_singleton.mp hRule
      subst rule
      dsimp only [affineStep] at values hHead ⊢
      have hHead' : nodeValue (relation wide) [digit, tail, output] =
          nodeValue (relation wide) [values 0, values 1 + 1, values 2 + radix wide] := by
        simpa only [node, Expr.node_eval, List.map_cons, List.map_nil, Expr.eval, Expr.addConst_eval] using hHead
      have h := (nodeValue_eq_iff _ _ _ _).mp hHead' |>.2
      simp only [List.cons.injEq, and_true] at h
      refine ⟨node (n := 3) (relation wide) [.var 0, .var 1, .var 2] , List.mem_cons_self, ?_⟩
      change Rejection rules (nodeValue (relation wide) [values 0, values 1, values 2])
      rw [← h.1]
      apply ih (values 1) (by omega)
      intro hGood
      apply hBad
      refine ⟨hGood.1, ?_⟩
      rw [h.2.1, h.2.2, Nat.mul_succ, ← Nat.add_assoc, hGood.2]

/-! ## 规范 varint 前缀的正负规则证书 -/

theoremₛ list_bounds (values : List Nat) (upper : Nat) (h : ∀ v ∈ values, v ≤ upper) :
    ∀ i : Fin values.length, values[i] ≤ upper := fun i => h (values[i]) (List.mem_of_getElem rfl)

theoremₛ token_small_accept (n tail : Nat) (hn : n < 128) :
    Acceptance rules (nodeValue 2 [n, tail, n + 256 * tail]) := by
  exact accept_head tokenSmall (by table_mem) (fun i : Fin 3 => [n, tail, n + 256 * tail][i])
    (by decide) (List.forall_mem_singleton.mpr hn)
    (List.forall_mem_singleton.mpr (affine_accept true n tail (by dsimp [radix]; omega)))

theoremₛ token_large_accept (digit rest tail : Nat) (hDigit : digit < 128) (hRest : 0 < rest)
    (hRec : Acceptance rules (nodeValue 2 [rest, tail, token rest tail])) :
    Acceptance rules (nodeValue 2 [digit + 128 * rest, tail, digit + 128 + 256 * token rest tail]) := by
  let output := digit + 128 + 256 * token rest tail
  let root := nodeValue 2 [digit + 128 * rest, tail, output]
  have hN : digit + 128 * rest ≤ root := field_le 2 (by simp)
  have hTail : tail ≤ root := field_le 2 (by simp)
  have hOut : output ≤ root := field_le 2 (by simp)
  have hMid : token rest tail ≤ root := by dsimp [output] at hOut; omega
  exact Acceptance.of_rule tokenLarge (by table_mem)
    (fun i : Fin 6 => [digit + 128 * rest, tail, output, digit, rest, token rest tail][i])
    (list_bounds [digit + 128 * rest, tail, output, digit, rest, token rest tail] root (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hN, hTail, hOut, by omega, by omega, hMid⟩))
    (List.forall_mem_cons.mpr ⟨hRest, List.forall_mem_singleton.mpr hDigit⟩)
    (List.forall_mem_cons.mpr ⟨affine_accept false digit rest hDigit, List.forall_mem_cons.mpr
      ⟨hRec, List.forall_mem_singleton.mpr
        (affine_accept true (digit + 128) (token rest tail) (by dsimp [radix]; omega))⟩⟩)

theoremₛ token_accept (n tail) : Acceptance rules (nodeValue 2 [n, tail, token n tail]) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 128
    · rw [token_small n tail h]; exact token_small_accept n tail h
    · have hRest : 0 < n / 128 := by omega
      have hSmall : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      have hDigit : n % 128 < 128 := Nat.mod_lt _ (by decide)
      have hAccept := token_large_accept (n % 128) (n / 128) tail hDigit hRest (ih _ hSmall)
      have hValue := token_large (n % 128) (n / 128) tail hDigit hRest
      rw [Nat.mod_add_div] at hValue hAccept
      rwa [hValue]

theoremₛ token_reject (n tail output : Nat) (hBad : token n tail ≠ output) :
    Rejection rules (nodeValue 2 [n, tail, output]) := by
  induction n using Nat.strongRecOn generalizing tail output with
  | ind n ih =>
    refine_balance [Rejection.of_tagged heads_tagged]
    intro rule hRule values _ hHead hGuards
    rw [rulesFor_two] at hRule
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRule
    rcases hRule with rfl | rfl
    all_goals
      dsimp only [tokenSmall, tokenLarge] at values hHead hGuards ⊢
      simp only [node, Expr.node_eval, Expr.eval, List.map_cons, List.map_nil, nodeValue_eq_iff,
        List.cons.injEq, and_true, true_and] at hHead
      obtain ⟨rfl, rfl, rfl⟩ := hHead
    · have hn : values 0 < 128 := hGuards _ List.mem_cons_self
      rw [token_small _ _ hn] at hBad
      exact ⟨_, List.mem_cons_self, affine_reject true _ _ _ (fun h => hBad h.2)⟩
    · have hr : 0 < values 4 := hGuards _ List.mem_cons_self
      have hd : values 3 < 128 := hGuards _ (List.mem_cons_of_mem _ List.mem_cons_self)
      by_cases ha : values 3 + 128 * values 4 = values 0
      · by_cases ht : token (values 4) (values 1) = values 5
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
          rw [← ha, token_large _ _ _ hd hr, ht] at hBad
          exact affine_reject true (values 3 + 128) (values 5) (values 2) (fun h => hBad h.2)
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ih (values 4) (by omega) _ _ ht⟩
      · exact ⟨_, List.mem_cons_self, affine_reject false _ _ _ (fun h => ha h.2)⟩

end YesMetaZFC.Automation.ObjectPacket
