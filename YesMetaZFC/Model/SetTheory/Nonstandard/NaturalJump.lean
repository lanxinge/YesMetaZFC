import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

/-! # 模型内步长与外部有限次后继

对内部自然数 a ≤ b，用模型的加法图读出从 a 到 b 的步长。
外部恰走 k 次后继能否到达 b，由这个步长是否是第 k 个数码决定。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

/-- 从给定起点出发，依次走宿主自然数指定的次数。 -/
noncomputable def Ns_steps_d (a : M.Domain) : Nat → M.Domain → Prop
  | 0, b => b = a
  | k + 1, b => ∃ c, Ns_steps_d a k c ∧ M.SuccessorOf b c

/-- 从非标准数倒走任意标准步数，仍有唯一的起点，且这个起点也是非标准数。 -/
theorem ns_back_l (K : M.Models KP) {ω b : M.Domain} (hw : M.IsOmega ω)
    (hb : M.mem b ω) (hn : ¬ Std_d b) (k : Nat) :
    ∃ a, M.mem a ω ∧ ¬ Std_d a ∧ Ns_steps_d a k b ∧
      ∀ x, Ns_steps_d x k b → x = a := by
  induction k generalizing b with
  | zero => exact ⟨b, hb, hn, rfl, fun _ h => h.symm⟩
  | succ k ih =>
    rcases omega_cases_l K hw hb with he | ⟨c, hc, hs⟩
    · exact (hn ⟨0, he⟩).elim
    · obtain_dep ⟨a, ha, hna, s, u⟩ := ih hc (fun h => hn ((std_succ_iff_l K.1 hs).mpr h))
      refine ⟨a, ha, hna, ⟨c, s, hs⟩, ?_⟩
      rintro x ⟨v, t, hv⟩
      have e := Structure.SuccessorOf.predecessor_eq K.1 (hw.members_areOrdinals K c hc) hs hv
      exact u x (e.symm ▸ t)

variable (Z : M.Models ZF) (I : 𝒞.Interpretation M)
include Z

/-- 任意序数起点处，外部走恰好 k 步当且仅当内部加法的右参数是数码 k。 -/
theorem ns_steps_iff_l {a b d : M.Domain} (ha : M.IsOrdinal a)
    (h : M.IsOrdinalAddition I b a d) (k : Nat) : Ns_steps_d a k b ↔ Num_d k d := by
  have ord {n : Nat} {e : M.Domain} (he : Num_d n e) : M.IsOrdinal e := by
    induction n generalizing e with
    | zero => exact Structure.IsOrdinal.of_no_members he
    | succ n ih =>
      obtain_dep ⟨v, hv, hs⟩ := he
      exact KP.successor_isOrdinal (ZF.modelsKP Z) (ih hv) hs
  have steps {n : Nat} {e y : M.Domain} (he : Num_d n e) :
      Ns_steps_d a n y ↔ M.IsOrdinalAddition I y a e := by
    induction n generalizing e y with
    | zero => exact (ZF.ordinalAddition_zero_iff Z I he).symm
    | succ n ih =>
      obtain_dep ⟨v, hv, hs⟩ := he
      rw [ZF.ordinalAddition_successor_iff Z I (ord hv) hs]
      exact exists_congr fun c => and_congr (ih (y := c) hv) Iff.rfl
  constructor
  · intro hs
    obtain ⟨e, he⟩ := num_exists_l (ZF.modelsKP Z) k
    have hd := ZF.ordinalAddition_right_injective Z I ha (ord he) h.right_isOrdinal
      ((steps he).mp hs) h
    exact hd ▸ he
  · exact fun hd => (steps hd).mpr h

/-- 到达自然数 b 的向上跳转恰好从 b 的闭初段出发，且步长唯一。 -/
theorem ns_distance_l {ω a b : M.Domain} (hw : M.IsOmega ω) (hb : M.mem b ω) :
    (a = b ∨ M.mem a b) ↔
      ∃ d, M.mem d ω ∧ M.IsOrdinalAddition I b a d ∧
        ∀ e, M.IsOrdinalAddition I b a e → e = d := by
  constructor
  · intro hab
    have ob := hw.members_areOrdinals (ZF.modelsKP Z) b hb
    rcases hab with rfl | lt
    · obtain_dep ⟨e, he, heω⟩ := hw.1.1
      have hz : M.IsOrdinalAddition I a a e := (ZF.ordinalAddition_zero_iff Z I he).mpr rfl
      exact ⟨e, heω, hz, fun c hc => ZF.ordinalAddition_right_injective Z I ob
        hc.right_isOrdinal hz.right_isOrdinal hc hz⟩
    · have oa := ob.mem lt
      obtain_dep ⟨d, hd, huniq⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z I oa ob lt
      have hdω : M.mem d ω := (ZF.ordinalAddition_right_eq_or_mem Z I oa hd.right_isOrdinal hd).elim
        (fun h => h.symm ▸ hb) (hw.transitive (ZF.modelsKP Z) b hb d)
      exact ⟨d, hdω, hd, huniq⟩
  · rintro ⟨d, _, hd, _⟩
    exact ZF.ordinalAddition_left_eq_or_mem Z I hd.right_isOrdinal hd

end YesMetaZFC.SetTheory.Internal
