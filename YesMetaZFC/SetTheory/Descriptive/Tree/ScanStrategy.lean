import YesMetaZFC.SetTheory.Descriptive.Game.ClosedDeterminacy
import YesMetaZFC.SetTheory.Descriptive.Demand.InputIteration
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 最小编号驱动的三步响应表

先落下枚举中的最小合法请求，再读取 I 的回答，最后按原时序读取 I 的实数
走法或对手输入。所有历史都返回同一有限历史空间中的实际后继。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Cg_scan_step_d / cg_scan_step_m (ω X F J σ g K h x t) in M using hZF, I, hZF.1 :=
  ⟪∃ i a h₁ w h₂ n y, rd_entry0_sat_l(h, i, K) ∧ rd_entry0_sat_l(i, a, g) ∧ h₁ ∈ F ∧ fseq_end_sat_l(ω, h₁,
    h, a) ∧ rd_entry0_sat_l(h₁, w, σ) ∧ h₂ ∈ F ∧ fseq_end_sat_l(ω, h₂, h₁, w) ∧ Fn0_d(n, X, h₂) ∧ ((n ∈ J ∧
    rd_entry0_sat_l(h₂, y, σ)) ∨ (¬ n ∈ J ∧ Formula.satisfies_extensionalEq_iff_eq(y, x))) ∧ t ∈ F ∧
    fseq_end_sat_l(ω, t, h₂, y)⟫

theorem Cg_scan_step_d.unique_l {ω X F J σ g K h x t u : M.Domain}
    (fk : M.IsSetFunction I K) (fg : M.IsSetFunction I g) (fs : M.IsSetFunction I σ)
    (left : Cg_scan_step_d hZF ω X F J σ g K h x t) (right : Cg_scan_step_d hZF ω X F J σ g K h x u) : t = u := by
  obtain_dep ⟨i, a, h₁, w, h₂, n, y, ki, ga, _, e₁, sw, _, e₂, fn, own, _, et⟩ := left
  obtain_dep ⟨i', a', h₁', w', h₂', n', y', ki', ga', _, e₁', sw', _, e₂', fn', own', _, eu⟩ := right
  have eq := fk.2 h i' i ki' ki; subst i'
  have eq := fg.2 i a' a ga' ga; subst a'
  have eq := fseq_end_rebuild_l I hZF.1 e₁' e₁; subst h₁'
  have eq := fs.2 h₁ w' w sw' sw; subst w'
  have eq := fseq_end_rebuild_l I hZF.1 e₂' e₂; subst h₂'
  have eq := fn'.domain_eq_l hZF.1 fn; subst n'
  have eq : y = y' := by
    rcases own with ⟨hi, hy⟩ | ⟨hi, hy⟩ <;> rcases own' with ⟨hi', hy'⟩ | ⟨hi', hy'⟩
    · exact fs.2 h₂ y y' hy hy'
    · exact (hi' hi).elim
    · exact (hi hi').elim
    · exact hy.trans hy'.symm
  exact fseq_end_rebuild_l I hZF.1 et (eq.symm ▸ eu)

theorem cg_scan_step_exists_l {ω X F J σ g K h x : M.Domain} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω X F) (fk : Fn0_d F ω K) (fg : Fn0_d ω X g) (fs : Fn0_d F X σ)
    (hh : M.mem h F) (hx : M.mem x X) : ∃ t, Cg_scan_step_d hZF ω X F J σ g K h x t := by
  classical
  obtain_dep ⟨i, hi, ki⟩ := fk.2.1 h hh
  obtain_dep ⟨a, ha, ga⟩ := fg.2.1 i hi
  obtain_dep ⟨n₀, hn₀, fh⟩ := (space h).mp hh
  obtain_dep ⟨n₁, h₁, hn₁, fh₁, e₁⟩ := ZF.fseq_end_exists_l I hZF hw hn₀ fh ha
  have hh₁ := (space h₁).mpr ⟨n₁, hn₁, fh₁⟩
  obtain_dep ⟨w, hwX, sw⟩ := fs.2.1 h₁ hh₁
  obtain_dep ⟨n₂, h₂, hn₂, fh₂, e₂⟩ := ZF.fseq_end_exists_l I hZF hw hn₁ fh₁ hwX
  have hh₂ := (space h₂).mpr ⟨n₂, hn₂, fh₂⟩
  have output : ∃ y, M.mem y X ∧ ((M.mem n₂ J ∧ Rd_entry_d h₂ y σ) ∨ (¬ M.mem n₂ J ∧ y = x)) := by
    by_cases hi : M.mem n₂ J
    · obtain_dep ⟨y, hy, sy⟩ := fs.2.1 h₂ hh₂
      exact ⟨y, hy, Or.inl ⟨hi, sy⟩⟩
    · exact ⟨x, hx, Or.inr ⟨hi, rfl⟩⟩
  obtain_dep ⟨y, hy, own⟩ := output
  obtain_dep ⟨m, t, hm, ft, et⟩ := ZF.fseq_end_exists_l I hZF hw hn₂ fh₂ hy
  exact_pack ⟨t, i, a, h₁, w, h₂, n₂, y, ki, ga, hh₁, e₁, sw, hh₂, e₂,
    fn0_of_function_l (ZF.modelsKP hZF) fh₂, own, (space t).mpr ⟨m, hm, ft⟩, et⟩

structure Cg_scanner_d (ω A X F L J σ g K D T : M.Domain) : Prop where
  space : Fseq_space_d I ω X F
  enumeration : Fn0_d ω X g
  strategy : Fn0_d F X σ
  input : M.MemberSubset A X
  indices : Fn0_d F ω K
  product : M.IsCartesianProduct I D F A
  response : Fn0_d D F T
  least : ∀ h i, Rd_entry_d h i K →
    (∃ j a, M.mem j ω ∧ Rd_entry_d j a g ∧ Cg_admit_d hZF ω L h a) → Cg_scan_d hZF ω L g h i
  step : ∀ h x p t, (I).Codes p h x → Rd_entry_d p t T → Cg_scan_step_d hZF ω X F J σ g K h x t

/-- 一次构造最小编号表与实际三步响应函数，后续对局递归不再选择。 -/
theorem cg_scan_table_l {ω e A X F L J σ g : M.Domain} (hw : M.IsOmega ω) (he : ∀ x, ¬ M.mem x e)
    (space : Fseq_space_d I ω X F) (fg : Fn0_d ω X g) (fs : Fn0_d F X σ) (sub : M.MemberSubset A X) :
    ∃ K D T, Cg_scanner_d hZF ω A X F L J σ g K D T := by
  obtain_dep ⟨K, fk, least⟩ := cg_selector_l hZF (F := F) (L := L) (g := g) hw he
  obtain_dep ⟨D, prod⟩ := ZF.exists_cartesianProduct hZF I F A
  let ρ : Env M 7 := ⟨fun i => [ω, X, F, J, σ, g, K].get i, fun _ => ω⟩
  let φ : BinarySchema 7 := { code := closedₛ set[9] ⟪∃ h x, ⌜kpair0_m⌝ₚ(⌜(.bound 1 : Term 9)⌝ₛ, h, x) ∧
    ⌜cg_scan_step_m⌝ₚ(⌜(.bound 2 : Term 9)⌝ₛ, ⌜(.bound 3 : Term 9)⌝ₛ, ⌜(.bound 4 : Term 9)⌝ₛ,
      ⌜(.bound 5 : Term 9)⌝ₛ, ⌜(.bound 6 : Term 9)⌝ₛ, ⌜(.bound 7 : Term 9)⌝ₛ, ⌜(.bound 8 : Term 9)⌝ₛ,
      h, x, ⌜(.newest : Term 9)⌝ₛ)⟫ }
  have sat p t : φ.denote ρ p t ↔ ∃ h x, (I).Codes p h x ∧ Cg_scan_step_d hZF ω X F J σ g K h x t := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l hZF.1, cg_scan_step_sat_l hZF, Definitional.Term.eval_weaken]; rfl
  obtain_dep ⟨T, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := D) (target := F) (by
    intro p hp
    obtain_dep ⟨h, hh, x, hx, pair⟩ := (prod p).mp hp
    obtain_dep ⟨t, step⟩ := cg_scan_step_exists_l hZF hw space fk fg fs hh (sub x hx)
    exact ⟨t, (sat p t).mpr ⟨h, x, pair, step⟩⟩) (by
    intro p _ t u ht hu
    obtain_dep ⟨h, x, pair, step⟩ := (sat p t).mp ht
    obtain_dep ⟨h', x', pair', step'⟩ := (sat p u).mp hu
    obtain ⟨rfl, rfl⟩ := (I).injective pair pair'
    exact step.unique_l hZF (fn0_function_l (ZF.modelsKP hZF) fk).1
      (fn0_function_l (ZF.modelsKP hZF) fg).1 (fn0_function_l (ZF.modelsKP hZF) fs).1 step') (by
    intro p t _ ht
    obtain_dep ⟨_, _, _, step⟩ := (sat p t).mp ht
    obtain_dep ⟨i, a, h₁, w, h₂, n, y, _, _, _, _, _, _, _, _, _, mem, _⟩ := step
    exact mem)
  refine_pack ⟨K, D, T, space, fg, fs, sub, fk, prod, fn0_of_function_l (ZF.modelsKP hZF) fn, least, fun h x p t pair pt => ?_⟩
  obtain_dep ⟨h', x', pair', step⟩ := (sat p t).mp ((graph p t).mp pt).2
  obtain ⟨rfl, rfl⟩ := (I).injective pair pair'
  exact step

end YesMetaZFC.SetTheory.Descriptive

/-! ## 最小请求递归产生原有限历史策略

有限输入只在对手的奇数轮被读取。由确定响应表递归到当前轮，再读取第三步；
不属于原字母表的虚拟历史取固定默认字母，合法历史中的实际输出不受此约定影响。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Cg_scan_answer_d / cg_scan_answer_m (ω A F T e a s y) in M using hZF, I, hZF.1 :=
  ⟪∃ n H h p t z v, Formula.satisfies_isDomain_iff(n, s) ∧ Gi_d[false] (ω, F, T, e, a, s, H) ∧
    rd_entry0_sat_l(n, h, H) ∧ kpair0_sat_l(p, h, a) ∧ rd_entry0_sat_l(p, t, T) ∧ fseq_end_sat_l(ω, t, z,
    v) ∧ ((v ∈ A ∧ Formula.satisfies_extensionalEq_iff_eq(y, v)) ∨ (¬ v ∈ A ∧
    Formula.satisfies_extensionalEq_iff_eq(y, a)))⟫

theorem Cg_scanner_d.answer_l {ω A X F L J σ g K D T e a s n : M.Domain}
    (c : Cg_scanner_d hZF ω A X F L J σ g K D T) (hw : M.IsOmega ω) (he : ∀ x, ¬ M.mem x e)
    (ha : M.mem a A) (hn : M.mem n ω) (fs : M.IsSetFunctionFromTo I s n A) :
    ∃ y, Cg_scan_answer_d hZF ω A F T e a s y := by
  classical
  have heF := (c.space e).mpr ⟨e, num_mem_l hZF.1 hw (show Num_d 0 e from he), ds_empty_fun_l I he⟩
  obtain_dep ⟨H, run⟩ := gi_exists_l hZF (b := false) hw c.product c.response heF ha fs.1 (fun _ _ h => fs.output_mem_of_pairMember h)
  obtain_dep ⟨h, hh, nh⟩ := run.1.2.1 n hn
  obtain_dep ⟨p, pair⟩ := (I).total h a
  obtain_dep ⟨t, _, pt⟩ := c.response.2.1 p ((c.product p).mpr ⟨h, hh, a, ha, pair⟩)
  obtain_dep ⟨i, b, h₁, w, h₂, m, v, _, _, _, _, _, _, _, _, _, _, endt⟩ := c.step h a p t pair pt
  by_cases hv : M.mem v A
  · exact_pack ⟨v, n, H, h, p, t, h₂, v, fs.2.1, run, nh, pair, pt, endt, Or.inl ⟨hv, rfl⟩⟩
  · exact_pack ⟨a, n, H, h, p, t, h₂, v, fs.2.1, run, nh, pair, pt, endt, Or.inr ⟨hv, rfl⟩⟩

theorem cg_scan_answer_unique_l {ω A F T e a s x y : M.Domain} (hw : M.IsOmega ω)
    (ft : M.IsSetFunction I T) (fs : M.IsSetFunction I s)
    (hx : Cg_scan_answer_d hZF ω A F T e a s x) (hy : Cg_scan_answer_d hZF ω A F T e a s y) : x = y := by
  obtain_dep ⟨n, H, h, p, t, z, v, dom, run, nh, pair, pt, endt, output⟩ := hx
  obtain_dep ⟨n', H', h', p', t', z', v', dom', run', nh', pair', pt', endt', output'⟩ := hy
  have eq := dom'.eq hZF.1 dom; subst n'
  have eq := run.agree_l hZF hw ft fs run' (run.1.bound_l nh).1 (fun _ _ _ => Iff.rfl) h h' nh nh'
  subst h'
  have eq := (I).unique pair' pair; subst p'
  have eq := ft.2 p t' t pt' pt; subst t'
  have eq := (fseq_end_unique_l I hZF.1 endt' endt).2; subst v'
  rcases output with ⟨hv, eq⟩ | ⟨hv, eq⟩ <;> rcases output' with ⟨hv', eq'⟩ | ⟨hv', eq'⟩
  · exact eq.trans eq'.symm
  · exact (hv' hv).elim
  · exact (hv hv').elim
  · exact eq.trans eq'.symm

theorem Cg_scanner_d.strategy_l {ω A X F L J σ g K D T e a S : M.Domain}
    (c : Cg_scanner_d hZF ω A X F L J σ g K D T) (hw : M.IsOmega ω) (he : ∀ x, ¬ M.mem x e)
    (ha : M.mem a A) (space : Fseq_space_d I ω A S) : ∃ τ, Fn0_d S A τ ∧
      ∀ s y, Rd_entry_d s y τ ↔ M.mem s S ∧ Cg_scan_answer_d hZF ω A F T e a s y := by
  let ρ : Env M 6 := ⟨fun i => [ω, A, F, T, e, a].get i, fun _ => ω⟩
  let φ : BinarySchema 6 := { code := closedₛ cg_scan_answer_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest }
  have sat s y : φ.denote ρ s y ↔ Cg_scan_answer_d hZF ω A F T e a s y := readₛ cg_scan_answer_sat_l hZF ..
  obtain_dep ⟨τ, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := S) (target := A) (by
    intro s hs
    obtain_dep ⟨n, hn, fs⟩ := (space s).mp hs
    obtain_dep ⟨y, hy⟩ := c.answer_l hZF hw he ha hn fs
    exact ⟨y, (sat s y).mpr hy⟩) (by
    intro s hs x y hx hy
    obtain_dep ⟨_, _, fs⟩ := (space s).mp hs
    exact cg_scan_answer_unique_l hZF hw (fn0_function_l (ZF.modelsKP hZF) c.response).1 fs.1
      ((sat s x).mp hx) ((sat s y).mp hy)) (by
    intro s y _ hy
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, output⟩ := (sat s y).mp hy
    exact output.elim (fun h => h.2.symm ▸ h.1) (fun h => h.2.symm ▸ ha))
  exact ⟨τ, fn0_of_function_l (ZF.modelsKP hZF) fn, fun s y => (graph s y).trans (and_congr_right fun _ => sat s y)⟩

/-- 完整对局与其有限前缀生成同一当前状态，策略值就是原三步响应的末项。 -/
theorem cg_scan_answer_prefix_l {ω A F T e a s f H n h p t z v y : M.Domain}
    (hw : M.IsOmega ω) (ft : M.IsSetFunction I T) (ff : M.IsSetFunction I f) (fd : M.IsDomainOf I ω f)
    (run : Gi_d hZF false ω F T e a f H) (cut : M.IsRestrictionOf I s f n)
    (nh : Rd_entry_d n h H) (pair : (I).Codes p h a) (pt : Rd_entry_d p t T)
    (endt : Fseq_end_d I ω t z v) (hv : M.mem v A) (answer : Cg_scan_answer_d hZF ω A F T e a s y) : y = v := by
  obtain_dep ⟨n', H', h', p', t', z', v', dom', run', nh', pair', pt', endt', output⟩ := answer
  have eq := dom'.eq hZF.1 (cut.isDomainOf fd (hw.transitive (ZF.modelsKP hZF) n (run.1.bound_l nh).1))
  subst n'
  have eq := run.prefix_l hZF hw ft ff run' (run.1.bound_l nh).1 cut h h' nh nh'; subst h'
  have eq := (I).unique pair' pair; subst p'
  have eq := ft.2 p t' t pt' pt; subst t'
  have eq := (fseq_end_unique_l I hZF.1 endt' endt).2; subst v'
  exact output.elim And.right (fun h => (h.1 hv).elim)

/-- 三步响应只追加历史，故任何较早轮的全部事件都保留到以后。 -/
theorem Cg_scanner_d.history_mono_l {b : Bool} {ω A X F L O σ g K D T r a f H : M.Domain}
    (c : Cg_scanner_d hZF ω A X F L O σ g K D T) (hw : M.IsOmega ω)
    (run : Gi_d hZF b ω F T r a f H) :
    ∀ n m h t, (M.mem n m ∨ n = m) → Rd_entry_d n h H → Rd_entry_d m t H → M.MemberSubset h t := by
  let φ : BinarySchema 0 := { code := closedₛ Formula.subset (.bound 1) .newest }
  have fn := fn0_function_l (ZF.modelsKP hZF) run.1
  have chain := ZF.rel_chain_l I hZF φ ⟨Fin.elim0, fun _ => H⟩ hw fn
    (fun _ _ _ _ _ _ xy yz z hz => yz z (xy z hz)) (by
      intro n m h t succ nh mt
      obtain_dep ⟨x, q, _, pair, qt⟩ := run.2.2 n m h t succ nh mt
      obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, e₁, _, _, e₂, _, _, _, e₃⟩ := c.step h x q t pair qt
      exact fun z hz => e₃.subset_l I z (e₂.subset_l I z (e₁.subset_l I z hz)))
  intro n m h t nm nh mt
  exact nm.elim (fun lt => chain n m h t lt nh mt) (fun eq => (fn.1.2 m h t (eq ▸ nh) mt) ▸ fun _ hz => hz)

end YesMetaZFC.SetTheory.Descriptive
