import YesMetaZFC.SetTheory.Descriptive.Game.GameShift
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Descriptive.Game.ClosedDeterminacy

/-! # 只在本方回合定义的实际策略

本方有限历史由原有限空间分离得到。已有全历史策略限制到该域后，
服从条件不变；空字母表没有 II 回合历史，空图便是实际 II 策略。
最后的策略构造只在元层保留任意对局性质，不把该性质用于分离。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 策略的定义域恰为该玩家负责的全部内部有限历史。 -/
noncomputable def Gm_turns_d (I : kpair_convention_l.Interpretation M) (b : Bool)
    (ω A F O : M.Domain) : Prop :=
  ∀ s, M.mem s O ↔ M.mem s F ∧ ∃ n, M.mem n ω ∧ Fn0_d n A s ∧ Gm_turn_d I b ω n

noncomputable def Gm_strategy_d (I : kpair_convention_l.Interpretation M) (b : Bool)
    (ω A F σ : M.Domain) : Prop := ∃ O, Gm_turns_d I b ω A F O ∧ Fn0_d O A σ

/-- 分离只读取有限历史的实际长度和回合，不涉及任何收益性质。 -/
theoremₛ gm_turns_l (hZF : M.Models ZF) (b : Bool) (ω A F : M.Domain) :
    ∃ O, Gm_turns_d (kp_pair_l (ZF.modelsKP hZF)) b ω A F O := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtainₛ O, read := ⟪s ∈ F | ∃ n ∈ ω, Fn0_d(n, A, s) ∧ Gm_turn_d[b] (ω, n)⟫ using I
  exact ⟨O,read⟩

/-- 实际全策略的本方限制只需 KP 的有界图分离。 -/
theoremₛ Gm_turns_d.restrict_l (hKP : M.Models KP)
    {b} {ω A F O σ}
    (turns : Gm_turns_d (kp_pair_l hKP) b ω A F O) (full : Fn0_d F A σ) :
    ∃ τ, Fn0_d O A τ ∧ M.IsRestrictionOf (kp_pair_l hKP) τ σ O := by
  obtain ⟨τ,read⟩ := res0_exists_l hKP σ O A
  have cut := res0_restriction_l hKP full read
  exact ⟨τ,fn0_of_function_l hKP (cut.isSetFunctionFromTo (fn0_function_l hKP full)
    (fun s hs => ((turns s).mp hs).1)),cut⟩

/-- 对实际无限对局，删去非本方回合的策略值完全不改变服从条件。 -/
theoremₛ Gm_turns_d.follows_l (hKP)
    .. {ω A F O σ τ f}
    (turns) (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l hKP) ω A F) (input : Fn0_d ω A f)
    (cut : M.IsRestrictionOf (kp_pair_l hKP) τ σ O) :
    Gm_follows_d (kp_pair_l hKP) b ω τ f ↔ Gm_follows_d (kp_pair_l hKP) b ω σ f := by
  constructor
  · intro follows n hn own s rest a point
    exact ((cut.2 s a).mp (follows n hn own s rest a point)).2
  · intro follows n hn own s rest a point
    have finite := rest.isSetFunctionFromTo (fn0_function_l hKP input) (hw.transitive hKP n hn)
    have hs : M.mem s O := (turns s).mpr
      ⟨(space s).mpr ⟨n,hn,finite⟩,n,hn,fn0_of_function_l hKP finite,own⟩
    exact (cut.2 s a).mpr ⟨hs,follows n hn own s rest a point⟩

/-- 空字母表的有限历史只能有空长度，因而没有 II 负责的回合。 -/
theoremₛ Gm_turns_d.empty_l (hZF) {ω A F e}
    (hw) (empty : ∀ a, ¬ M.mem a A) (he : ∀ s, ¬ M.mem s e) :
    Gm_turns_d (kp_pair_l (ZF.modelsKP hZF)) false ω A F e := by
  intro s
  refine ⟨fun hs => (he s hs).elim,?_⟩
  rintro ⟨_,n,_,fn,odd⟩
  have hn : ∀ i, ¬ M.mem i n := by
    intro i hi
    obtain_dep ⟨a,ha,_⟩ := fn.2.1 i hi
    balance [empty]
  exact (odd (gm_even_zero_l (kp_pair_l (ZF.modelsKP hZF)) hZF hw hn)).elim

/-- 空图在空本方域上是实际 II 策略，且不存在字母取值的无限输入。 -/
theoremₛ gm_ii_empty_l (hZF) {ω A F}
    (hw empty) :
    ∃ σ, Gm_strategy_d (kp_pair_l (ZF.modelsKP hZF)) false ω A F σ ∧
      ∀ f, ¬ Fn0_d ω A f := by
  obtain_dep ⟨e,he,heω⟩ := hw.1.1
  have fn : Fn0_d e A e := ⟨fun p hp => (he p hp).elim,
    fun s hs => (he s hs).elim,fun s hs => (he s hs).elim⟩
  refine ⟨e,⟨e,by balance [Gm_turns_d.empty_l] ,fn⟩,?_⟩
  intro f input
  obtain_dep ⟨a,ha,_⟩ := input.2.1 e heω
  balance [empty]

/-- 实际非空总策略构造自动给出任意字母表上的 II 策略，空集分支无需备用字母。 -/
theoremₛ gm_ii_strategy_l (hZF) {ω A F : M.Domain} {P : M.Domain → Prop}
    (hw) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω A F)
    (produce : ∀ a, M.mem a A → ∃ σ, Fn0_d F A σ ∧
      ∀ f, Fn0_d ω A f → Gm_follows_d (kp_pair_l (ZF.modelsKP hZF)) false ω σ f → P f) :
    ∃ σ, Gm_strategy_d (kp_pair_l (ZF.modelsKP hZF)) false ω A F σ ∧
      ∀ f, Fn0_d ω A f → Gm_follows_d (kp_pair_l (ZF.modelsKP hZF)) false ω σ f → P f := by
  classical
  by_cases inhabited : ∃ a, M.mem a A
  · obtain ⟨a,ha⟩ := inhabited
    obtain_dep ⟨σ,full,property⟩ := produce a ha
    obtain ⟨O,turns⟩ := gm_turns_l hZF false ω A F
    obtain_dep ⟨τ,fn,cut⟩ := turns.restrict_l (ZF.modelsKP hZF) full
    exact ⟨τ,⟨O,turns,fn⟩,fun f input follows => property f input
      ((turns.follows_l (ZF.modelsKP hZF) hw space input cut).mp follows)⟩
  · obtain_dep ⟨σ,strategy,none⟩ := gm_ii_empty_l (F := F) hZF hw (fun a ha => inhabited ⟨a,ha⟩)
    exact ⟨σ,strategy,fun f input _ => (none f input).elim⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 只定义在本方回合的策略全域化

`Gm_strategy_d` 的函数图只覆盖本方负责的有限历史。这里在其余历史上
填入一个固定字母，得到 scheduled game 所需的全域函数，并保留原图上的值。
-/
namespace YesMetaZFC.SetTheory.Descriptive

open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

theoremₛ Gm_strategy_d.totalize_l
    (hZF : M.Models ZF)
    {A F O σ a}
    (part : Fn0_d O A σ) (ha : M.mem a A) :
    ∃ τ, Fn0_d F A τ ∧
      ∀ h v, Rd_entry_d h v τ ↔ M.mem h F ∧
        ((M.mem h O ∧ Rd_entry_d h v σ) ∨ (¬ M.mem h O ∧ v = a)) := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have total h (hh : M.mem h F) : ∃ v, (M.mem h O ∧ Rd_entry_d h v σ) ∨ (¬ M.mem h O ∧ v = a) := by
    by_cases ho : M.mem h O
    · obtain_dep ⟨v, hv, hσ⟩ := (part.2.1 h ho)
      exact ⟨v, (Or.inl ⟨ho, hσ⟩)⟩
    · exact ⟨a, (Or.inr ⟨ho, rfl⟩)⟩
  have unique h (hh : M.mem h F) v w (hv : (M.mem h O ∧ Rd_entry_d h v σ) ∨ (¬ M.mem h O ∧ v = a))
      (hw : (M.mem h O ∧ Rd_entry_d h w σ) ∨ (¬ M.mem h O ∧ w = a)) : v = w := by
    rcases hv with ⟨hp, hv⟩ | ⟨hn, rfl⟩
    · rcases hw with ⟨_, hw⟩ | ⟨hn', _⟩
      · exact (fn0_function_l (ZF.modelsKP hZF) part).1.2 h v w hv hw
      · exact (hn' hp).elim
    · rcases hw with ⟨hp, _⟩ | ⟨_, rfl⟩
      · exact (hn hp).elim
      · rfl
  obtainₛ τ, fn, graph := ⟪h ∈ F ↦ v ∈ A | (h ∈ O ∧ Rd_entry_d(h, v, σ)) ∨ (h ∉ O ∧ v = a)⟫ using I
  case bound =>
    intro h v _ hv
    rcases hv with ⟨ho, hσ⟩ | ⟨_, rfl⟩
    · exact (part.bound_l hσ).2
    · exact ha
  refine ⟨τ, by balance [fn0_of_function_l] , fun h v => ?_⟩
  exact graph h v

end YesMetaZFC.SetTheory.Descriptive

/-! ## 本方回合策略到固定时序策略

将只在本方回合定义的 `Gm_strategy_d` 全域化，并在奇数时序上恢复同一服从关系。
该接口只处理策略域，不对收益集合作任何特殊假设。
-/
namespace YesMetaZFC.SetTheory.Descriptive

open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

theoremₛ Gm_strategy_d.to_cg_win_l
    (hZF : M.Models ZF)
    {ω A F J B W σ a : M.Domain}
    {P : M.Domain → Prop}
    (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω A F)
    (functions : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP hZF)) B ω A)
    (turns : ∀ n, M.mem n J ↔
      M.mem n ω ∧ Gm_even_d (kp_pair_l (ZF.modelsKP hZF)) ω n)
    (payoff : ∀ f, M.mem f W ↔ M.mem f B ∧ P f)
    (strategy : Gm_strategy_d (kp_pair_l (ZF.modelsKP hZF)) false ω A F σ)
    (produce : ∀ f, Fn0_d ω A f →
      Gm_follows_d (kp_pair_l (ZF.modelsKP hZF)) false ω σ f → ¬ P f)
    (ha : M.mem a A) :
    ∃ τ, Cg_win_d (kp_pair_l (ZF.modelsKP hZF)) false ω A F J B W τ := by
  obtain_dep ⟨O, turnsO, part⟩ := strategy
  obtain_dep ⟨τ, full, spec⟩ := Gm_strategy_d.totalize_l hZF part ha
  refine ⟨τ, full, ?_⟩
  intro f hf follows
  have input := fn0_of_function_l (ZF.modelsKP hZF) ((functions f).mp hf)
  have follow_eq :
      Cg_follows_d (kp_pair_l (ZF.modelsKP hZF)) false ω J τ f ↔
        Gm_follows_d (kp_pair_l (ZF.modelsKP hZF)) false ω σ f := by
    constructor
    · intro hg n hn hown s cut v point
      have finite := cut.isSetFunctionFromTo
        (fn0_function_l (ZF.modelsKP hZF) input)
        (hw.transitive (ZF.modelsKP hZF) n hn)
      have hsF := (space s).mpr ⟨n, hn, finite⟩
      have hodd : ¬ M.mem n J := by
        intro hnJ
        exact hown ((turns n).mp hnJ).2
      have hsO : M.mem s O := (turnsO s).mpr
        ⟨hsF, ⟨n, hn, by balance [fn0_of_function_l] , hown⟩⟩
      have hτ : Rd_entry_d s v τ := hg n hn hodd s cut v point
      rcases (spec s v).mp hτ with ⟨_, hσ | hdefault⟩
      · exact hσ.2
      · exact (hdefault.1 hsO).elim
    · intro hc n hn hodd s cut v point
      have finite := cut.isSetFunctionFromTo
        (fn0_function_l (ZF.modelsKP hZF) input)
        (hw.transitive (ZF.modelsKP hZF) n hn)
      have hsF := (space s).mpr ⟨n, hn, finite⟩
      have hodd' : ¬ M.mem n J := by
        simpa only [Bool.false_eq_true, ↓reduceIte] using hodd
      have own : Gm_turn_d (kp_pair_l (ZF.modelsKP hZF)) false ω n := by
        change ¬ Gm_even_d (kp_pair_l (ZF.modelsKP hZF)) ω n
        intro even
        exact hodd' ((turns n).mpr ⟨hn, even⟩)
      have hsO : M.mem s O := (turnsO s).mpr
        ⟨hsF, ⟨n, hn, by balance [fn0_of_function_l] , own⟩⟩
      have hσ : Rd_entry_d s v σ := by balance [hc n]
      exact (spec s v).mpr ⟨hsF, Or.inl ⟨hsO, hσ⟩⟩
  intro hW
  exact (produce f input (follow_eq.mp follows)) ((payoff f).mp hW).2

end YesMetaZFC.SetTheory.Descriptive
