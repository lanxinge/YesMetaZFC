import YesMetaZFC.SetTheory.Pmax.Prep.MASuccCarrier
import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.DirectUnion
import YesMetaZFC.Model.Forcing.Order.GlobalDense
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # `MA_{ω₁}` 预备迭代扩张：任务解码、阶段反射与完整 `MA` 成立

在 `MABookkeeping` 与 `MAContinuum` 构造的决定迭代 `F, H`（长度 `sη = succ η`，终阶段 `(D_η, V_η)`）上，
对任意带有决定性稠密池 `D_pool ⊆ D_η`（如 `B_dec` 或后继重构 `D_dec = range(F_comp)`）且调度的任务族
`T_sp = Ma_task_space_d I ω K_sq D_pool`：
1. `ccc_subset_k_sq_tasks_l`：利用 `D_η` 的 ω-c.c. 与 `ccc_predense_l`，将扩张 `E_η = M[G_η]` 中任意
   关系子集 `T_sub ⊆ e_η(K_sq)` 均匀编码为地面模型任务 `F_task : K_sq → 𝒫^{≤ω}(D_pool)`；
2. `ma_task_union_bound_l`：利用 `η` 为正则基数（后继基数 `IsCardinalSuccessor I η κ` 由
   `ZFC.hartogs_regular_l` 自动正则）及极限阶段直接并刻画 `row_limit_union_l`，把不超过 `κ` 个
   任务出现的所有条件共同界入某早期阶段 `B_γ`（`γ ∈ η`）；
3. `ma_stage_pull_generic_l`：将迭代步 `α > γ` 处的阶段泛型 `G_α = First_generic_d` 识别为
   `Pull_generic_d M G_emb_α G_η`，构造完全保持 Ground 检查名称的注入嵌入 `ι : E_α ↪ E_η`，
   把 `E_η` 中 `e_η(κ)` 上预序的 ω-c.c. 反射到 `E_α` 中的 `(e_α κ, V_dec)`；
4. `ma_decided_forces_ma_l`：通过 `ma_succ_from_kappa_carrier_l` 归约后继基数 `MA`，
   并在 `E_η` 中直接构造诱导自第二阶段泛型 `H_step` 的滤子，证成 `Ma_d E_η J_η (e_η ω) (e_η η)`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

section TaskExtraction

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate force_cond_pool_native_d / force_cond_pool_m (D_η V_η G_pair t_sub D_pool u q) in M using I satisfies force_cond_pool_native_sat_l :=
  ⟪q ∈ D_pool ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, D_η) ∧ ∃ x7, Formula.satisfies_orderedPairMem_iff(u, x7, G_pair) ∧
    mem_force_sat_l(D_η, V_η, D_η, q, x7, t_sub)⟫

end

private theorem force_cond_pool_sat_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d)
    (D_η V_η G_pair t_sub D_pool u q : Term d) :
    Formula.satisfies ρ (force_cond_pool_m D_η V_η G_pair t_sub D_pool u q) ↔
      M.mem (q.eval ρ) (D_pool.eval ρ) ∧ q.eval ρ ≠ D_η.eval ρ ∧
      ∃ g, M.PairMember I (u.eval ρ) g (G_pair.eval ρ) ∧
        Mem_force_d M (D_η.eval ρ) (V_η.eval ρ) (D_η.eval ρ) (q.eval ρ) g (t_sub.eval ρ) := by
  simp only [force_cond_pool_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hE,
    Formula.satisfies_exists_iff, Formula.satisfies_orderedPairMem_iff I,
    mem_force_sat_l M hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate ccc_task_fiber_native_d / ccc_task_fiber_m (ω D_η V_η G_pair t_sub D_pool u W) in M using I satisfies ccc_task_fiber_native_sat_l :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(W, ω) ∧ (∀ x8 ∈ W, force_cond_pool_sat_l(D_η, V_η, G_pair, t_sub, D_pool, u, x8)) ∧
    ∀ x9 ∈ D_η, (∃ x10, force_cond_pool_sat_l(D_η, V_η, G_pair, t_sub, D_pool, u, x10) ∧
    cmp_sat_l(D_η, V_η, D_η, x9, x10)) → ∃ x11 ∈ W, cmp_sat_l(D_η, V_η, D_η, x9, x11)⟫

end

private theorem ccc_task_fiber_sat_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d)
    (ω D_η V_η G_pair t_sub D_pool u W : Term d) :
    Formula.satisfies ρ (ccc_task_fiber_m ω D_η V_η G_pair t_sub D_pool u W) ↔
      M.CardinalLessOrEqual I (W.eval ρ) (ω.eval ρ) ∧
      (∀ q, M.mem q (W.eval ρ) → M.mem q (D_pool.eval ρ) ∧ q ≠ D_η.eval ρ ∧
        ∃ g, M.PairMember I (u.eval ρ) g (G_pair.eval ρ) ∧
          Mem_force_d M (D_η.eval ρ) (V_η.eval ρ) (D_η.eval ρ) q g (t_sub.eval ρ)) ∧
      (∀ p, M.mem p (D_η.eval ρ) →
        (∃ a, (M.mem a (D_pool.eval ρ) ∧ a ≠ D_η.eval ρ ∧
            ∃ g, M.PairMember I (u.eval ρ) g (G_pair.eval ρ) ∧
              Mem_force_d M (D_η.eval ρ) (V_η.eval ρ) (D_η.eval ρ) a g (t_sub.eval ρ)) ∧
          Cmp_d M (D_η.eval ρ) (V_η.eval ρ) (D_η.eval ρ) p a) →
        ∃ q, M.mem q (W.eval ρ) ∧ Cmp_d M (D_η.eval ρ) (V_η.eval ρ) (D_η.eval ρ) p q) := by
  simp only [ccc_task_fiber_m, Formula.satisfies_conj_iff,
    Formula.satisfies_cardinalLessOrEqual_iff I hE, Formula.satisfies_forallMem_iff,
    force_cond_pool_sat_l hE I, Formula.satisfies_imp_iff, Formula.satisfies_exists_iff,
    cmp_sat_l M hE, Formula.satisfies_existsMem_iff, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate hit_task_native_d / hit_task_m (D_η V_η G_pair t_sub D_pool u W r) in M using I satisfies hit_task_native_sat_l :=
  ⟪(∃ x8 ∈ W, entry_sat_l(r, x8, V_η)) ∨ ∀ x9 ∈ D_η, force_cond_pool_sat_l(D_η, V_η, G_pair, t_sub, D_pool, u, x9) →
    ¬ cmp_sat_l(D_η, V_η, D_η, r, x9)⟫

end

private theorem hit_task_sat_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d)
    (D_η V_η G_pair t_sub D_pool u W r : Term d) :
    Formula.satisfies ρ (hit_task_m D_η V_η G_pair t_sub D_pool u W r) ↔
      (∃ q, M.mem q (W.eval ρ) ∧ Entry_d M (r.eval ρ) q (V_η.eval ρ)) ∨
      (∀ a, M.mem a (D_η.eval ρ) →
        (M.mem a (D_pool.eval ρ) ∧ a ≠ D_η.eval ρ ∧
          ∃ g, M.PairMember I (u.eval ρ) g (G_pair.eval ρ) ∧
            Mem_force_d M (D_η.eval ρ) (V_η.eval ρ) (D_η.eval ρ) a g (t_sub.eval ρ)) →
        ¬ Cmp_d M (D_η.eval ρ) (V_η.eval ρ) (D_η.eval ρ) (r.eval ρ) a) := by
  simp only [hit_task_m, Formula.satisfies_disj_iff, Formula.satisfies_existsMem_iff,
    entry_sat_l M hE, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    force_cond_pool_sat_l hE I, Formula.satisfies_neg_iff, cmp_sat_l M hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

/-- 在 ω-c.c. 偏序 `(D_η, V_η)` 上，用 `ccc_predense_l` 将扩张内任意 `T_sub` 在 `e_η(K_sq)` 上的成员关系
均匀解码为面向稠密池 `D_pool` 的任务 `F_task : K_sq → 𝒫^{≤ω}(D_pool)`。 -/
theorem ccc_subset_k_sq_tasks_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ e₀ K_sq P_chk G_pair D_η V_η D_pool : M.Domain}
    {G_η : M.Domain → Prop}
    (O : Cond_order_d M D_η V_η D_η) (hGη : Generic_d M D_η V_η D_η G_η)
    (_he₀ : ∀ x, ¬ M.mem x e₀)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      e₀ κ K_sq P_chk G_pair)
    (hCCCη : Ccc_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      ω D_η V_η D_η)
    (hPoolSub : M.MemberSubset D_pool D_η)
    (hPoolDense : ∀ p, M.mem p D_η → ∃ q, M.mem q D_pool ∧ Entry_d M q p V_η)
    (e_η : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).Domain)
    (hv_η : ∀ a s, Check_d M e₀ a s → Qval_d M D_η V_η D_η G_η s (e_η a))
    (T_sub : (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).Domain) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
    let E := extension_l M hZF D_η V_η D_η G_η
    ∃ F_task, Ma_task_d I ω K_sq D_pool F_task ∧
      ∀ u, M.mem u K_sq → (E.mem (e_η u) T_sub ↔ ∃ W q, M.PairMember I u W F_task ∧ M.mem q W ∧ G_η q) := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  let E := extension_l M hZF D_η V_η D_η G_η
  obtain_dep ⟨t_sub, _, ht_val⟩ := value_name_l (R := V_η) (z := D_η) (U := G_η) T_sub
  obtain_dep ⟨PowP, hPowP⟩ := ZF.exists_powerSet hZF D_pool
  let ρT : Env M 6 := (((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push D_η).push V_η).push G_pair).push t_sub).push D_pool
  let φT : BinarySchema 6 := {
    code := closedₛ ccc_task_fiber_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφT u W : φT.denote ρT u W ↔
      M.CardinalLessOrEqual I W ω ∧
      (∀ q, M.mem q W → M.mem q D_pool ∧ q ≠ D_η ∧
        ∃ g, M.PairMember I u g G_pair ∧ Mem_force_d M D_η V_η D_η q g t_sub) ∧
      (∀ p, M.mem p D_η →
        (∃ a, (M.mem a D_pool ∧ a ≠ D_η ∧
            ∃ g, M.PairMember I u g G_pair ∧ Mem_force_d M D_η V_η D_η a g t_sub) ∧
          Cmp_d M D_η V_η D_η p a) →
        ∃ q, M.mem q W ∧ Cmp_d M D_η V_η D_η p q) := by
    simp only [schema_eval, φT, ρT]
    exact ccc_task_fiber_sat_l hZF.1 I ((ρT.push u).push W)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F_task, hF_fn, hF_spec⟩ := ZFC.uniformize_formula_l I hZFC φT ρT (X := K_sq) (Y := PowP) (by
    intro u huK
    obtain_dep ⟨g, _, hug⟩ := hPair.2.2.1.1.1.2.2 u huK
    let ρA : Env M 5 := ((((⟨fun _ => D_η, fun _ => D_η⟩ : Env M 1).push V_η).push G_pair).push t_sub).push u
    let φA : UnarySchema 5 := {
      code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 5)))
        (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 4))
          (mem_force_m (.bound 6) (.bound 5) (.bound 6) (.bound 1) .newest (.bound 3)))) }
    obtain_dep ⟨A_u, hA_u⟩ := ZF.separation_exists_d hZF φA ρA D_pool
    have specA a : M.mem a A_u ↔ M.mem a D_pool ∧ a ≠ D_η ∧
        ∃ g', M.PairMember I u g' G_pair ∧ Mem_force_d M D_η V_η D_η a g' t_sub := by
      refine (hA_u a).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φA, ρA, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff,
        Formula.satisfies_orderedPairMem_iff I, mem_force_sat_l M hZF.1,
        Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨W, hWA, hWle, hWpred⟩ := ccc_predense_l O hZFC hCCCη (A := A_u) (fun q hq => by
      obtain_dep ⟨hqP, hqne, _⟩ := (specA q).mp hq
      exact ⟨hPoolSub q hqP, hqne⟩)
    refine ⟨W, (hPowP W).mpr fun q hq => ((specA q).mp (hWA q hq)).1, (hφT u W).mpr ⟨hWle, ?_, ?_⟩⟩
    · intro q hq
      exact (specA q).mp (hWA q hq)
    · intro p hp ⟨a, ha, hpa⟩
      exact hWpred p hp ⟨a, (specA a).mpr ha, hpa⟩)
  refine ⟨F_task, ⟨hF_fn.1, hF_fn.2.1, fun u W huW => ?_⟩, fun u huK => ?_⟩
  · obtain_dep ⟨hWle, hWq, _⟩ := (hφT u W).mp (hF_spec u W huW)
    exact ⟨fun q hq => (hWq q hq).1, hWle⟩
  · obtain_dep ⟨W, _, huW⟩ := hF_fn.2.2 u huK
    obtain_dep ⟨_, hWq, hWpred⟩ := (hφT u W).mp (hF_spec u W huW)
    obtain_dep ⟨g, _, hug⟩ := hPair.2.2.1.1.1.2.2 u huK
    have hug_chk : Check_d M e₀ u g := ((hPair.2.2.2 u g).mp hug).2
    have hge : Qval_d M D_η V_η D_η G_η g (e_η u) := hv_η u g hug_chk
    constructor
    · intro huT
      obtain_dep ⟨p, hpG, hpf⟩ := (qval_mem_forcing_l O hZF hGη hge ht_val).mpr huT
      let ρH : Env M 6 := (((((⟨fun _ => D_η, fun _ => D_η⟩ : Env M 1).push V_η).push G_pair).push t_sub).push D_pool).push u
      let φH : UnarySchema 7 := {
        code := closedₛ hit_task_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
      obtain_dep ⟨D_hit, hD_hit⟩ := ZF.separation_exists_d hZF φH (ρH.push W) D_η
      have specHit r : M.mem r D_hit ↔ M.mem r D_η ∧
          ((∃ q, M.mem q W ∧ Entry_d M r q V_η) ∨
            ∀ a, M.mem a D_η →
              (M.mem a D_pool ∧ a ≠ D_η ∧ ∃ g', M.PairMember I u g' G_pair ∧ Mem_force_d M D_η V_η D_η a g' t_sub) →
              ¬ Cmp_d M D_η V_η D_η r a) := by
        refine (hD_hit r).trans (and_congr_right fun _ => ?_)
        refine (hit_task_sat_l hZF.1 I ((ρH.push W).push r)
          (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans ?_
        simp only [ρH, Term.eval_bound]
        rfl
      obtain_dep ⟨r, hrG, hrHit⟩ := hGη.meets p hpG D_hit (fun v hv => by
        classical
        by_cases hex : ∃ a, (M.mem a D_pool ∧ a ≠ D_η ∧
            ∃ g', M.PairMember I u g' G_pair ∧ Mem_force_d M D_η V_η D_η a g' t_sub) ∧
            Cmp_d M D_η V_η D_η v a
        · obtain_dep ⟨q, hqW, s, hsv, hsq⟩ := hWpred v hv.1 hex
          exact ⟨s, hsv, (specHit s).mpr ⟨hsv.1, Or.inl ⟨q, hqW, hsq⟩⟩⟩
        · exact ⟨v, below_refl_l O hv.1 hv.2.1,
            (specHit v).mpr ⟨hv.1, Or.inr fun a _ ha hva => hex ⟨a, ha, hva⟩⟩⟩)
      rcases ((specHit r).mp hrHit).2 with ⟨q, hqW, hrq⟩ | hNo
      · exact ⟨W, q, huW, hqW, hGη.upward r q hrG (hPoolSub q (hWq q hqW).1) hrq⟩
      · obtain_dep ⟨s, hsG, hsp, hsr⟩ := hGη.directed p r hpG hrG
        have hsD := (hGη.proper s hsG).1
        obtain_dep ⟨a, haP, has⟩ := hPoolDense s hsD
        have haD := hPoolSub a haP
        have hane : a ≠ D_η := fun he => KP.mem_irrefl_d hKP D_η (he ▸ haD)
        have har : Below_d M D_η V_η D_η a r :=
          ⟨haD, hane, O.trans a s r haD hsD (hGη.proper r hrG).1 has hsr⟩
        have hap : Below_d M D_η V_η D_η a p :=
          ⟨haD, hane, O.trans a s p haD hsD (hGη.proper p hpG).1 has hsp⟩
        have haf : Mem_force_d M D_η V_η D_η a g t_sub :=
          (regular_mem_l O g t_sub).1 p a (hGη.proper p hpG).1 hap hpf
        exact False.elim (hNo a haD ⟨haP, hane, g, hug, haf⟩ ⟨a, har, O.refl a haD⟩)
    · rintro ⟨W', q, huW', hqW, hqG⟩
      have hWW' : W' = W := hF_fn.1.2 u W' W huW' huW
      subst W'
      obtain_dep ⟨_, _, g', hug', hqf⟩ := hWq q hqW
      have hgg' : g' = g := hPair.2.2.1.1.1.1.2 u g' g hug' hug
      subst g'
      exact (qval_mem_forcing_l O hZF hGη hge ht_val).mp ⟨q, hqG, hqf⟩

end TaskExtraction

section StageBound

/-- 后继无限基数 `IsCardinalSuccessor I η κ` 自动是 `κ` 的 Hartogs 序数与正则基数。 -/
theorem succ_cardinal_regular_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hη : M.IsCardinalSuccessor (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η κ) :
    let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))
    M.IsHartogsNumber I η κ ∧ M.IsRegularCardinal I η := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hHart : M.IsHartogsNumber I η κ := ZF.hartogs_bound_l I hZF hη.1.1
    (fun α hα => card_le_pred_of_lt_succ_l hZFC I hη hκ.1
      (fun hηα => ZF.cardinal_not_le_member_l I hZF hη.1 hα hηα))
    (ZF.cardinal_not_le_member_l I hZF hη.1 hη.2.1)
  exact ⟨hHart, ZFC.hartogs_regular_l I hZFC hω hκ hHart⟩

/-- 不超过 `κ` 个任务涉及的全部条件联合起来属于某个严格早于 `η` 的迭代阶段 `B_γ`。 -/
theorem ma_task_union_bound_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η e₀ A_κ K_sq P_chk G_pair T_triv Φ F H sη D_η D_pool τ : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hη : M.IsCardinalSuccessor (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η κ)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Φ)
    (he₀ : ∀ x, ¬ M.mem x e₀) (hA : Check_d M e₀ κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv)
    (hsη : M.SuccessorOf sη η)
    (hIter : Row_iteration_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H)
    (hDη : Entry_d M η D_η F)
    (hPoolSub : M.MemberSubset D_pool D_η)
    (hτ : Ma_task_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      ω K_sq D_pool τ) :
    ∃ γ B_γ, M.mem γ η ∧ Entry_d M γ B_γ F ∧
      ∀ u W q, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
        u W τ → M.mem q W → M.mem q B_γ := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hωc := ZF.omega_cardinal_l I hZF hω
  obtain ⟨_, hηReg⟩ := succ_cardinal_regular_l hZFC hω hκ hη
  have hηInf : M.IsInfiniteCardinal I ω η := by
    obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hη.1.1.transitive.memberSubset hη.2.1)
    obtain_dep ⟨g, hg⟩ := hκ.2
    exact ⟨hη.1, ZF.exists_compositionInjection hZF I hg hinc⟩
  have hRule := ma_iter_rule_l hZF hω hκ hΦ he₀ hA hPair hTriv
  obtain_dep ⟨Rng, hRng⟩ := ZF.exists_range_of_setFunction hZF I hτ.1 hτ.2.1
  obtain ⟨U_τ, hU_τ⟩ := KP.exists_union hKP Rng
  have hU_sub : M.MemberSubset U_τ D_η := fun q hq => by
    obtain_dep ⟨W, hWR, hqW⟩ := (hU_τ q).mp hq
    obtain_dep ⟨u, huW⟩ := (hRng W).mp hWR
    exact hPoolSub q ((hτ.2.2 u W huW).1 q hqW)
  have hK_le : M.CardinalLessOrEqual I K_sq κ := by
    obtain ⟨id_κ, hid_κ⟩ := ZF.exists_identityBijection hZF I κ
    exact ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication hZF I
      ⟨hκ.1, id_κ, hid_κ⟩ hPair.1 (ZF.infiniteCardinal_selfMultiplication hZF I hω hωc hκ)
  have hτ_into : M.IsSetFunctionFromTo I τ K_sq Rng := ⟨hτ.1, hτ.2.1, fun u hu => by
    obtain_dep ⟨W, huW⟩ := (hτ.2.1 u).mp hu
    exact ⟨W, (hRng W).mpr ⟨u, huW⟩, huW⟩⟩
  have hRng_le : M.CardinalLessOrEqual I Rng κ := by
    obtain ⟨g, hg⟩ := ZFC.surjection_bound_l I hZFC hτ_into fun W hW => by
      obtain_dep ⟨u, huW⟩ := (hRng W).mp hW
      exact ⟨u, (hτ.2.1 u).mpr ⟨W, huW⟩, huW⟩
    obtain_dep ⟨f, hf⟩ := hK_le
    exact ZF.exists_compositionInjection hZF I hg hf
  have hω_le_κ : M.CardinalLessOrEqual I ω κ := by
    obtain_dep ⟨f, hf⟩ := hκ.2
    exact ⟨f, hf⟩
  have hU_le : M.CardinalLessOrEqual I U_τ κ :=
    ZFC.infinite_union_l I hZFC hω hκ hRng_le hU_τ fun W hWR => by
      obtain_dep ⟨u, huW⟩ := (hRng W).mp hWR
      obtain_dep ⟨f, hf⟩ := (hτ.2.2 u W huW).2
      obtain_dep ⟨g, hg⟩ := hω_le_κ
      exact ZF.exists_compositionInjection hZF I hf hg
  obtain ⟨V_η, hVη⟩ := (hIter.1.relations.2.2 η).mp hsη.predecessor_mem
  have hηLim := ZF.infiniteCardinal_isLimitOrdinal hZF I hω hωc hηInf
  obtain_dep ⟨F', H', hF'F, _, hIter', hLim⟩ := row_iteration_limit_l hZF hω hRule hIter hηLim hDη hVη
  have he₀η : M.mem e₀ η := by
    obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
    exact (hZF.1.eq_of_same_members e₀ e' (fun z => iff_of_false (he₀ z) (he' z))) ▸
      hω.subset_limitOrdinal hKP hηLim e' he'ω
  have hZeroNe : ∃ x, M.mem x η := ⟨e₀, he₀η⟩
  obtain_dep ⟨hLimD, _⟩ := row_limit_union_l hZF hIter'.1 hω hZeroNe hIter'.2.1 hLim
  by_cases hUne : ∃ q₀, M.mem q₀ U_τ
  · obtain ⟨q₀, hq₀⟩ := hUne
    let ρB : Env M 1 := ⟨fun _ => F', fun _ => F'⟩
    let φB : BinarySchema 1 := {
      code := closedₛ .existsE (.conj (entry_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest)) }
    have hφB q β : φB.denote ρB q β ↔ ∃ B_β, Entry_d M β B_β F' ∧ M.mem q B_β := by
      simp only [schema_eval, φB, ρB, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        entry_sat_l M hZF.1, Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨Idx, hIdx_fn, hIdx_spec⟩ := ZFC.uniformize_formula_l I hZFC φB ρB (X := U_τ) (Y := η) (by
      intro q hq
      obtain_dep ⟨β, B_β, hBβ, hqB⟩ := (hLimD q).mp (hU_sub q hq)
      exact ⟨β, (hIter'.1.conditions.2.2 β).mpr ⟨B_β, hBβ⟩, (hφB q β).mpr ⟨B_β, hBβ, hqB⟩⟩)
    obtain_dep ⟨f_U, hf_U⟩ := hU_le
    obtain_dep ⟨Ret, hRet_fn, hRet_hit⟩ := ZF.injection_retract_l I hZF hf_U (fun _ h => h) hq₀
    obtain_dep ⟨Comp, hComp_fn, hComp_spec⟩ := ZF.exists_compositionFunction hZF I hRet_fn hIdx_fn
    obtain_dep ⟨J_set, hJ_set⟩ := ZF.exists_range_of_setFunction hZF I hComp_fn.1 hComp_fn.2.1
    have hCof : M.IsCofinality I η η := ⟨hηReg.1, hηReg.2.1, hηReg.2.2⟩
    have hBnd := hCof.range_bounded_of_domain_mem hZF I hη.2.1 hComp_fn hJ_set
    obtain_dep ⟨γ, hγη, hγMax⟩ := hBnd.exists_bound
    obtain ⟨B_γ, hBγ'⟩ := (hIter'.1.conditions.2.2 γ).mp hγη
    obtain ⟨R_γ, hRγ'⟩ := (hIter'.1.relations.2.2 γ).mp hγη
    have hBγ : Entry_d M γ B_γ F := ((hF'F.2 γ B_γ).mp hBγ').2
    refine ⟨γ, B_γ, hγη, hBγ, fun u W q huW hqW => ?_⟩
    have hqU : M.mem q U_τ := (hU_τ q).mpr ⟨W, (hRng W).mpr ⟨u, huW⟩, hqW⟩
    obtain_dep ⟨α, _, hαq⟩ := hf_U.1.2.2 q hqU
    have hqRet := hRet_hit q α hαq
    obtain_dep ⟨β, hβη, hCompβ⟩ := hComp_fn.2.2 α (hf_U.1.output_mem_of_pairMember hαq)
    obtain_dep ⟨_, q', hRetq', hIdxq'⟩ := (hComp_spec α β).mp hCompβ
    have hq_eq : q' = q := hRet_fn.1.2 α q' q hRetq' hqRet
    subst q'
    obtain_dep ⟨B_β, hBβ', hqBβ⟩ := (hφB q β).mp (hIdx_spec q β hIdxq')
    obtain ⟨R_β, hRβ'⟩ := (hIter'.1.relations.2.2 β).mp ((hIter'.1.conditions.2.2 β).mpr ⟨B_β, hBβ'⟩)
    rcases hγMax β ((hJ_set β).mpr ⟨α, hCompβ⟩) with rfl | hβγ
    · have heq := hIter'.1.conditions.2.1.2 β B_β B_γ hBβ' hBγ'
      exact heq ▸ hqBβ
    · exact (hIter'.1.links β γ B_β R_β B_γ R_γ hBβ' hRβ' hBγ' hRγ'
        ((hη.1.1.mem hγη).transitive β hβγ)).mem q hqBβ
  · obtain_dep ⟨B_e, hBe⟩ := (hIter.1.conditions.2.2 e₀).mp ((hsη e₀).mpr (Or.inl he₀η))
    exact ⟨e₀, B_e, he₀η, hBe, fun u W q huW hqW =>
      False.elim (hUne ⟨q, (hU_τ q).mpr ⟨W, (hRng W).mpr ⟨u, huW⟩, hqW⟩⟩)⟩

end StageBound

section StageReflection

/-- 任意单射正规嵌入把上阶段的 ω-c.c. 性质拉回到下阶段。 -/
theorem reg_embed_ccc_pull_l {M : Structure.{u}} {P R Q S F ω : M.Domain}
    (hZF : M.Models ZF) (hEmb : Reg_embed_d M P R P Q S Q F)
    (hCcc : Ccc_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω Q S Q) :
    Ccc_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω P R P :=
  dense_ccc_pull_l hZF hEmb hCcc

/-- 在步 `α ∈ η`（`Entry_d M α τ Φ`）处，分解 `D_{s_α}` 上的二步迭代，并将第一阶段泛型 `G_α`
精确识别为 `Pull_generic_d M G_emb_α G_η`，从而构造保留 Ground 检查名称的注入嵌入 `ι : E_α → E_η`
并反射 `(e_α κ, V_dec)` 上的 ω-c.c. 性质。 -/
theorem ma_stage_ccc_reflect_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η e₀ A_κ K_sq P_chk G_pair T_triv Φ F H sη D_η V_η τ α : M.Domain}
    {G_η : M.Domain → Prop}
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hη : M.IsCardinalSuccessor (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η κ)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Φ)
    (he₀ : ∀ x, ¬ M.mem x e₀) (hA : Check_d M e₀ κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv)
    (hsη : M.SuccessorOf sη η)
    (hIter : Row_iteration_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H)
    (hDη : Entry_d M η D_η F) (hVη : Entry_d M η V_η H)
    (hCCCη : Ccc_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      ω D_η V_η D_η)
    (hGη : Generic_d M D_η V_η D_η G_η) (he₀G : G_η e₀)
    (e_η : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).Domain)
    (hi_η : Function.Injective e_η)
    (he_η : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).mem y (e_η a) ↔ ∃ c, M.mem c a ∧ e_η c = y)
    (hv_η : ∀ a s, Check_d M e₀ a s → Qval_d M D_η V_η D_η G_η s (e_η a))
    (hαη : M.mem α η) (hαΦ : Entry_d M α τ Φ)
    {R_set : (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).Domain}
    (hR_ord : Cond_order_d (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η) (e_η κ) R_set (e_η κ))
    (hR_top : ∀ y, (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).mem y (e_η κ) →
      Entry_d (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η) y (e_η e₀) R_set)
    (hR_ccc : Ccc_d (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η)
      (kpair_interpretation_l (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η)
        (ZFC.models_zf_l (preserves_zfc_l (hIter.1.stages η D_η V_η hDη hVη).order hZFC hGη)).1
        (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l (hIter.1.stages η D_η V_η hDη hVη).order hZFC hGη)))))
      (e_η ω) (e_η κ) R_set (e_η κ))
    (hτ_Bα : ∀ B_α, Entry_d M α B_α F → ∀ u W q,
      M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
        u W τ → M.mem q W → M.mem q B_α)
    (hτ_R : ∀ u, M.mem u K_sq →
      ((extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).mem (e_η u) R_set ↔
        ∃ W q, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
          u W τ ∧ M.mem q W ∧ G_η q)) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
    ∃ s_α D_sα V_sα B_α R_α T_step W C_two S_two F_two, ∃ V_two : M.Domain → Prop,
      ∃ T_dec V_dec D_step J_α,
      M.SuccessorOf s_α α ∧ Entry_d M s_α D_sα F ∧ Entry_d M s_α V_sα H ∧
      Entry_d M α B_α F ∧ Entry_d M α R_α H ∧
      Ma_step_rel_d I B_α R_α e₀ A_κ G_pair T_triv τ T_step ∧
      Name_pool_d M B_α A_κ e₀ W ∧
      Two_step_d M B_α R_α B_α e₀ A_κ T_step W C_two S_two ∧
      Row_repr_d M α e₀ C_two S_two D_sα V_sα ∧
      M.IsSetBijectionFromTo I F_two C_two D_sα ∧
      Generic_d M C_two S_two C_two V_two ∧
      (∀ c, V_two c ↔ M.mem c C_two ∧ ∃ q, Entry_d M c q F_two ∧ M.mem q D_sα ∧ G_η q) ∧
      (∀ p, First_generic_d M B_α R_α V_two p ↔ M.mem p B_α ∧ G_η p) ∧
      Ma_dec_rel_d I B_α G_pair τ T_dec ∧
      let E_α := extension_l M hZF B_α R_α B_α (First_generic_d M B_α R_α V_two)
      E_α.Models ZFC ∧
      ∃ (e_α : M.Domain → E_α.Domain),
        Function.Injective e_α ∧
        (∀ a y, E_α.mem y (e_α a) ↔ ∃ c, M.mem c a ∧ e_α c = y) ∧
        (∀ a s, Check_d M e₀ a s → Qval_d M B_α R_α B_α (First_generic_d M B_α R_α V_two) s (e_α a)) ∧
        Qval_d M B_α R_α B_α (First_generic_d M B_α R_α V_two) T_dec V_dec ∧
        Qval_d M B_α R_α B_α (First_generic_d M B_α R_α V_two) T_step D_step ∧
        D_step = V_dec ∧
        (∀ x y, M.mem x κ → M.mem y κ → (Entry_d E_α (e_α x) (e_α y) V_dec ↔ Entry_d (extension_l M hZF D_η V_η D_η G_η) (e_η x) (e_η y) R_set)) ∧
        (∀ p q, E_α.mem p (e_α κ) → E_α.mem q (e_α κ) → (Entry_d E_α p q D_step ↔ Entry_d E_α p q J_α)) ∧
        Cond_order_d E_α (e_α κ) J_α (e_α κ) ∧
        Generic_d E_α (e_α κ) J_α (e_α κ)
          (Second_generic_d M hZF B_α R_α B_α (First_generic_d M B_α R_α V_two) V_two (e_α κ) D_step) := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtain_dep ⟨hκInf, hηInf, _, _⟩ := succ_cardinal_inf_l hZF I hω hκ hη
  have hωκ := hω.subset_limitOrdinal hKP (ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκInf)
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have he₀κ : M.mem e₀ κ := (hZF.1.eq_of_same_members e₀ e' (fun z => iff_of_false (he₀ z) (he' z))) ▸ hωκ e' he'ω
  have hRule := ma_iter_rule_l hZF hω hκInf hΦ he₀ hA hPair hTriv
  obtain ⟨s_α, hs_α⟩ := KP.exists_successor hKP α
  have hsα_η : M.mem s_α η := infinite_cardinal_succ_mem_l hZF I hω hηInf hαη hs_α
  have hsα_sη : M.mem s_α sη := (hsη s_α).mpr (Or.inl hsα_η)
  obtain ⟨D_sα, hD_sα⟩ := (hIter.1.conditions.2.2 s_α).mp hsα_sη
  obtain ⟨V_sα, hV_sα⟩ := (hIter.1.relations.2.2 s_α).mp hsα_sη
  obtain_dep ⟨A_st, C_st, hAF, hCH, hIter', hAct⟩ := row_iteration_step_l hZF hω hRule hIter hD_sα hV_sα
  obtain_dep ⟨D₁, V₁, hDen₁, _, _⟩ := hRule s_α A_st C_st e₀ hIter'.1 hIter'.2.1 ⟨α, hs_α⟩
  obtain_dep ⟨_, _, _, _, hActUniq⟩ := row_action_l hZF hω hRule hIter'.1 hIter'.2.1
  obtain_dep ⟨hDeq, hVeq⟩ := hActUniq D_sα V_sα hAct
  obtain ⟨hD1eq, hV1eq⟩ := hActUniq D₁ V₁ (Or.inl ⟨⟨α, hs_α⟩, by
    rw [row_rule_env_cons_l (ma_iter_rule_env_l Φ A_κ G_pair T_triv) s_α A_st C_st e₀]
    exact hDen₁⟩)
  have hDen_s : ma_iter_rule_s.denote (row_rule_env_l (ma_iter_rule_env_l Φ A_κ G_pair T_triv) s_α A_st C_st e₀) D_sα V_sα :=
    (hDeq.trans hD1eq.symm) ▸ (hVeq.trans hV1eq.symm) ▸ hDen₁
  obtain_dep ⟨α', B_α, R_α, τ_α, T_step, hsα', hBα_A, hRα_C, hτα_Φ, hStep, W, C_two, S_two, hW, hTwo, hRepr⟩ :=
    (ma_iter_rule_denote_l I hZF.1 Φ A_κ G_pair T_triv s_α A_st C_st e₀ D_sα V_sα).mp hDen_s
  have hαeq : α' = α := successor_predecessor_unique_l (hE := hZF.1)
    (KP.successor_isOrdinal hKP (hη.1.1.mem hαη) hs_α) hsα' hs_α
  subst α'
  have hτα_eq : τ_α = τ := by
    rcases hτα_Φ with h | ⟨hno, _⟩
    · exact hΦ.2 α τ_α τ h hαΦ
    · exact False.elim (hno ⟨τ, hαΦ⟩)
  subst τ_α
  have hBα_F : Entry_d M α B_α F := ((hAF.2 α B_α).mp hBα_A).2
  have hRα_H : Entry_d M α R_α H := ((hCH.2 α R_α).mp hRα_C).2
  have hStage_α := hIter.1.stages α B_α R_α hBα_F hRα_H
  have hStage_sα := hIter.1.stages s_α D_sα V_sα hD_sα hV_sα
  have hStage_η := hIter.1.stages η D_η V_η hDη hVη
  have hSub_αη : M.MemberSubset α η := hη.1.1.transitive α hαη
  have hSub_sαη : M.MemberSubset s_α η := fun z hz => by
    rcases (hs_α z).mp hz with hzα | hSame
    · exact hSub_αη z hzα
    · exact (hZF.1.eq_of_same_members z α hSame) ▸ hαη
  have hLink_α := hIter.1.links α η B_α R_α D_η V_η hBα_F hRα_H hDη hVη hSub_αη
  have hLink_sα := hIter.1.links s_α η D_sα V_sα D_η V_η hD_sα hV_sα hDη hVη hSub_sαη
  obtain_dep ⟨G_emb_α, hG_emb_α, hReg_emb_α⟩ := row_link_embed_l hZF hLink_α
  obtain_dep ⟨G_emb_s, hG_emb_s, hReg_emb_s⟩ := row_link_embed_l hZF hLink_sα
  have hPull_inh_s := hReg_emb_s.pull_inhabited_l hStage_sα.order hZF hGη
  have hG_sα := reg_generic_l hStage_sα.order hStage_η.order hZF hReg_emb_s hGη hPull_inh_s
  obtain_dep ⟨F_two, hF_two_bij, hF_two_ed, hF_two_ord⟩ := row_repr_map_l hZF hTwo hStage_α.rows hRepr
  have hL_two : Cond_order_d M C_two S_two C_two := row_repr_order_l hZF hTwo hStage_α.rows hRepr hStage_sα.order
  let V_two := fun c => M.mem c C_two ∧ ∃ q, Entry_d M c q F_two ∧ Pull_generic_d M G_emb_s G_η q
  have hV_two : Generic_d M C_two S_two C_two V_two :=
    bijection_pull_generic_l hZF hL_two hStage_sα.order hF_two_bij hF_two_ord hG_sα
  have hT_name : Name_d M B_α T_step := ma_step_rel_name_l hZF I hStage_α.base hPair hTriv hStep
  have hForces := ma_step_rel_forces_l hStage_α.order hZF he₀ hStage_α.base he₀κ hA hPair hTriv hStep
  obtain_dep ⟨hG_α, Q, D_step, J_α, hQ, hD_step, hJ_α, hOrd_J, hSec_gen, _⟩ :=
    two_step_factors_l hStage_α.order hZF hTwo hL_two hT_name hForces.2.1 hV_two
  -- 证明 `First_generic_d M B_α R_α V_two p ↔ M.mem p B_α ∧ G_η p`
  have hGα_sub : ∀ p, First_generic_d M B_α R_α V_two p → M.mem p B_α ∧ G_η p := by
    rintro p ⟨hpB, c, q, s, ⟨_, d, hcdF, d', hd'emb, hd'G⟩, hcq_kp, hqp⟩
    have hd'_eq : d' = d ∧ M.mem d D_sα := by
      obtain_dep ⟨hdD, heq⟩ := (hG_emb_s d d').mp hd'emb
      exact ⟨heq, hdD⟩
    obtain ⟨rfl, hdD⟩ := hd'_eq
    obtain_dep ⟨hcC, q', s', hcq', hApp⟩ := (hF_two_ed c d').mp hcdF
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hcq_kp hcq'
    have hq_res : M.IsRestrictionOf I q d' α := ⟨(hStage_α.rows q (hTwo.conditions c |>.mp hcC |> fun _ =>
      ((two_step_mem_l hTwo hcq_kp).mp hcC).2.1.1)).graph, fun i t => by
      constructor
      · intro hiq
        have hiα := (hStage_α.rows q ((two_step_mem_l hTwo hcq_kp).mp hcC).2.1.1).domain i t hiq
        exact ⟨hiα, (row_append_entry_l M hApp i t).mpr (Or.inl hiq)⟩
      · rintro ⟨hiα, hid⟩
        rcases (row_append_entry_l M hApp i t).mp hid with hiq | ⟨_, rfl, _⟩
        · exact hiq
        · exact False.elim (KP.mem_irrefl_d hKP i hiα)⟩
    have hdq_η : Entry_d M d' q V_η := hLink_α.below d' q (hLink_sα.mem d' hdD) hq_res
    have hqp_η : Entry_d M q p V_η :=
      (hLink_α.order q p ((two_step_mem_l hTwo hcq_kp).mp hcC).2.1.1 hpB).mpr hqp
    exact ⟨hpB, hGη.upward d' p hd'G (hLink_α.mem p hpB)
      (hStage_η.order.trans d' q p (hLink_sα.mem d' hdD) (hLink_α.mem q ((two_step_mem_l hTwo hcq_kp).mp hcC).2.1.1)
        (hLink_α.mem p hpB) hdq_η hqp_η)⟩
  have hGα_iff : ∀ p, First_generic_d M B_α R_α V_two p ↔ M.mem p B_α ∧ G_η p := by
    intro p
    refine ⟨hGα_sub p, fun ⟨hpB, hpG⟩ => ?_⟩
    refine (Generic_d.mem_iff_compatible_l hZF hStage_α.order hG_α hpB).mpr fun q hqGα => ?_
    obtain_dep ⟨hqB, hqG⟩ := hGα_sub q hqGα
    obtain_dep ⟨w, hwG, hwq, hwp⟩ := hGη.directed q p hqG hpG
    have hcmp_η : Cmp_d M D_η V_η D_η q p :=
      ⟨w, ⟨(hGη.proper w hwG).1, (hGη.proper w hwG).2, hwq⟩, hwp⟩
    exact (hReg_emb_α.compat q p q p ((hG_emb_α q q).mpr ⟨hqB, rfl⟩)
      ((hG_emb_α p p).mpr ⟨hpB, rfl⟩)).mp hcmp_η
  have hG_eq : First_generic_d M B_α R_α V_two = Pull_generic_d M G_emb_α G_η := by
    funext p
    apply propext
    refine (hGα_iff p).trans ⟨fun ⟨hpB, hpG⟩ => ⟨p, (hG_emb_α p p).mpr ⟨hpB, rfl⟩, hpG⟩,
      fun ⟨r, hpr, hrG⟩ => ?_⟩
    obtain ⟨hpB, rfl⟩ := (hG_emb_α p r).mp hpr
    exact ⟨hpB, hrG⟩
  -- 在 `E_α` 中构造映射与 `Ma_dec_rel_d` 估值
  let E_α := extension_l M hZF B_α R_α B_α (First_generic_d M B_α R_α V_two)
  have hE_α : E_α.Models ZFC := preserves_zfc_l hStage_α.order hZFC hG_α
  have he₀Gα : First_generic_d M B_α R_α V_two e₀ := (hGα_iff e₀).mpr ⟨hStage_α.base, he₀G⟩
  obtain_dep ⟨e_α, hv_α, he_α, hi_α⟩ := check_map_l hStage_α.order hZF hG_α he₀Gα
  have hQ_eq : Q = e_α κ := qval_unique_l hQ (hv_α κ A_κ hA)
  have hSec_gen' := hSec_gen
  have hOrd_J' := hOrd_J
  have hJ_α' := hJ_α
  rw [hQ_eq] at hSec_gen' hOrd_J' hJ_α'
  obtain_dep ⟨T_dec, hDec, hvStep⟩ := hStep
  have hStep_re : Ma_step_rel_d I B_α R_α e₀ A_κ G_pair T_triv τ T_step := ⟨T_dec, hDec, hvStep⟩
  have hAName : Name_d M B_α A_κ := check_name_l M (check_range_l M hZF) hStage_α.base hA
  have hDecName : Name_d M B_α T_dec := ma_dec_rel_name_l hZF I hStage_α.base hPair hDec
  have heName : Name_d M B_α e₀ := check_name_l M (check_range_l M hZF) hStage_α.base (check_empty_l hZF he₀)
  obtain_dep ⟨V_dec, hVd⟩ := name_value_l (R := R_α) (z := B_α) (U := First_generic_d M B_α R_α V_two) hDecName
  have hDec_val := ma_dec_rel_val_l hZF hStage_α.order hPair hDec hG_α e_α he_α hv_α hVd
  let E_η := extension_l M hZF D_η V_η D_η G_η
  have hEη : E_η.Models ZFC := preserves_zfc_l hStage_η.order hZFC hGη
  -- `Entry_d E_α (e_α x) (e_α y) V_dec ↔ Entry_d E_η (e_η x) (e_η y) R_set`
  have hRel_equiv {x y} (hxκ : M.mem x κ) (hyκ : M.mem y κ) :
      Entry_d E_α (e_α x) (e_α y) V_dec ↔ Entry_d E_η (e_η x) (e_η y) R_set := by
    obtain_dep ⟨u, hu_kp⟩ := I.total x y
    have huK : M.mem u K_sq := (hPair.1 u).mpr ⟨x, hxκ, y, hyκ, hu_kp⟩
    have hV_ent : Entry_d E_α (e_α x) (e_α y) V_dec ↔ E_α.mem (e_α u) V_dec := by
      have hukp_α : KPair_d E_α (e_α u) (e_α x) (e_α y) := image_kpair_l e_α he_α hu_kp
      exact ⟨fun ⟨v, hv_kp, hvV⟩ => (kpair_unique_l E_α hE_α.1 hukp_α hv_kp) ▸ hvV,
        fun huV => ⟨e_α u, hukp_α, huV⟩⟩
    have hR_ent : Entry_d E_η (e_η x) (e_η y) R_set ↔ E_η.mem (e_η u) R_set := by
      have hukp_η : KPair_d E_η (e_η u) (e_η x) (e_η y) := image_kpair_l e_η he_η hu_kp
      exact ⟨fun ⟨v, hv_kp, hvR⟩ => (kpair_unique_l E_η hEη.1 hukp_η hv_kp) ▸ hvR,
        fun huR => ⟨e_η u, hukp_η, huR⟩⟩
    refine hV_ent.trans ((hDec_val.1 (e_α u)).trans ⟨?_, ?_⟩ |>.trans hR_ent.symm)
    · rintro ⟨u', W', p, _, huW', hpW', hpGα, heq⟩
      have hu_eq : u' = u := hi_α heq
      subst u'
      exact (hτ_R u huK).mpr ⟨W', p, huW', hpW', (hGα_iff p).mp hpGα |>.2⟩
    · intro huR
      obtain_dep ⟨W', p, huW', hpW', hpGη⟩ := (hτ_R u huK).mp huR
      exact_pack ⟨u, W', p, huK, huW', hpW', (hGα_iff p).mpr ⟨hτ_Bα B_α hBα_F u W' p huW' hpW', hpGη⟩, rfl⟩
  -- 构造阶段嵌入 `ι : E_α → E_η` 验证 `Ccc_d E_α (e_α κ) V_dec`
  have hCCC_α_base : Ccc_d M I ω B_α R_α B_α := dense_ccc_pull_l hZF hReg_emb_α hCCCη
  let hEαZF := ZFC.models_zf_l hE_α
  let hEαKP := ZF.modelsKP hEαZF
  let J_Eα := kpair_interpretation_l E_α hE_α.1 (KP.exists_pair hEαKP)
  have hCcc_Vdec : Ccc_d E_α J_Eα (e_α ω) (e_α κ) V_dec (e_α κ) := by
    have hPull_inh_α := hReg_emb_α.pull_inhabited_l hStage_α.order hZF hGη
    obtain_dep ⟨ι', hι'_val, hι'_mem, hι'_inj⟩ :=
      stage_extension_l hStage_α.order hStage_η.order hZF hReg_emb_α hGη hPull_inh_α
    -- 用 `hG_eq` 重写后获得 `ι : E_α.Domain → E_η.Domain`
    have hStage_ι : ∃ ι : E_α.Domain → E_η.Domain,
        Function.Injective ι ∧ (∀ a y, E_η.mem y (ι a) ↔ ∃ c, E_α.mem c a ∧ ι c = y) ∧
        (∀ x, ι (e_α x) = e_η x) := by
      have hEx : ∃ ι : (extension_l M hZF B_α R_α B_α (Pull_generic_d M G_emb_α G_η)).Domain → E_η.Domain,
          Function.Injective ι ∧
          (∀ a y, E_η.mem y (ι a) ↔ ∃ c, (extension_l M hZF B_α R_α B_α (Pull_generic_d M G_emb_α G_η)).mem c a ∧ ι c = y) ∧
          ∀ a s t, Qval_d M B_α R_α B_α (Pull_generic_d M G_emb_α G_η) s a → Nmap_d M G_emb_α s t →
            Qval_d M D_η V_η D_η G_η t (ι a) := ⟨ι', hι'_inj, hι'_mem, hι'_val⟩
      rw [← hG_eq] at hEx
      obtain_dep ⟨ι, hι_inj, hι_mem, hι_val⟩ := hEx
      refine ⟨ι, hι_inj, hι_mem, fun x => ?_⟩
      obtain_dep ⟨s, hs, _, _⟩ := zf_check_l M hZF hStage_α.base x
      obtain_dep ⟨t, ht, _, _⟩ := zf_check_l M hZF hStage_η.base x
      have hNmap : Nmap_d M G_emb_α s t := nmap_check_l hZF
        (fun p x y hx hy => ((hG_emb_α p x).mp hx).2.trans ((hG_emb_α p y).mp hy).2.symm)
        ((hG_emb_α e₀ e₀).mpr ⟨hStage_α.base, rfl⟩) hs ht
      exact qval_unique_l (hι_val (e_α x) s t (hv_α x s hs) hNmap) (hv_η x t ht)
    obtain_dep ⟨ι, hι_inj, hι_mem, hι_check⟩ := hStage_ι
    obtain_dep ⟨_, hωEα, hκHartα, _, _, _⟩ :=
      ccc_preserves_omega12_l hStage_α.order hZFC hG_α hω hκ hη he₀Gα hCCC_α_base e_α hi_α he_α hv_α
    have hη_Pres := ccc_preserves_omega12_l hStage_η.order hZFC hGη hω hκ hη he₀G hCCCη e_η hi_η he_η hv_η
    let J_Eη := kpair_interpretation_l E_η hEη.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hEη)))
    have hκHartη := hη_Pres.2.2.1
    intro A_α hAnti_α
    classical
    apply Classical.byContradiction
    intro hNotCount
    obtain_dep ⟨α_ord, F_enum, hα_ord, hF_enum, hOnto⟩ := ZFC.ordinal_enum_l hE_α J_Eα A_α
    obtain_dep ⟨μ, B_bij, hμ, hBij⟩ := ZF.bounded_cardinal_l J_Eα hEαZF hα_ord
      (ZFC.surjection_bound_l J_Eα hE_α hF_enum hOnto)
    obtain_dep ⟨B_inv, hB_inv⟩ := ZF.exists_inverseBijection hEαZF J_Eα hBij
    have hInj_κA : E_α.CardinalLessOrEqual J_Eα (e_α κ) A_α := by
      rcases hμ.1.trichotomy hE_α.1 hκHartα.1 (KP.difference_exists_d hEαKP)
          (KP.intersection_exists_d hEαKP μ (e_α κ)) with hEq | hμκ | hκμ
      · have hEq' := hE_α.1.eq_of_same_members μ (e_α κ) hEq
        exact ⟨B_bij, hEq' ▸ hBij.1⟩
      · obtain ⟨f_μω, hf_μω⟩ := (hκHartα.2 μ hμ.1).mp hμκ
        exact False.elim (hNotCount (ZF.exists_compositionInjection hEαZF J_Eα hB_inv.1 hf_μω))
      · obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hEαZF J_Eα (hμ.1.transitive (e_α κ) hκμ)
        exact ZF.exists_compositionInjection hEαZF J_Eα hinc hBij.1
    obtain ⟨F_κA, hF_κA⟩ := hInj_κA
    -- 把反链 `A_α` 推送成 `E_η` 中的反链 `ι A_α`，再组合得 `e_η κ ↪ e_η ω` 矛盾
    have hιA_anti : Antichain_d E_η (e_η κ) R_set (e_η κ) (ι A_α) := by
      refine ⟨fun y hy => ?_, fun y₁ y₂ hy₁ hy₂ ⟨r, hr, hry₂⟩ => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := (hι_mem A_α y).mp hy
        obtain ⟨haκ, hane⟩ := hAnti_α.1 a ha
        obtain ⟨x, hxκ, rfl⟩ := (he_α κ a).mp haκ
        exact ⟨hι_check x ▸ (image_member_l e_η hi_η he_η).mpr hxκ,
          fun heq => hane (hι_inj (heq.trans (hι_check κ).symm))⟩
      · obtain ⟨a₁, ha₁, rfl⟩ := (hι_mem A_α y₁).mp hy₁
        obtain ⟨a₂, ha₂, rfl⟩ := (hι_mem A_α y₂).mp hy₂
        obtain ⟨x₁, hx₁κ, rfl⟩ := (he_α κ a₁).mp (hAnti_α.1 a₁ ha₁).1
        obtain ⟨x₂, hx₂κ, rfl⟩ := (he_α κ a₂).mp (hAnti_α.1 a₂ ha₂).1
        obtain ⟨z, hzκ, rfl⟩ := (he_η κ r).mp hr.1
        have hr₁ := (hRel_equiv hzκ hx₁κ).mpr (hι_check x₁ ▸ hι_check z ▸ hr.2.2)
        have hr₂ := (hRel_equiv hzκ hx₂κ).mpr (hι_check x₂ ▸ hι_check z ▸ hry₂)
        have hzκ_E : E_α.mem (e_α z) (e_α κ) := (he_α κ (e_α z)).mpr ⟨z, hzκ, rfl⟩
        have hz_ne : e_α z ≠ e_α κ := fun h => KP.mem_irrefl_d hEαKP (e_α κ) (h ▸ hzκ_E)
        have ha_eq := hAnti_α.2 (e_α x₁) (e_α x₂) ha₁ ha₂
          ⟨e_α z, ⟨hzκ_E, hz_ne, hr₁⟩, hr₂⟩
        exact congrArg ι ha_eq
    obtain_dep ⟨f_R, hf_R⟩ := hR_ccc (ι A_α) hιA_anti
    have hιF : E_η.IsSetInjectionFromTo J_Eη (ι F_κA) (e_η κ) (ι A_α) :=
      hι_check κ ▸ image_injection_l (hEM := hE_α.1) (hPM := KP.exists_pair hEαKP)
        (hEN := hEη.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hEη))) ι hι_inj hι_mem hF_κA
    exact hκHartη.not_cardinalLessOrEqual (ZF.modelsKP (ZFC.models_zf_l hEη))
      (ZF.exists_compositionInjection (ZFC.models_zf_l hEη) J_Eη hιF hf_R)
  -- 验证 `ma_good_m` 在 `E_α` 中成立，故 `D_step = V_dec`
  have hωEα : E_α.IsOmega (e_α ω) := image_omega_l (hEN := hE_α.1) e_α hi_α he_α hZF
    (internal_foundation_l hStage_α.order hZF hG_α) hω (fun T => KP.difference_exists_d hEαKP T (e_α ω))
  have hPre_Vdec : Preord_d E_α (e_α κ) V_dec := by
    refine ⟨fun x hx => ?_, fun x y z hx hy hz hxy hyz => ?_⟩
    · obtain ⟨a, haκ, rfl⟩ := (he_α κ x).mp hx
      exact (hRel_equiv haκ haκ).mpr (hR_ord.refl (e_η a) ((image_member_l e_η hi_η he_η).mpr haκ))
    · obtain ⟨a, haκ, rfl⟩ := (he_α κ x).mp hx
      obtain ⟨b, hbκ, rfl⟩ := (he_α κ y).mp hy
      obtain ⟨c, hcκ, rfl⟩ := (he_α κ z).mp hz
      exact (hRel_equiv haκ hcκ).mpr (hR_ord.trans (e_η a) (e_η b) (e_η c)
        ((image_member_l e_η hi_η he_η).mpr haκ)
        ((image_member_l e_η hi_η he_η).mpr hbκ)
        ((image_member_l e_η hi_η he_η).mpr hcκ)
        ((hRel_equiv haκ hbκ).mp hxy) ((hRel_equiv hbκ hcκ).mp hyz))
  have hTop_Vdec : E_α.mem (e_α e₀) (e_α κ) ∧ ∀ y, E_α.mem y (e_α κ) → Entry_d E_α y (e_α e₀) V_dec := by
    refine ⟨(image_member_l e_α hi_α he_α).mpr he₀κ, fun y hy => ?_⟩
    obtain ⟨b, hbκ, rfl⟩ := (he_α κ y).mp hy
    exact (hRel_equiv hbκ he₀κ).mpr (hR_top (e_η b) ((image_member_l e_η hi_η he_η).mpr hbκ))
  have hTopN : ∀ t : Term 3, Name_d M B_α (t.eval (top_env_l A_κ T_dec e₀)) := fun t => by
    cases t with
    | free _ => exact hDecName
    | bound i => exact Fin.cases heName (Fin.cases hAName (fun _ => hDecName)) i
  let ξ_dec : Env E_α 3 := qenv_l hZF (top_env_l A_κ T_dec e₀) hTopN
  have hξ_dec : Env_val_d hZF (top_env_l A_κ T_dec e₀) ξ_dec := qenv_val_l hZF (top_env_l A_κ T_dec e₀) hTopN
  have heNameVal : Qval_d M B_α R_α B_α (First_generic_d M B_α R_α V_two) e₀ (e_α e₀) :=
    hv_α e₀ e₀ (check_empty_l hZF he₀)
  have hG_sat : Formula.satisfies ξ_dec (ma_good_m (.bound 1) (.bound 2) .newest) := by
    apply (ma_good_sat_l J_Eα hE_α.1 ξ_dec (.bound 1) (.bound 2) .newest).mpr
    have hev0 : Definitional.Term.eval ξ_dec Term.newest = e_α e₀ := qval_unique_l (hξ_dec (.bound 0)) heNameVal
    have hev1 : Definitional.Term.eval ξ_dec (.bound 1) = e_α κ := qval_unique_l (hξ_dec (.bound 1)) (hv_α κ A_κ hA)
    have hev2 : Definitional.Term.eval ξ_dec (.bound 2) = V_dec := qval_unique_l (hξ_dec (.bound 2)) hVd
    change Preord_d E_α _ _ ∧ (E_α.mem _ _ ∧ ∀ y, E_α.mem y _ → Entry_d E_α y _ _) ∧
      ∃ ω_E, E_α.IsOmega ω_E ∧ Ccc_d E_α J_Eα ω_E _ _ _
    rw [hev0, hev1, hev2]
    exact ⟨hPre_Vdec, hTop_Vdec, e_α ω, hωEα, hCcc_Vdec⟩
  obtain_dep ⟨p₀, hp₀G, hFp₀⟩ :=
    (forcing_truth_l hStage_α.order hZF hG_α (ma_good_m (.bound 1) (.bound 2) .newest)
      (ma_good_m_freeClosed _ _ _ rfl rfl rfl) (top_env_l A_κ T_dec e₀) ξ_dec hξ_dec).mpr hG_sat
  have hD_step_eq : D_step = V_dec :=
    ma_step_rel_val_eq_l hStage_α.order hZF I hAName hDecName heName hDec hvStep hG_α hVd hD_step hp₀G hFp₀
  have hV₂_iff : ∀ c, V_two c ↔ M.mem c C_two ∧ ∃ q, Entry_d M c q F_two ∧ M.mem q D_sα ∧ G_η q := fun c => by
    refine and_congr Iff.rfl (exists_congr fun q => and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨d, hqd, hdG⟩
      obtain ⟨hqD, rfl⟩ := (hG_emb_s q d).mp hqd
      exact ⟨hqD, hdG⟩
    · rintro ⟨hqD, hqG⟩
      exact ⟨q, (hG_emb_s q q).mpr ⟨hqD, rfl⟩, hqG⟩
  refine_pack ⟨s_α, D_sα, V_sα, B_α, R_α, T_step, W, C_two, S_two, F_two, V_two, T_dec, V_dec, D_step, J_α,
    hs_α, hD_sα, hV_sα, hBα_F, hRα_H, hStep_re, hW, hTwo, hRepr, hF_two_bij, hV_two, hV₂_iff, hGα_iff, hDec, hE_α,
    e_α, hi_α, he_α, hv_α, hVd, hD_step, hD_step_eq, fun x y hx hy => hRel_equiv hx hy,
    fun p q hp hq => ((⟨fun h => ⟨hp, hq, h⟩, fun h => h.2.2⟩ :
      Entry_d (extension_l M hZF B_α R_α B_α (First_generic_d M B_α R_α V_two)) p q D_step ↔ _).trans
      (hJ_α' p q).symm), hOrd_J', hSec_gen'⟩

end StageReflection

section MainExtension

section
variable {M : Structure.{u}}

private set_predicate ma_pairs_α_native_d / ma_pairs_α_m (e₀ D_sα B_α R_α F_two w) in M satisfies ma_pairs_α_shape_l :=
  ⟪∃ u q p ξ, kpair_sat_l(w, u, ξ) ∧ kpair_sat_l(u, q, p) ∧ q ∈ D_sα ∧ p ∈ B_α ∧ (∃ c r t s, entry_sat_l(c,
    q, F_two) ∧ kpair_sat_l(c, r, t) ∧ entry_sat_l(p, r, R_α) ∧ check_sat_l(e₀, ξ, s) ∧ eq_force_sat_l(B_α,
    R_α, B_α, p, t, s))⟫

end

private theorem ma_pairs_α_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (e₀ D_sα B_α R_α F_two : Term d) (w : M.Domain) :
    Formula.satisfies (ρ.push w) (ma_pairs_α_m e₀.weaken D_sα.weaken B_α.weaken R_α.weaken F_two.weaken .newest) ↔
      ∃ u q p ξ, KPair_d M w u ξ ∧ KPair_d M u q p ∧ M.mem q (D_sα.eval ρ) ∧ M.mem p (B_α.eval ρ) ∧
        ∃ c r s c_ξ, Entry_d M c q (F_two.eval ρ) ∧ KPair_d M c r s ∧
          Entry_d M p r (R_α.eval ρ) ∧ Check_d M (e₀.eval ρ) ξ c_ξ ∧
          Eq_force_d M (B_α.eval ρ) (R_α.eval ρ) (B_α.eval ρ) p s c_ξ := by
  simp only [ma_pairs_α_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, kpair_sat_l M hE,
    Formula.satisfies_mem_iff, entry_sat_l M hE, check_sat_l M hE,
    eq_force_sat_l M hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

private set_predicate ma_dx_alpha_native_d / ma_dx_alpha_m (e_ξ F_𝒟 H_Gα w) in M using I satisfies ma_dx_alpha_shape_l :=
  ⟪∃ u D v, kpair_sat_l(u, e_ξ, w) ∧ Formula.satisfies_orderedPairMem_iff(u, D, F_𝒟) ∧ v ∈ D ∧ v ∈ H_Gα⟫

end

section
variable {M : Structure.{u}}

private set_predicate ma_flt_mem_native_d / ma_flt_mem_m (H_Gη κE Pairs_E R_set w) in M satisfies ma_flt_mem_shape_l :=
  ⟪∃ a b ξ c d', a ∈ H_Gη ∧ b ∈ H_Gη ∧ ξ ∈ κE ∧ kpair_sat_l(c, a, b) ∧ kpair_sat_l(d', c, ξ) ∧ d' ∈ Pairs_E ∧
    entry_sat_l(ξ, w, R_set)⟫

end

/-- 将决定迭代 `MA_{ω₁}` 的强迫性质提升至完整一阶语义：`Ma_d E_η J_η (e_η ω) (e_η η)`。
适用于任意带稠密决定池 `D_pool ⊆ D_η` 且每件 `Ma_task_d I ω K_sq D_pool` 任务在 `Φ` 中共尾调度的系统。 -/
theorem ma_decided_forces_ma_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η K_sq P_chk G_pair A_κ T_triv D_pool T_sp Φ sη F H D_η V_η : M.Domain}
    {G_η : M.Domain → Prop}
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hη : M.IsCardinalSuccessor (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η κ)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Φ)
    (hTsp : ∀ τ, M.mem τ T_sp ↔ Ma_task_d
      (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω K_sq D_pool τ)
    (hCof : ∀ τ γ, M.mem τ T_sp → M.mem γ η →
      ∃ α, M.mem α η ∧ M.mem γ α ∧
        Entry_d M α τ Φ)
    {e₀ : M.Domain} (he₀ : ∀ x, ¬ M.mem x e₀) (hA : Check_d M e₀ κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv)
    (hsη : M.SuccessorOf sη η)
    (hIter : Row_iteration_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H)
    (hDη : Entry_d M η D_η F) (hVη : Entry_d M η V_η H)
    (hPoolSub : M.MemberSubset D_pool D_η)
    (hPoolDense : ∀ p, M.mem p D_η → ∃ q, M.mem q D_pool ∧ Entry_d M q p V_η)
    (hCCCη : Ccc_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      ω D_η V_η D_η)
    (hGη : Generic_d M D_η V_η D_η G_η) (he₀G : G_η e₀)
    (e_η : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).Domain)
    (hi_η : Function.Injective e_η)
    (he_η : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).mem y (e_η a) ↔ ∃ c, M.mem c a ∧ e_η c = y)
    (hv_η : ∀ a s, Check_d M e₀ a s → Qval_d M D_η V_η D_η G_η s (e_η a)) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF D_η V_η D_η G_η
    let hEZF := ZFC.models_zf_l (preserves_zfc_l (hIter.1.stages η D_η V_η hDη hVη).order hZFC hGη)
    let J := kpair_interpretation_l E hEZF.1 (KP.exists_pair (ZF.modelsKP hEZF))
    Ma_d E J (e_η ω) (e_η η) := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hStage_η := hIter.1.stages η D_η V_η hDη hVη
  let E := extension_l M hZF D_η V_η D_η G_η
  have hE : E.Models ZFC := preserves_zfc_l hStage_η.order hZFC hGη
  let hEZF := ZFC.models_zf_l hE
  let hEKP := ZF.modelsKP hEZF
  let J := kpair_interpretation_l E hE.1 (KP.exists_pair hEKP)
  have hPres := ccc_preserves_omega12_l hStage_η.order hZFC hGη hω hκ hη he₀G hCCCη e_η hi_η he_η hv_η
  obtain_dep ⟨_, hωE, hκHart, hκInfE, hηSucc, _⟩ := hPres
  obtain_dep ⟨hκInf, hηInf, _, _⟩ := succ_cardinal_inf_l hZF I hω hκ hη
  have hωκ := hω.subset_limitOrdinal hKP (ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκInf)
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have he₀κ : M.mem e₀ κ := (hZF.1.eq_of_same_members e₀ e' (fun z => iff_of_false (he₀ z) (he' z))) ▸ hωκ e' he'ω
  apply ma_succ_from_kappa_carrier_l hE hωE hκInfE hηSucc
  intro R_set 𝒟' hTop_ex hR_ord hR_ccc h𝒟'Le h𝒟'Dense
  obtain_dep ⟨e_top, he_top_e, he_top⟩ := hTop_ex
  have he_top_eq : e_top = e_η e₀ := hE.1.eq_of_same_members e_top (e_η e₀) fun z =>
    iff_of_false (he_top_e z) (fun hz => by obtain_dep ⟨x, hx, _⟩ := (he_η e₀ z).mp hz; exact he₀ x hx)
  subst e_top
  by_cases h𝒟ne : ∃ D₀, E.mem D₀ 𝒟'
  · obtain ⟨D₀, hD₀⟩ := h𝒟ne
    obtain ⟨f_𝒟, hf_𝒟⟩ := h𝒟'Le
    obtain_dep ⟨S_𝒟, hS_fn, hS_hit⟩ := ZF.injection_retract_l J hEZF hf_𝒟 (fun _ h => h) hD₀
    let ρPS : Env E 2 := (⟨fun _ => e_η κ, fun _ => e_η κ⟩ : Env E 1).push S_𝒟
    let φPS' : UnarySchema 2 := {
      code := closedₛ .existsE (.existsE (.existsE (.conj (.mem (.bound 2) (.bound 5))
        (.conj (.mem (.bound 1) (.bound 5))
          (.conj (kpair_m (.bound 3) (.bound 2) (.bound 1))
            (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 4))
              (.mem (.bound 1) .newest))))))) }
    obtain_dep ⟨P_S, hP_S⟩ := ZF.separation_exists_d hEZF φPS' ρPS (e_η K_sq)
    have specPS u : E.mem u P_S ↔ E.mem u (e_η K_sq) ∧
        ∃ ξ x D, E.mem ξ (e_η κ) ∧ E.mem x (e_η κ) ∧ KPair_d E u ξ x ∧
          E.PairMember J ξ D S_𝒟 ∧ E.mem x D := by
      refine (hP_S u).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φPS', ρPS, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, kpair_sat_l E hE.1, Formula.satisfies_orderedPairMem_iff J, Term.eval_bound]
      rfl
    obtain_dep ⟨τ, hτ_task, hτ_R⟩ :=
      ccc_subset_k_sq_tasks_l hZFC hStage_η.order hGη he₀ hPair hCCCη hPoolSub hPoolDense e_η hv_η R_set
    obtain_dep ⟨F_𝒟, hF_task, hF_PS⟩ :=
      ccc_subset_k_sq_tasks_l hZFC hStage_η.order hGη he₀ hPair hCCCη hPoolSub hPoolDense e_η hv_η P_S
    obtain_dep ⟨γ₁, B_γ1, hγ₁η, hBγ1, hτ_bnd⟩ :=
      ma_task_union_bound_l hZFC hω hκInf hη hΦ he₀ hA hPair hTriv hsη hIter hDη hPoolSub hτ_task
    obtain_dep ⟨γ₂, B_γ2, hγ₂η, hBγ2, hF_bnd⟩ :=
      ma_task_union_bound_l hZFC hω hκInf hη hΦ he₀ hA hPair hTriv hsη hIter hDη hPoolSub hF_task
    obtain_dep ⟨γ, hγη, hγ₁le, hγ₂le⟩ :
        ∃ γ, M.mem γ η ∧ (γ₁ = γ ∨ M.mem γ₁ γ) ∧ (γ₂ = γ ∨ M.mem γ₂ γ) := by
      rcases hη.1.1.wellOrder.linear.compare γ₁ hγ₁η γ₂ hγ₂η with heq | h12 | h21
      · have he := hZF.1.eq_of_same_members γ₁ γ₂ heq
        exact ⟨γ₂, hγ₂η, Or.inl he, Or.inl rfl⟩
      · exact ⟨γ₂, hγ₂η, Or.inr h12, Or.inl rfl⟩
      · exact ⟨γ₁, hγ₁η, Or.inl rfl, Or.inr h21⟩
    obtain_dep ⟨α, hαη, hγα, hαΦ⟩ := hCof τ γ ((hTsp τ).mpr hτ_task) hγη
    have hlink_to_α {β B_β B_α} (hβ_le : β = γ ∨ M.mem β γ) (hBβ : Entry_d M β B_β F)
        (hBα : Entry_d M α B_α F) {q} (hq : M.mem q B_β) : M.mem q B_α := by
      have hSub : M.MemberSubset β α := fun z hz => by
        rcases hβ_le with hβeq | h1
        · exact (hη.1.1.mem hαη).transitive γ hγα z (hβeq ▸ hz)
        · exact (hη.1.1.mem hαη).transitive γ hγα z ((hη.1.1.mem hγη).transitive β h1 z hz)
      obtain ⟨R_β, hRβ⟩ := (hIter.1.relations.2.2 β).mp ((hIter.1.conditions.2.2 β).mpr ⟨B_β, hBβ⟩)
      obtain ⟨R_α, hRα⟩ := (hIter.1.relations.2.2 α).mp ((hIter.1.conditions.2.2 α).mpr ⟨B_α, hBα⟩)
      exact (hIter.1.links β α B_β R_β B_α R_α hBβ hRβ hBα hRα hSub).mem q hq
    obtain_dep ⟨s_α, D_sα, V_sα, B_α, R_α, T_step, W, C_two, S_two, F_two, V_two, T_dec, V_dec, D_step, J_α,
      hs_α, hD_sα, hV_sα, hBα_F, hRα_H, hStep, hW, hTwo, hRepr, hF_two_bij, hV_two, hV₂_iff, hGα_iff, hDec,
      hE_α, e_α, hi_α, he_α, hv_α, hVd, hD_step, hD_step_eq, hRel_equiv, hJ_α, hOrd_J, hSec_gen⟩ :=
      ma_stage_ccc_reflect_l hZFC hω hκ hη hΦ he₀ hA hPair hTriv hsη hIter hDη hVη hCCCη hGη he₀G
        e_η hi_η he_η hv_η hαη hαΦ hR_ord he_top hR_ccc
        (fun B' hB' u W q huW hqW => hlink_to_α hγ₁le hBγ1 hB' (hτ_bnd u W q huW hqW)) hτ_R
    have hF_Bα : ∀ u W q, M.PairMember I u W F_𝒟 → M.mem q W → M.mem q B_α :=
      fun u W q huW hqW => hlink_to_α hγ₂le hBγ2 hBα_F (hF_bnd u W q huW hqW)
    have hStage_α := hIter.1.stages α B_α R_α hBα_F hRα_H
    have hG_α : Generic_d M B_α R_α B_α (First_generic_d M B_α R_α V_two) :=
      two_step_generic_l hStage_α.order hZF hTwo (row_repr_order_l hZF hTwo hStage_α.rows hRepr
        (hIter.1.stages s_α D_sα V_sα hD_sα hV_sα).order)
        (ma_step_rel_name_l hZF I hStage_α.base hPair hTriv hStep) hV_two
    have he₀Gα : First_generic_d M B_α R_α V_two e₀ := (hGα_iff e₀).mpr ⟨hStage_α.base, he₀G⟩
    let E_α := extension_l M hZF B_α R_α B_α (First_generic_d M B_α R_α V_two)
    let hEαZF := ZFC.models_zf_l hE_α
    let hEαKP := ZF.modelsKP hEαZF
    let J_Eα := kpair_interpretation_l E_α hE_α.1 (KP.exists_pair hEαKP)
    obtain_dep ⟨H_Gα, hHGα, _⟩ := Generic_d.value_set_l hZF hStage_α.order hG_α e_α
      (fun a => (gval_check_map_l hStage_α.order hZF hG_α he₀Gα e_α hv_α a (e_α a)).mpr rfl)
    obtain_dep ⟨H_Gη, hHGη, _⟩ := Generic_d.value_set_l hZF hStage_η.order hGη e_η
      (fun a => (gval_check_map_l hStage_η.order hZF hGη he₀G e_η hv_η a (e_η a)).mpr rfl)
    -- `Second_generic_d` 在 `E_α` 中命中每一个稠密集 `D_ξ`
    have hHit_D : ∀ D, E.mem D 𝒟' →
        ∃ b₀, M.mem b₀ κ ∧
          Second_generic_d M hZF B_α R_α B_α (First_generic_d M B_α R_α V_two) V_two (e_α κ) D_step (e_α b₀) ∧
          E.mem (e_η b₀) D := by
      intro D hDD'
      obtain_dep ⟨ξ_E, hξκE, hDξ⟩ := hf_𝒟.1.2.2 D hDD'
      have hξD := hS_hit D ξ_E hDξ
      obtain ⟨ξ, hξκ, rfl⟩ := (he_η κ ξ_E).mp hξκE
      let ρD : Env E_α 3 := ((⟨fun _ => e_α ξ, fun _ => e_α ξ⟩ : Env E_α 1).push (e_α F_𝒟)).push H_Gα
      let φD : UnarySchema 3 := { code := closedₛ ma_dx_alpha_m (.bound 3) (.bound 2) (.bound 1) .newest }
      obtain ⟨D_ξ_α, hD_ξ_α⟩ := ZF.separation_exists_d hEαZF φD ρD (e_α κ)
      have specDξ x : E_α.mem x D_ξ_α ↔ E_α.mem x (e_α κ) ∧
          ∃ u W q, KPair_d E_α u (e_α ξ) x ∧ E_α.PairMember J_Eα u W (e_α F_𝒟) ∧
            E_α.mem q W ∧ E_α.mem q H_Gα := by
        refine (hD_ξ_α x).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φD, ρD, ma_dx_alpha_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          kpair_sat_l E_α hE_α.1, Formula.satisfies_orderedPairMem_iff J_Eα,
          Formula.satisfies_mem_iff]
        rfl
      have hD_ξ_iff x (hxκ : M.mem x κ) : E_α.mem (e_α x) D_ξ_α ↔ E.mem (e_η x) D := by
        obtain_dep ⟨u, hu_kp⟩ := I.total ξ x
        have huK : M.mem u K_sq := (hPair.1 u).mpr ⟨ξ, hξκ, x, hxκ, hu_kp⟩
        have hukp_α : KPair_d E_α (e_α u) (e_α ξ) (e_α x) := image_kpair_l e_α he_α hu_kp
        have hukp_η : KPair_d E (e_η u) (e_η ξ) (e_η x) := image_kpair_l e_η he_η hu_kp
        constructor
        · intro hxDα
          obtain_dep ⟨_, u', W', q', hu'kp, hu'W', hq'W, hq'H⟩ := (specDξ (e_α x)).mp hxDα
          have hu'eq : u' = e_α u := kpair_unique_l E_α hE_α.1 hu'kp hukp_α
          subst u'
          obtain_dep ⟨u₀, W₀, hu₀W₀, hu_eq, hW_eq⟩ := (image_entries_l e_α he_α hF_task.1.1 (e_α u) W').mp hu'W'
          have hu₀eq : u₀ = u := hi_α hu_eq
          subst u₀
          subst W'
          obtain_dep ⟨q₀, hq₀W₀, hq₀_eq⟩ := (he_α W₀ q').mp hq'W
          obtain_dep ⟨q₁, hq₁G, hq₁_eq⟩ := (hHGα q').mp (hq₀_eq ▸ hq'H)
          have hq_eq : q₀ = q₁ := hi_α (hq₀_eq.trans hq₁_eq.symm)
          subst q₁
          have huP : E.mem (e_η u) P_S := (hF_PS u huK).mpr ⟨W₀, q₀, hu₀W₀, hq₀W₀, (hGα_iff q₀).mp hq₁G |>.2⟩
          obtain_dep ⟨_, ξ', x', D', _, _, hukp', hξ'D', hx'D⟩ := (specPS (e_η u)).mp huP
          obtain ⟨hξeq, hxeq⟩ := kpair_injective_l E hukp_η hukp'
          have hξ_eq : ξ' = e_η ξ := hξeq.symm
          have hx_eq : x' = e_η x := hxeq.symm
          subst ξ'
          subst x'
          exact (hS_fn.1.2 (e_η ξ) D' D hξ'D' hξD) ▸ hx'D
        · intro hxD
          have huP : E.mem (e_η u) P_S := (specPS (e_η u)).mpr ⟨(image_member_l e_η hi_η he_η).mpr huK,
            e_η ξ, e_η x, D, (image_member_l e_η hi_η he_η).mpr hξκ,
            (image_member_l e_η hi_η he_η).mpr hxκ, hukp_η, hξD, hxD⟩
          obtain_dep ⟨W₀, q₀, huW₀, hq₀W₀, hq₀G⟩ := (hF_PS u huK).mp huP
          exact (specDξ (e_α x)).mpr ⟨(image_member_l e_α hi_α he_α).mpr hxκ, e_α u, e_α W₀, e_α q₀,
            hukp_α, (image_entries_l e_α he_α hF_task.1.1 (e_α u) (e_α W₀)).mpr ⟨u, W₀, huW₀, rfl, rfl⟩,
            (image_member_l e_α hi_α he_α).mpr hq₀W₀,
            (hHGα (e_α q₀)).mpr ⟨q₀, (hGα_iff q₀).mpr ⟨hF_Bα u W₀ q₀ huW₀ hq₀W₀, hq₀G⟩, rfl⟩⟩
      have hDense_α : Dense_d E_α (e_α κ) J_α (e_α κ) (fun x => E_α.mem x D_ξ_α) (e_α e₀) := by
        intro a ha
        obtain ⟨a₀, ha₀κ, rfl⟩ := (he_α κ a).mp ha.1
        obtain_dep ⟨b', hb'_below, hb'D⟩ := (h𝒟'Dense D hDD').2 (e_η a₀)
          ((image_member_l e_η hi_η he_η).mpr ha₀κ)
          (fun heq => KP.mem_irrefl_d hEKP (e_η κ) (heq ▸ (he_η κ (e_η a₀)).mpr ⟨a₀, ha₀κ, rfl⟩))
        obtain ⟨b₀, hb₀κ, rfl⟩ := (he_η κ b').mp hb'_below.1
        have hba : Entry_d E_α (e_α b₀) (e_α a₀) J_α := (hJ_α (e_α b₀) (e_α a₀)
          ((image_member_l e_α hi_α he_α).mpr hb₀κ) ((image_member_l e_α hi_α he_α).mpr ha₀κ)).mp
          (hD_step_eq ▸ (hRel_equiv b₀ a₀ hb₀κ ha₀κ).mpr hb'_below.2.2)
        exact ⟨e_α b₀, ⟨(image_member_l e_α hi_α he_α).mpr hb₀κ,
          fun heq => KP.mem_irrefl_d hEαKP (e_α κ) (heq ▸ (he_α κ (e_α b₀)).mpr ⟨b₀, hb₀κ, rfl⟩), hba⟩,
          (hD_ξ_iff b₀ hb₀κ).mpr hb'D⟩
      obtain ⟨y₀, hy₀_sec⟩ := hSec_gen.inhabited
      have hy₀_below : Below_d E_α (e_α κ) J_α (e_α κ) y₀ (e_α e₀) := by
        obtain ⟨b₀, hb₀κ, rfl⟩ := (he_α κ y₀).mp hy₀_sec.1
        have hTop := (hJ_α (e_α b₀) (e_α e₀) ((image_member_l e_α hi_α he_α).mpr hb₀κ)
          ((image_member_l e_α hi_α he_α).mpr he₀κ)).mp (hD_step_eq ▸ (hRel_equiv b₀ e₀ hb₀κ he₀κ).mpr
            (he_top (e_η b₀) ((image_member_l e_η hi_η he_η).mpr hb₀κ)))
        exact ⟨hy₀_sec.1, fun h => KP.mem_irrefl_d hEαKP (e_α κ) (h ▸ hy₀_sec.1), hTop⟩
      obtain_dep ⟨z₀, hz₀_sec, hz₀_Dξ⟩ := hSec_gen.meets y₀ hy₀_sec D_ξ_α fun a ha => by
        obtain_dep ⟨b', hb'a, hb'D⟩ := hDense_α a ⟨ha.1, ha.2.1, hOrd_J.trans a y₀ (e_α e₀)
          ha.1 hy₀_below.1 ((image_member_l e_α hi_α he_α).mpr he₀κ) ha.2.2 hy₀_below.2.2⟩
        exact ⟨b', hb'a, hb'D⟩
      obtain ⟨b₀, hb₀κ, rfl⟩ := (he_α κ z₀).mp hz₀_sec.1
      exact ⟨b₀, hb₀κ, hz₀_sec, (hD_ξ_iff b₀ hb₀κ).mp hz₀_Dξ⟩
    -- 构造地面集合 `Pairs_α ⊆ (D_{s_α} × B_α) × κ` 并在 `E_η` 中直接分离出 `F_flt`
    obtain ⟨Prod₁, hProd₁⟩ := ZF.exists_cartesianProduct hZF I D_sα B_α
    obtain ⟨Prod₂, hProd₂⟩ := ZF.exists_cartesianProduct hZF I Prod₁ κ
    let ρP : Env M 5 := ((((⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1).push D_sα).push B_α).push R_α).push F_two
    let φP : UnarySchema 5 := {
      code := closedₛ ma_pairs_α_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    obtain ⟨Pairs_α, hPairs_α⟩ := ZF.separation_exists_d hZF φP ρP Prod₂
    have specPairs w : M.mem w Pairs_α ↔ M.mem w Prod₂ ∧
        ∃ u q p ξ, KPair_d M w u ξ ∧ KPair_d M u q p ∧ M.mem q D_sα ∧ M.mem p B_α ∧
          ∃ c r s c_ξ, Entry_d M c q F_two ∧ KPair_d M c r s ∧
            Entry_d M p r R_α ∧ Check_d M e₀ ξ c_ξ ∧ Eq_force_d M B_α R_α B_α p s c_ξ := by
      refine (hPairs_α w).trans (and_congr_right fun _ => ?_)
      refine (ma_pairs_α_sat_l hZF.1 ρP (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0) w).trans ?_
      simp only [ρP, Term.eval_bound]
      rfl
    let ρF : Env E 4 := (((⟨fun _ => H_Gη, fun _ => H_Gη⟩ : Env E 1).push (e_η κ)).push (e_η Pairs_α)).push R_set
    let φF : UnarySchema 4 := { code := closedₛ ma_flt_mem_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    obtain_dep ⟨F_flt, hF_flt⟩ := ZF.separation_exists_d hEZF φF ρF (e_η κ)
    have specFlt y : E.mem y F_flt ↔ E.mem y (e_η κ) ∧
        ∃ q p x u w, E.mem q H_Gη ∧ E.mem p H_Gη ∧ E.mem x (e_η κ) ∧
          KPair_d E u q p ∧ KPair_d E w u x ∧ E.mem w (e_η Pairs_α) ∧ Entry_d E x y R_set := by
      refine (hF_flt y).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φF, ρF, ma_flt_mem_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, kpair_sat_l E hE.1, entry_sat_l E hE.1]
      rfl
    have hFlt_iff v₀ (hv₀κ : M.mem v₀ κ) :
        E.mem (e_η v₀) F_flt ↔
          Second_generic_d M hZF B_α R_α B_α (First_generic_d M B_α R_α V_two) V_two (e_α κ) D_step (e_α v₀) := by
      constructor
      · intro hvF
        obtain_dep ⟨_, q', p', x', u', w', hq'H, hp'H, hx'κ, hu'kp, hw'kp, hw'P, hxyR⟩ := (specFlt (e_η v₀)).mp hvF
        obtain ⟨q, hqGη, rfl⟩ := (hHGη q').mp hq'H
        obtain ⟨p, hpGη, rfl⟩ := (hHGη p').mp hp'H
        obtain ⟨ξ, hξκ, rfl⟩ := (he_η κ x').mp hx'κ
        obtain_dep ⟨w, hwP, hw_eq⟩ := (he_η Pairs_α w').mp hw'P
        obtain_dep ⟨_, u₀, q₀, p₀, ξ₀, hwkp, hukp, hq₀D, hp₀B, c, r, s, c_ξ, hcq, hckp, hpr, hξchk, hpforce⟩ :=
          (specPairs w).mp hwP
        have hw_kp_E : KPair_d E (e_η w) (e_η u₀) (e_η ξ₀) := image_kpair_l e_η he_η hwkp
        have hu_kp_E : KPair_d E (e_η u₀) (e_η q₀) (e_η p₀) := image_kpair_l e_η he_η hukp
        have hw'_kp_eq : w' = e_η w := hw_eq.symm
        subst w'
        obtain ⟨hu_eq, hξ_eq⟩ := kpair_injective_l E hw'kp hw_kp_E
        have hξ₀ : ξ = ξ₀ := hi_η hξ_eq
        subst ξ₀
        have hu'_eq : u' = e_η u₀ := hu_eq
        subst u'
        obtain_dep ⟨hq_eq, hp_eq⟩ := kpair_injective_l E hu'kp hu_kp_E
        have hq₀ : q = q₀ := hi_η hq_eq
        have hp₀ : p = p₀ := hi_η hp_eq
        subst q₀; subst p₀
        have hc_Vtwo : V_two c := (hV₂_iff c).mpr ⟨hF_two_bij.1.1.input_mem_of_pairMember hcq, q, hcq, hq₀D, hqGη⟩
        have hpGα : First_generic_d M B_α R_α V_two p := (hGα_iff p).mpr ⟨hp₀B, hpGη⟩
        have hsName : Name_d M B_α s := ⟨W, ((two_step_mem_l hTwo hckp).mp (hF_two_bij.1.1.input_mem_of_pairMember hcq)).1, hTwo.closed⟩
        have hcξName : Name_d M B_α c_ξ := check_name_l M (check_range_l M hZF) hStage_α.base hξchk
        have hsVal : Qval_d M B_α R_α B_α (First_generic_d M B_α R_α V_two) s (e_α ξ) := by
          obtain_dep ⟨a', ha'⟩ := name_value_l (R := R_α) (z := B_α) (U := First_generic_d M B_α R_α V_two) hsName
          have hs_eq := (qval_eq_l hStage_α.order hZF hG_α ha' (hv_α ξ c_ξ hξchk)).mp ⟨p, hpGα, hpforce⟩
          exact hs_eq ▸ ha'
        have hEntα : Entry_d E_α (e_α ξ) (e_α v₀) D_step :=
          hD_step_eq ▸ (hRel_equiv ξ v₀ hξκ hv₀κ).mpr hxyR
        exact_pack ⟨(image_member_l e_α hi_α he_α).mpr hv₀κ, c, r, s, e_α ξ, hc_Vtwo, hckp, hsVal, hEntα⟩
      · rintro ⟨_, c, r, s, a, hc_V₂, hckp, hsVal, hEntα⟩
        obtain_dep ⟨hcC, q, hcq, hqD, hqGη⟩ := (hV₂_iff c).mp hc_V₂
        have hrB : M.mem r B_α := ((two_step_mem_l hTwo hckp).mp hcC).2.1.1
        have hrGα : First_generic_d M B_α R_α V_two r :=
          ⟨hrB, c, r, s, hc_V₂, hckp, hStage_α.order.refl r hrB⟩
        have haκE : E_α.mem a (e_α κ) := (two_step_fiber_l hStage_α.order hZF hG_α hTwo he₀Gα
          (hv_α κ A_κ hA) a).mpr ⟨c, r, s, hcC, hrGα, hckp, hsVal⟩
        obtain ⟨ξ, hξκ, rfl⟩ := (he_α κ a).mp haκE
        obtain_dep ⟨c_ξ, hcξ_chk, _, _⟩ := zf_check_l M hZF hStage_α.base ξ
        have hsName : Name_d M B_α s := ⟨W, ((two_step_mem_l hTwo hckp).mp hcC).1, hTwo.closed⟩
        have hcξName : Name_d M B_α c_ξ := check_name_l M (check_range_l M hZF) hStage_α.base hcξ_chk
        obtain_dep ⟨p₀, hp₀Gα, hp₀_eq⟩ := (qval_eq_l hStage_α.order hZF hG_α hsVal (hv_α ξ c_ξ hcξ_chk)).mpr rfl
        obtain_dep ⟨p, hpGα, hpr, hpp₀⟩ := hG_α.directed r p₀ hrGα hp₀Gα
        have ⟨hpB, hpGη⟩ := (hGα_iff p).mp hpGα
        have hp_below_p₀ : Below_d M B_α R_α B_α p p₀ :=
          ⟨hpB, fun he => KP.mem_irrefl_d hKP B_α (he ▸ hpB), hpp₀⟩
        have hpforce : Eq_force_d M B_α R_α B_α p s c_ξ :=
          eq_force_lower_l hStage_α.order hZF hsName hcξName p₀ p (hG_α.proper p₀ hp₀Gα).1 hp_below_p₀ hp₀_eq
        obtain_dep ⟨u, hu_kp⟩ := I.total q p
        obtain_dep ⟨w, hw_kp⟩ := I.total u ξ
        have hwProd : M.mem w Prod₂ := (hProd₂ w).mpr ⟨u, (hProd₁ u).mpr ⟨q, hqD, p, hpB, hu_kp⟩, ξ, hξκ, hw_kp⟩
        have hwPairs : M.mem w Pairs_α := (specPairs w).mpr ⟨hwProd, u, q, p, ξ, hw_kp, hu_kp, hqD, hpB,
          c, r, s, c_ξ, hcq, hckp, hpr, hcξ_chk, hpforce⟩
        have hEntR : Entry_d E (e_η ξ) (e_η v₀) R_set :=
          (hRel_equiv ξ v₀ hξκ hv₀κ).mp (hD_step_eq ▸ hEntα)
        exact (specFlt (e_η v₀)).mpr ⟨(image_member_l e_η hi_η he_η).mpr hv₀κ,
          e_η q, e_η p, e_η ξ, e_η u, e_η w,
          (hHGη (e_η q)).mpr ⟨q, hqGη, rfl⟩, (hHGη (e_η p)).mpr ⟨p, hpGη, rfl⟩,
          (image_member_l e_η hi_η he_η).mpr hξκ,
          image_kpair_l e_η he_η hu_kp, image_kpair_l e_η he_η hw_kp,
          (image_member_l e_η hi_η he_η).mpr hwPairs, hEntR⟩
    -- 验证 `F_flt` 为 `(e_η κ, R_set)` 滤子并命中所有 `D ∈ 𝒟'`
    refine ⟨F_flt, ⟨fun y hy => ⟨((specFlt y).mp hy).1,
        fun he => KP.mem_irrefl_d hEKP (e_η κ) (he ▸ ((specFlt y).mp hy).1)⟩,
      ?_, ?_, ?_⟩, fun D hDD' => ?_⟩
    · obtain ⟨y₀, hy₀_sec⟩ := hSec_gen.inhabited
      obtain ⟨v₀, hv₀κ, rfl⟩ := (he_α κ y₀).mp hy₀_sec.1
      exact ⟨e_η v₀, (hFlt_iff v₀ hv₀κ).mpr hy₀_sec⟩
    · intro x y hxF hyκ hxy
      obtain ⟨x₀, hx₀κ, rfl⟩ := (he_η κ x).mp ((specFlt x).mp hxF).1
      obtain ⟨y₀, hy₀κ, rfl⟩ := (he_η κ y).mp hyκ
      have hx_sec := (hFlt_iff x₀ hx₀κ).mp hxF
      have hxy_J : Entry_d E_α (e_α x₀) (e_α y₀) J_α := (hJ_α (e_α x₀) (e_α y₀)
        ((image_member_l e_α hi_α he_α).mpr hx₀κ) ((image_member_l e_α hi_α he_α).mpr hy₀κ)).mp
        (hD_step_eq ▸ (hRel_equiv x₀ y₀ hx₀κ hy₀κ).mpr hxy)
      exact (hFlt_iff y₀ hy₀κ).mpr (hSec_gen.upward (e_α x₀) (e_α y₀) hx_sec
        ((image_member_l e_α hi_α he_α).mpr hy₀κ) hxy_J)
    · intro x y hxF hyF
      obtain ⟨x₀, hx₀κ, rfl⟩ := (he_η κ x).mp ((specFlt x).mp hxF).1
      obtain ⟨y₀, hy₀κ, rfl⟩ := (he_η κ y).mp ((specFlt y).mp hyF).1
      obtain_dep ⟨z, hz_sec, hzx, hzy⟩ := hSec_gen.directed (e_α x₀) (e_α y₀)
        ((hFlt_iff x₀ hx₀κ).mp hxF) ((hFlt_iff y₀ hy₀κ).mp hyF)
      obtain ⟨z₀, hz₀κ, rfl⟩ := (he_α κ z).mp hz_sec.1
      have hzx_R := (hRel_equiv z₀ x₀ hz₀κ hx₀κ).mp (hD_step_eq ▸ (hJ_α (e_α z₀) (e_α x₀)
        ((image_member_l e_α hi_α he_α).mpr hz₀κ) ((image_member_l e_α hi_α he_α).mpr hx₀κ)).mpr hzx)
      have hzy_R := (hRel_equiv z₀ y₀ hz₀κ hy₀κ).mp (hD_step_eq ▸ (hJ_α (e_α z₀) (e_α y₀)
        ((image_member_l e_α hi_α he_α).mpr hz₀κ) ((image_member_l e_α hi_α he_α).mpr hy₀κ)).mpr hzy)
      exact ⟨e_η z₀, (hFlt_iff z₀ hz₀κ).mpr hz_sec, hzx_R, hzy_R⟩
    · obtain_dep ⟨b₀, hb₀κ, hb₀_sec, hb₀D⟩ := hHit_D D hDD'
      exact ⟨e_η b₀, (hFlt_iff b₀ hb₀κ).mpr hb₀_sec, hb₀D⟩
  · let ρ0 : Env E 2 := (⟨fun _ => e_η e₀, fun _ => e_η e₀⟩ : Env E 1).push R_set
    let φ0 : UnarySchema 2 := { code := closedₛ entry_m (.bound 2) .newest (.bound 1) }
    obtain ⟨F₀, hF₀⟩ := ZF.separation_exists_d hEZF φ0 ρ0 (e_η κ)
    have specF0 q : E.mem q F₀ ↔ E.mem q (e_η κ) ∧ Entry_d E (e_η e₀) q R_set := by
      refine (hF₀ q).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φ0, entry_sat_l E hE.1, Definitional.Term.eval_newest,
        Term.eval_bound_one_push, Term.eval_bound_two_push]
      rfl
    refine ⟨F₀, ⟨fun q hq => ⟨((specF0 q).mp hq).1, fun he => KP.mem_irrefl_d hEKP (e_η κ) (he ▸ ((specF0 q).mp hq).1)⟩,
      ⟨e_η e₀, (specF0 (e_η e₀)).mpr ⟨(image_member_l e_η hi_η he_η).mpr he₀κ,
        hR_ord.refl (e_η e₀) ((image_member_l e_η hi_η he_η).mpr he₀κ)⟩⟩,
      fun q r hq hr hqr => (specF0 r).mpr ⟨hr, hR_ord.trans (e_η e₀) q r
        ((image_member_l e_η hi_η he_η).mpr he₀κ) ((specF0 q).mp hq).1 hr ((specF0 q).mp hq).2 hqr⟩,
      fun q₁ q₂ hq₁ hq₂ => ⟨e_η e₀, (specF0 (e_η e₀)).mpr ⟨(image_member_l e_η hi_η he_η).mpr he₀κ,
          hR_ord.refl (e_η e₀) ((image_member_l e_η hi_η he_η).mpr he₀κ)⟩,
        ((specF0 q₁).mp hq₁).2, ((specF0 q₂).mp hq₂).2⟩⟩,
      fun D hD => False.elim (h𝒟ne ⟨D, hD⟩)⟩

end MainExtension

end YesMetaZFC.SetTheory.Pmax.Prep

