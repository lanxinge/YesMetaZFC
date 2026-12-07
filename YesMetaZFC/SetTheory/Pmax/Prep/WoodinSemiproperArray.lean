import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperPull
import YesMetaZFC.SetTheory.Cumulative

/-! # §7.3a `NS_κ⁺` 预稠密族向落入 `V_η` 的 nice 名称阵列的混合回拉（阵列构造）

实现 `ns_nice_array_from_ext_l`：在 `Coll(ω₁, < η)` 扩张 `E = M[G]` 中，将任意由 `e_η(ω)`
索引、且逐项可由 `e_η(η)` 满射枚举的 `NS_{e_η(κ)}⁺` 预稠密族序列 `(A'_n)_{n < ω}` 回拉为地模型
中满足 `Ns_nice_array_d` 的 ω×η 阶名称阵列 `T_arr`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.InnerModel
universe u

section BoundHelpers

private theorem arr_eval_bound_thirteen_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 13)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 13) = Definitional.Term.eval ρ (.bound 12) := rfl

private theorem arr_eval_bound_fourteen_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 14)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 14) = Definitional.Term.eval ρ (.bound 13) := rfl

private theorem arr_eval_bound_fifteen_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 15)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 15) = Definitional.Term.eval ρ (.bound 14) := rfl

private theorem arr_eval_bound_sixteen_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 16)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 16) = Definitional.Term.eval ρ (.bound 15) := rfl

end BoundHelpers

section ArrayAssembly

/-- 为单个行指标 `n ∈ ω` 构造并均匀化 `F_n : η → V_η` 及其全套可定义回拉证人。 -/
private theorem arr_row_build_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η B_η R_η e₀ p₀ α_F A_perp K_perp n c_n : M.Domain}
    (hω : M.IsOmega ω) (_hωκ : M.mem ω κ) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (O : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B_η) (he₀η : M.mem e₀ η)
    (hBsubV : M.MemberSubset B_η V_η)
    (hKperpNice : Lcoll_nice_sub_d M e₀ κ B_η K_perp) (hKperpV : M.mem K_perp V_η)
    (hKperpMem : ∀ w, M.mem w K_perp →
      ∃ α s a, M.mem α κ ∧ Check_d M e₀ α s ∧ M.mem a A_perp ∧ KPair_d M w s a)
    (hKperpCov : ∀ α c_α a, M.mem α κ → Check_d M e₀ α c_α → M.mem a A_perp → Entry_d M c_α a K_perp)
    (_hcn : Check_d M e₀ n c_n) :
    ∃ F_n, M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) F_n ∧
      M.IsDomainOf (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η F_n ∧
      (∀ ξ τ, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ξ τ F_n →
        Lcoll_nice_sub_d M e₀ κ B_η τ ∧ M.mem τ V_η) ∧
      (∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_α c_ξ q,
        Check_d M e₀ α c_α → Check_d M e₀ ξ c_ξ → Entry_d M c_α q τ → ¬ M.mem q A_perp →
          Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
            (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q) ∧
      (∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_ξ c_α r,
        Check_d M e₀ ξ c_ξ → Check_d M e₀ α c_α → Below_d M B_η R_η B_η r p₀ →
        Forces_d M B_η R_η B_η arr_mem_m
          (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) r →
        ∃ q, Entry_d M c_α q τ ∧ Cmp_d M B_η R_η B_η r q) ∧
      (M.mem e₀ η ∧ ∃ τ₀, Entry_d M e₀ τ₀ F_n ∧
        ∀ α, M.mem α κ → ∀ c_α, Check_d M e₀ α c_α → ∀ a, M.mem a A_perp → Entry_d M c_α a τ₀) := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let _ := n
  let ρXi : Env M 9 := (⟨Fin.elim0, fun _ => B_η⟩ : Env M 0) |>.push B_η |>.push R_η |>.push e₀
    |>.push p₀ |>.push κ |>.push α_F |>.push c_n |>.push A_perp |>.push K_perp
  let φXi : BinarySchema 9 := {
    code := closedₛ[⟨lcoll_nice_sub_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
      (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, ⟨rfl, rfl⟩,
        check_m_freeClosed _ _ _ rfl rfl rfl, check_m_freeClosed _ _ _ rfl rfl rfl,
        kpair_m_freeClosed _ _ _ rfl rfl rfl, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
        force_at_closed_l _ _ _ _ _ _ arr_mem_m_freeClosed (arr_term4_closed_l rfl rfl rfl rfl) rfl rfl rfl rfl⟩,
      (Formula.forallMem_freeClosed _ _).mpr ⟨rfl,
        check_m_freeClosed _ _ _ rfl rfl rfl, check_m_freeClosed _ _ _ rfl rfl rfl,
        below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
        force_at_closed_l _ _ _ _ _ _ arr_mem_m_freeClosed (arr_term4_closed_l rfl rfl rfl rfl) rfl rfl rfl rfl,
        entry_m_freeClosed _ _ _ rfl rfl rfl, cmp_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩,
      ⟨⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩,
       ⟨⟨rfl, rfl⟩, (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩⟩⟩⟩] .conj (lcoll_nice_sub_m (.bound 8) (.bound 6) (.bound 10) .newest)
      (.existsE (.conj (Formula.forallMem (.bound 0) (.existsE (.existsE (.existsE (.existsE
          (.conj (.mem (.bound 3) (.bound 12))
          (.conj (check_m (.bound 14) (.bound 3) (.bound 2))
          (.conj (check_m (.bound 14) (.bound 7) (.bound 1))
          (.conj (kpair_m (.bound 4) (.bound 2) .newest)
          (.conj (below_m (.bound 16) (.bound 15) (.bound 16) .newest (.bound 13))
            (force_at_m arr_mem_m
              (arr_term4_d (.bound 2) (.bound 1) (.bound 10) (.bound 11))
              (.bound 16) (.bound 15) (.bound 16) .newest)))))))))))
        (.conj (Formula.forallMem (.bound 7) (.forallE (.forallE (.forallE
            (.imp (check_m (.bound 13) (.bound 6) (.bound 2))
            (.imp (check_m (.bound 13) (.bound 3) (.bound 1))
            (.imp (below_m (.bound 15) (.bound 14) (.bound 15) .newest (.bound 12))
            (.imp (force_at_m arr_mem_m
                (arr_term4_d (.bound 1) (.bound 2) (.bound 9) (.bound 10))
                (.bound 15) (.bound 14) (.bound 15) .newest)
              (.existsE (.conj (entry_m (.bound 2) .newest (.bound 5))
                (cmp_m (.bound 16) (.bound 15) (.bound 16) (.bound 1) .newest)))))))))))
          (.conj (.imp (.forallE (.neg (.mem .newest (.bound 3))))
              (.forallE (.iff (.mem .newest (.bound 2))
                (.disj (.mem .newest (.bound 1)) (.mem .newest (.bound 4))))))
            (.imp (.neg (.forallE (.neg (.mem .newest (.bound 3)))))
              (Formula.extensionalEq (.bound 1) .newest)))))) }
  have hXiSpec ξ τ : φXi.denote ρXi ξ τ ↔
      Lcoll_nice_sub_d M e₀ κ B_η τ ∧
      ∃ P_ξ,
        (∀ w, M.mem w P_ξ → ∃ α c_α c_ξ q, M.mem α κ ∧ Check_d M e₀ α c_α ∧ Check_d M e₀ ξ c_ξ ∧
          KPair_d M w c_α q ∧ Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
            (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q) ∧
        (∀ α, M.mem α κ → ∀ c_ξ c_α r, Check_d M e₀ ξ c_ξ → Check_d M e₀ α c_α →
          Below_d M B_η R_η B_η r p₀ → Forces_d M B_η R_η B_η arr_mem_m
            (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) r →
          ∃ q, Entry_d M c_α q P_ξ ∧ Cmp_d M B_η R_η B_η r q) ∧
        ((∀ x, ¬ M.mem x ξ) → ∀ w, M.mem w τ ↔ M.mem w P_ξ ∨ M.mem w K_perp) ∧
        (¬ (∀ x, ¬ M.mem x ξ) → τ = P_ξ) := by
    dsimp only [φXi]
    rw [BinarySchema.denote_iff, YesMetaZFC.SetTheory.Definitional.ClosedFormula.erase_of_open, Formula.satisfies_conj_iff, lcoll_nice_sub_sat_l hZF.1]
    refine and_congr Iff.rfl ?_
    rw [Formula.satisfies_exists_iff]
    refine exists_congr fun P_ξ => ?_
    rw [Formula.satisfies_conj_iff]
    refine and_congr ?_ ?_
    · simp only [Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, check_sat_l M hZF.1,
        kpair_sat_l M hZF.1, below_sat_l M hZF.1, force_at_sat_l, Definitional.Term.eval_newest]
      refine forall_congr' fun w => imp_congr_right fun _ =>
        exists_congr fun α => exists_congr fun c_α => exists_congr fun c_ξ => exists_congr fun q => ?_
      simp only [ρXi, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push, Term.eval_bound_five_push, Term.eval_bound_six_push,
        Term.eval_bound_seven_push, arr_eval_bound_eight_push, arr_eval_bound_nine_push,
        arr_eval_bound_ten_push, arr_eval_bound_eleven_push, arr_eval_bound_twelve_push,
        arr_eval_bound_thirteen_push, arr_eval_bound_fourteen_push, arr_eval_bound_fifteen_push,
        arr_eval_bound_sixteen_push]
      repeat apply and_congr Iff.rfl
      refine forces_env_l hZF.1 arr_mem_m arr_mem_m_freeClosed _ _ ?_ q
      intro ⟨k, _⟩
      match k with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
    · rw [Formula.satisfies_conj_iff]
      refine and_congr ?_ ?_
      · simp only [Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
          Formula.satisfies_imp_iff, check_sat_l M hZF.1, below_sat_l M hZF.1,
          force_at_sat_l, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          entry_sat_l M hZF.1, cmp_sat_l M hZF.1, Term.eval_bound_seven_push]
        refine forall_congr' fun α => imp_congr_right fun _ =>
          forall_congr' fun c_ξ => forall_congr' fun c_α => forall_congr' fun r => ?_
        simp only [ρXi, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
          Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
          Term.eval_bound_four_push, Term.eval_bound_five_push, Term.eval_bound_six_push,
          Term.eval_bound_seven_push, arr_eval_bound_eight_push, arr_eval_bound_nine_push,
          arr_eval_bound_ten_push, arr_eval_bound_eleven_push, arr_eval_bound_twelve_push,
          arr_eval_bound_thirteen_push, arr_eval_bound_fourteen_push, arr_eval_bound_fifteen_push,
          arr_eval_bound_sixteen_push]
        refine imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr ?_ Iff.rfl)))
        refine forces_env_l hZF.1 arr_mem_m arr_mem_m_freeClosed _ _ ?_ r
        intro ⟨k, _⟩
        match k with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
      · simp only [Formula.satisfies_conj_iff, Formula.satisfies_imp_iff,
          Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_disj_iff,
          Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_extensionalEq_iff_eq hZF.1, ρXi, Definitional.Term.eval_newest,
          Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
          Term.eval_bound_three_push, Term.eval_bound_four_push]
  obtain_dep ⟨F_n, hFn, hFnSpec⟩ := ZFC.uniformize_formula_l I hZFC φXi ρXi (X := η) (Y := V_η) (fun ξ hξ => by
    obtain_dep ⟨c_ξ, hcξ, _, _⟩ := zf_check_l M hZF he₀B ξ
    let ρAl : Env M 7 := (⟨Fin.elim0, fun _ => B_η⟩ : Env M 0) |>.push B_η |>.push R_η |>.push e₀
      |>.push p₀ |>.push α_F |>.push c_n |>.push c_ξ
    let φAl : BinarySchema 7 := {
      code := closedₛ[⟨check_m_freeClosed _ _ _ rfl rfl rfl,
        (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, ⟨rfl, rfl⟩,
          (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
          below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
          force_at_closed_l _ _ _ _ _ _ arr_mem_m_freeClosed (arr_term4_closed_l rfl rfl rfl rfl) rfl rfl rfl rfl⟩,
        antichain_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
        ⟨⟨rfl, rfl⟩, (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
          below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
          force_at_closed_l _ _ _ _ _ _ arr_mem_m_freeClosed (arr_term4_closed_l rfl rfl rfl rfl) rfl rfl rfl rfl,
          ⟨rfl, rfl⟩, cmp_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, kpair_m_freeClosed _ _ _ rfl rfl rfl⟩] .existsE (.existsE (.conj (check_m (.bound 8) (.bound 3) (.bound 1))
        (.conj (Formula.forallMem .newest
            (.conj (.mem .newest (.bound 11))
              (.conj (.neg (Formula.extensionalEq .newest (.bound 11)))
                (.conj (below_m (.bound 11) (.bound 10) (.bound 11) .newest (.bound 8))
                  (force_at_m arr_mem_m
                    (arr_term4_d (.bound 2) (.bound 5) (.bound 6) (.bound 7))
                    (.bound 11) (.bound 10) (.bound 11) .newest)))))
          (.conj (antichain_m (.bound 10) (.bound 9) (.bound 10) .newest)
            (.conj (.forallE (.imp (.mem .newest (.bound 11))
                (.imp (.neg (Formula.extensionalEq .newest (.bound 11)))
                (.imp (below_m (.bound 11) (.bound 10) (.bound 11) .newest (.bound 8))
                (.imp (force_at_m arr_mem_m
                    (arr_term4_d (.bound 2) (.bound 5) (.bound 6) (.bound 7))
                    (.bound 11) (.bound 10) (.bound 11) .newest)
                  (.existsE (.conj (.mem .newest (.bound 2))
                    (cmp_m (.bound 12) (.bound 11) (.bound 12) (.bound 1) .newest))))))))
              (.forallE (.iff (.mem .newest (.bound 3))
                (.existsE (.conj (.mem .newest (.bound 2)) (kpair_m (.bound 1) (.bound 3) .newest)))))))))) }
    have hAlSpec α P : φAl.denote ρAl α P ↔
        ∃ c_α A_α, Check_d M e₀ α c_α ∧
          (∀ q, M.mem q A_α → M.mem q B_η ∧ q ≠ B_η ∧ Below_d M B_η R_η B_η q p₀ ∧
            Forces_d M B_η R_η B_η arr_mem_m
              (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q) ∧
          Antichain_d M B_η R_η B_η A_α ∧
          (∀ q, M.mem q B_η → q ≠ B_η → Below_d M B_η R_η B_η q p₀ →
            Forces_d M B_η R_η B_η arr_mem_m
              (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q →
            ∃ a, M.mem a A_α ∧ Cmp_d M B_η R_η B_η q a) ∧
          ∀ w, M.mem w P ↔ ∃ q, M.mem q A_α ∧ KPair_d M w c_α q := by
      dsimp only [φAl]
      simp only [schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        check_sat_l M hZF.1, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
        Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, below_sat_l M hZF.1, force_at_sat_l,
        antichain_sat_l M hZF.1, cmp_sat_l M hZF.1, kpair_sat_l M hZF.1, Formula.satisfies_iff_iff]
      refine exists_congr fun c_α => exists_congr fun A_α => ?_
      simp only [ρAl, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push, Term.eval_bound_five_push, Term.eval_bound_six_push,
        Term.eval_bound_seven_push, arr_eval_bound_eight_push, arr_eval_bound_nine_push,
        arr_eval_bound_ten_push, arr_eval_bound_eleven_push, arr_eval_bound_twelve_push]
      refine and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))
      · refine forall_congr' fun q => imp_congr_right fun _ =>
          and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
        refine forces_env_l hZF.1 arr_mem_m arr_mem_m_freeClosed _ _ ?_ q
        intro ⟨k, _⟩
        match k with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
      · refine forall_congr' fun q => imp_congr_right fun _ =>
          imp_congr_right fun _ => imp_congr_right fun _ => imp_congr ?_ Iff.rfl
        refine forces_env_l hZF.1 arr_mem_m arr_mem_m_freeClosed _ _ ?_ q
        intro ⟨k, _⟩
        match k with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
    obtain_dep ⟨F_α, hFα, hFαSpec⟩ := ZFC.uniformize_formula_l I hZFC φAl ρAl (X := κ) (Y := V_η) (fun α hα => by
      obtain_dep ⟨c_α, hcα, _, _⟩ := zf_check_l M hZF he₀B α
      let ρD : Env M 8 := ρAl.push c_α
      let φD : UnarySchema 8 := {
        code := closedₛ[⟨(Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
          below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
          force_at_closed_l _ _ _ _ _ _ arr_mem_m_freeClosed (arr_term4_closed_l rfl rfl rfl rfl) rfl rfl rfl rfl⟩] .conj (.neg (Formula.extensionalEq .newest (.bound 8)))
          (.conj (below_m (.bound 8) (.bound 7) (.bound 8) .newest (.bound 5))
            (force_at_m arr_mem_m
              (arr_term4_d (.bound 1) (.bound 2) (.bound 3) (.bound 4))
              (.bound 8) (.bound 7) (.bound 8) .newest)) }
      obtain ⟨D_α, hDα⟩ := ZF.separation_exists_d hZF φD ρD B_η
      have hDαSpec q : M.mem q D_α ↔ M.mem q B_η ∧ q ≠ B_η ∧ Below_d M B_η R_η B_η q p₀ ∧
          Forces_d M B_η R_η B_η arr_mem_m
            (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q := by
        refine (hDα q).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φD, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
          Formula.satisfies_extensionalEq_iff_eq hZF.1, below_sat_l M hZF.1, force_at_sat_l,
          ρD, ρAl, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
          Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
          Term.eval_bound_four_push, Term.eval_bound_five_push, Term.eval_bound_six_push,
          Term.eval_bound_seven_push, arr_eval_bound_eight_push]
        refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
        refine forces_env_l hZF.1 arr_mem_m arr_mem_m_freeClosed _ _ ?_ q
        intro ⟨k, _⟩
        match k with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
      obtain_dep ⟨A_α, hAsub, hAanti, hAmax⟩ := antichain_subset_l hZFC O D_α
      have hAless := lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη hAanti
      obtain_dep ⟨μ_α, hμαη, hAleq⟩ := ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hAless
      let ρPair : Env M 1 := (⟨Fin.elim0, fun _ => c_α⟩ : Env M 0).push c_α
      let ψPair : BinarySchema 1 := { code := closedₛ kpair_m .newest (.bound 2) (.bound 1) }
      have hψPair q w : ψPair.denote ρPair q w ↔ KPair_d M w c_α q := by
        simp only [schema_eval, ψPair, ρPair, kpair_sat_l M hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_zero_push,
          Term.eval_bound_one_push, Term.eval_bound_two_push]
      obtain ⟨P_α, hPα⟩ := ZF.exists_functionalImageOn hZF ψPair ρPair A_α
        (fun q _ => let ⟨w, hw⟩ := I.total c_α q; ⟨w, (hψPair q w).mpr hw⟩)
        (fun q _ w₁ w₂ h1 h2 => kpair_unique_l M hZF.1 ((hψPair q w₁).mp h1) ((hψPair q w₂).mp h2))
      have hPαSpec w : M.mem w P_α ↔ ∃ q, M.mem q A_α ∧ KPair_d M w c_α q :=
        (hPα w).trans (exists_congr fun q => and_congr_right fun _ => hψPair q w)
      have hcαV := lcoll_check_v_mem_l hZFC hRegη hVη he₀ α c_α
        (hRegη.isCardinal.1.transitive κ hκη α hα) hcα
      have hPsubV : M.MemberSubset P_α V_η := fun w hw => by
        obtain_dep ⟨q, hqA, hKw⟩ := (hPαSpec w).mp hw
        have hqB := ((hDαSpec q).mp (hAsub q hqA)).1
        exact wd_pair_mem_l hZF hVη hRegη.isLimitOrdinal hcαV (hBsubV q hqB) hKw
      obtain_dep ⟨G_p, hGpFun, hGpSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψPair ρPair
        (source := A_α) (target := P_α)
        (fun q _ => let ⟨w, hw⟩ := I.total c_α q; ⟨w, (hψPair q w).mpr hw⟩)
        (fun q _ w₁ w₂ h1 h2 => kpair_unique_l M hZF.1 ((hψPair q w₁).mp h1) ((hψPair q w₂).mp h2))
        (fun q w hq hw => (hPαSpec w).mpr ⟨q, hq, (hψPair q w).mp hw⟩)
      have hPleq : M.CardinalLessOrEqual I P_α μ_α := by
        have hSurj : M.IsSetSurjectiveOnto I G_p A_α P_α := fun w hw => by
          obtain_dep ⟨q, hqA, hKw⟩ := (hPαSpec w).mp hw
          exact ⟨q, hqA, (hGpSpec q w).mpr ⟨hqA, (hψPair q w).mpr hKw⟩⟩
        obtain_dep ⟨gA, hgA⟩ := hAleq
        obtain_dep ⟨gS, hgS⟩ := ZFC.surjection_bound_l I hZFC hGpFun hSurj
        exact ZF.exists_compositionInjection hZF I hgS hgA
      have hPless : M.CardinalLess I P_α η := by
        obtain_dep ⟨fP, hfP⟩ := hPleq
        obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive μ_α hμαη)
        refine ⟨ZF.exists_compositionInjection hZF I hfP hinc, fun hEq => ?_⟩
        obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
        exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hμαη
          (ZF.exists_compositionInjection hZF I hgE.1 hfP)
      have hPV := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hPsubV hPless
      exact ⟨P_α, hPV, (hAlSpec α P_α).mpr ⟨c_α, A_α, hcα, fun q hq => (hDαSpec q).mp (hAsub q hq),
        hAanti, fun q hqB hne hbelow hfrc => hAmax q ((hDαSpec q).mpr ⟨hqB, hne, hbelow, hfrc⟩) hqB hne, hPαSpec⟩⟩)
    obtain_dep ⟨C_fam, hCfam⟩ := ZF.exists_range_of_setFunction hZF I hFα.1 hFα.2.1
    obtain ⟨P_ξ, hPξU⟩ := KP.exists_union hKP C_fam
    have hPξNice : Lcoll_nice_sub_d M e₀ κ B_η P_ξ := fun w hw => by
      obtain_dep ⟨P, hPC, hwP⟩ := (hPξU w).mp hw
      obtain ⟨α, hαP⟩ := (hCfam P).mp hPC
      obtain_dep ⟨c_α, A_α, hcα, hAsub, _, _, hPspec⟩ := (hAlSpec α P).mp (hFαSpec α P hαP)
      obtain_dep ⟨q, hqA, hKw⟩ := (hPspec w).mp hwP
      exact_pack ⟨α, c_α, q, hFα.input_mem_of_pairMember hαP, hcα, (hAsub q hqA).1, (hAsub q hqA).2.1, hKw⟩
    have hPξSubV : M.MemberSubset P_ξ V_η := fun w hw => by
      obtain_dep ⟨α, s, q, hακ, hs, hqB, _, hKw⟩ := hPξNice w hw
      exact wd_pair_mem_l hZF hVη hRegη.isLimitOrdinal
        (lcoll_check_v_mem_l hZFC hRegη hVη he₀ α s (hRegη.isCardinal.1.transitive κ hκη α hακ) hs)
        (hBsubV q hqB) hKw
    have hCleqκ : M.CardinalLessOrEqual I C_fam κ := by
      have hSurj : M.IsSetSurjectiveOnto I F_α κ C_fam := fun P hP => by
        obtain ⟨α, hαP⟩ := (hCfam P).mp hP
        exact ⟨α, hFα.input_mem_of_pairMember hαP, hαP⟩
      have hSubF : M.IsSetFunctionFromTo I F_α κ C_fam :=
        ⟨hFα.1, hFα.2.1, fun α hα => let ⟨P, _, hαP⟩ := hFα.2.2 α hα; ⟨P, (hCfam P).mpr ⟨α, hαP⟩, hαP⟩⟩
      exact ZFC.surjection_bound_l I hZFC hSubF hSurj
    obtain_dep ⟨ν, hνη, hPξleq⟩ := ZFC.small_union_l I hZFC hω hRegη hωη hκη hCleqκ hPξU (fun P hPC => by
      obtain ⟨α, hαP⟩ := (hCfam P).mp hPC
      have hPV := hFα.output_mem_of_pairMember hαP
      have hPη : M.CardinalLess I P η := by
        have hH := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
        obtain_dep ⟨T, μ, hT, hμη, hTleq⟩ := (hH P).mp hPV
        obtain_dep ⟨fT, hfT⟩ := hTleq
        obtain_dep ⟨incT, hincT⟩ := ZF.exists_inclusionInjection hZF I (hT.1 P hT.2.1)
        obtain ⟨incμ, hincμ⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive μ hμη)
        obtain ⟨fPleq, hPleqμ⟩ := ZF.exists_compositionInjection hZF I hincT hfT
        refine ⟨ZF.exists_compositionInjection hZF I hPleqμ hincμ, fun hEq => ?_⟩
        obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
        exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hμη
          (ZF.exists_compositionInjection hZF I hgE.1 hPleqμ)
      exact ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hPη)
    have hPξLess : M.CardinalLess I P_ξ η := by
      obtain_dep ⟨fP, hfP⟩ := hPξleq
      obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive ν hνη)
      refine ⟨ZF.exists_compositionInjection hZF I hfP hinc, fun hEq => ?_⟩
      obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
      exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hνη
        (ZF.exists_compositionInjection hZF I hgE.1 hfP)
    have hPξV := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hPξSubV hPξLess
    have hPξSound : ∀ w, M.mem w P_ξ → ∃ α c_α c_ξ' q, M.mem α κ ∧ Check_d M e₀ α c_α ∧ Check_d M e₀ ξ c_ξ' ∧
        KPair_d M w c_α q ∧ Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
          (arr_env4_d c_α c_ξ' c_n α_F (fun _ => B_η)) q := fun w hw => by
      obtain_dep ⟨P, hPC, hwP⟩ := (hPξU w).mp hw
      obtain ⟨α, hαP⟩ := (hCfam P).mp hPC
      obtain_dep ⟨c_α, A_α, hcα, hAsub, _, _, hPspec⟩ := (hAlSpec α P).mp (hFαSpec α P hαP)
      obtain_dep ⟨q, hqA, hKw⟩ := (hPspec w).mp hwP
      exact_pack ⟨α, c_α, c_ξ, q, hFα.input_mem_of_pairMember hαP, hcα, hcξ, hKw, (hAsub q hqA).2.2⟩
    have hPξComp : ∀ α, M.mem α κ → ∀ c_ξ' c_α r, Check_d M e₀ ξ c_ξ' → Check_d M e₀ α c_α →
        Below_d M B_η R_η B_η r p₀ → Forces_d M B_η R_η B_η arr_mem_m
          (arr_env4_d c_α c_ξ' c_n α_F (fun _ => B_η)) r →
        ∃ q, Entry_d M c_α q P_ξ ∧ Cmp_d M B_η R_η B_η r q := fun α hα c_ξ' c_α r hcξ' hcα hr hfrc => by
      obtain_dep ⟨P, _, hαP⟩ := hFα.2.2 α hα
      obtain_dep ⟨c_α', A_α, hcα', _, _, hAmax, hPspec⟩ := (hAlSpec α P).mp (hFαSpec α P hαP)
      have hEqcα := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ α c_α c_α' hcα hcα'
      have hEqcξ := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ ξ c_ξ' c_ξ hcξ' hcξ
      subst hEqcα; subst hEqcξ
      obtain_dep ⟨a, haA, hCmp⟩ := hAmax r hr.1 hr.2.1 hr hfrc
      obtain_dep ⟨w, hKw⟩ := I.total c_α a
      exact ⟨a, ⟨w, hKw, (hPξU w).mpr ⟨P, (hCfam P).mpr ⟨α, hαP⟩, (hPspec w).mpr ⟨a, haA, hKw⟩⟩⟩, hCmp⟩
    by_cases hξEmpty : ∀ x, ¬ M.mem x ξ
    · obtain ⟨τ, hτU⟩ := KP.exists_unionOfTwo hKP P_ξ K_perp
      have hτNice : Lcoll_nice_sub_d M e₀ κ B_η τ := fun w hw =>
        ((hτU w).mp hw).elim (hPξNice w) (hKperpNice w)
      obtain_dep ⟨α₀, V₀, hα₀η, hV₀, hInV₀⟩ := ZF.v_list_bound_l I hZF hVη hRegη.isLimitOrdinal
        [P_ξ, K_perp] (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hPξV
          · rw [List.mem_singleton.mp hx]; exact hKperpV)
      have hτSubV₀ : M.MemberSubset τ V₀ := fun w hw => by
        rcases (hτU w).mp hw with hwP | hwK
        · exact v_transitive_l I hV₀ P_ξ (hInV₀ P_ξ (by simp)) w hwP
        · exact v_transitive_l I hV₀ K_perp (hInV₀ K_perp (by simp)) w hwK
      have hτV : M.mem τ V_η := (ZF.v_unfold_l I hZF hVη τ).mpr ⟨α₀, V₀, hα₀η, hV₀, hτSubV₀⟩
      exact ⟨τ, hτV, (hXiSpec ξ τ).mpr ⟨hτNice, P_ξ, hPξSound, hPξComp, fun _ => hτU, fun h => (h hξEmpty).elim⟩⟩
    · exact ⟨P_ξ, hPξV, (hXiSpec ξ P_ξ).mpr ⟨hPξNice, P_ξ, hPξSound, hPξComp,
        fun h => (hξEmpty h).elim, fun _ => rfl⟩⟩)
  have hNiceAll : ∀ ξ τ, M.PairMember I ξ τ F_n → Lcoll_nice_sub_d M e₀ κ B_η τ ∧ M.mem τ V_η := by
    intro ξ τ hξτ
    have hτV := hFn.output_mem_of_pairMember hξτ
    exact ⟨((hXiSpec ξ τ).mp (hFnSpec ξ τ hξτ)).1, hτV⟩
  have hSoundAll : ∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_α c_ξ q,
      Check_d M e₀ α c_α → Check_d M e₀ ξ c_ξ → Entry_d M c_α q τ → ¬ M.mem q A_perp →
      Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
        (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q := by
    intro ξ hξ τ hEnt α hα c_α c_ξ q hcα hcξ ⟨w, hKw, hwτ⟩ hqnAp
    obtain_dep ⟨_, P_ξ, hPξSnd, _, hEq0, hNeq0⟩ := (hXiSpec ξ τ).mp
      (hFnSpec ξ τ ((arr_pm_iff_l hZF.1 I F_n ξ τ).mpr hEnt))
    have hwP : M.mem w P_ξ := by
      by_cases hξ0 : ∀ x, ¬ M.mem x ξ
      · rcases (hEq0 hξ0 w).mp hwτ with hwP | hwK
        · exact hwP
        · obtain_dep ⟨_, _, a', _, _, ha'Ap, hKw'⟩ := hKperpMem w hwK
          obtain ⟨_, rfl⟩ := kpair_injective_l M hKw hKw'
          exact False.elim (hqnAp ha'Ap)
      · exact (hNeq0 hξ0) ▸ hwτ
    obtain_dep ⟨_, c_α', c_ξ', q', _, hcα', hcξ', hKw', hq'p₀, hq'Frc⟩ := hPξSnd w hwP
    obtain_dep ⟨hcEq, hqEq⟩ := kpair_injective_l M hKw hKw'
    have hEqξ := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ ξ c_ξ c_ξ' hcξ hcξ'
    rw [hcEq, hEqξ, hqEq]
    exact ⟨hq'p₀, hq'Frc⟩
  have hCompAll : ∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_ξ c_α r,
      Check_d M e₀ ξ c_ξ → Check_d M e₀ α c_α → Below_d M B_η R_η B_η r p₀ →
      Forces_d M B_η R_η B_η arr_mem_m
        (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) r →
      ∃ q, Entry_d M c_α q τ ∧ Cmp_d M B_η R_η B_η r q := by
    intro ξ hξ τ hEnt α hα c_ξ c_α r hcξ hcα hr hfrc
    obtain_dep ⟨_, P_ξ, _, hPξCmp, hEq0, hNeq0⟩ := (hXiSpec ξ τ).mp
      (hFnSpec ξ τ ((arr_pm_iff_l hZF.1 I F_n ξ τ).mpr hEnt))
    obtain_dep ⟨q, ⟨w, hKw, hwP⟩, hCmp⟩ := hPξCmp α hα c_ξ c_α r hcξ hcα hr hfrc
    refine ⟨q, ⟨w, hKw, ?_⟩, hCmp⟩
    by_cases hξ0 : ∀ x, ¬ M.mem x ξ
    · exact (hEq0 hξ0 w).mpr (Or.inl hwP)
    · exact (hNeq0 hξ0).symm ▸ hwP
  have hTopCovAll : M.mem e₀ η ∧ ∃ τ₀, Entry_d M e₀ τ₀ F_n ∧
      ∀ α, M.mem α κ → ∀ c_α, Check_d M e₀ α c_α → ∀ a, M.mem a A_perp → Entry_d M c_α a τ₀ := by
    obtain_dep ⟨τ₀, _, he₀τ₀⟩ := hFn.2.2 e₀ he₀η
    have hEnt₀ := (arr_pm_iff_l hZF.1 I F_n e₀ τ₀).mpr he₀τ₀
    obtain_dep ⟨_, P₀, _, _, hEq0, _⟩ := (hXiSpec e₀ τ₀).mp (hFnSpec e₀ τ₀ he₀τ₀)
    refine ⟨he₀η, τ₀, hEnt₀, fun α hα c_α hcα a haAp => ?_⟩
    obtain_dep ⟨w, hKw, hwK⟩ := hKperpCov α c_α a hα hcα haAp
    exact ⟨w, hKw, (hEq0 he₀ w).mpr (Or.inr hwK)⟩
  exact_pack ⟨F_n, hFn.1, hFn.2.1, hNiceAll, hSoundAll, hCompAll, hTopCovAll⟩

/-- 从 `Coll(ω₁, < η)` 扩张中逐行可由 `e(η)` 满射枚举的 `ω`-序列 `NS_κ⁺` 预稠密族，
回拉构造地模型中的 `Ns_nice_array_d` 阵列 `T_arr`，并在任意接受 `p₀` 的泛型中恢复原族。 -/
theorem ns_nice_array_from_ext_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η B_η R_η e₀ p₀ α_A α_F c_ω c_κ c_η : M.Domain}
    (hω : M.IsOmega ω) (_hωκ : M.mem ω κ) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (O : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B_η) (he₀Bne : e₀ ≠ B_η)
    (hTop : ∀ p, M.mem p B_η → Entry_d M p e₀ R_η) (he₀η : M.mem e₀ η)
    (hp₀B : M.mem p₀ B_η) (hp₀ne : p₀ ≠ B_η)
    (hcω : Check_d M e₀ ω c_ω) (hcκ : Check_d M e₀ κ c_κ) (hcη : Check_d M e₀ η c_η)
    (hAAN : Name_d M B_η α_A) (hAFN : Name_d M B_η α_F)
    (hForceExt : Forces_d M B_η R_η B_η (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
      (arr_env5_d c_ω c_κ c_η α_A α_F (fun _ => B_η)) p₀) :
    ∃ T_arr,
      Ns_nice_array_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
        ω κ η V_η e₀ B_η R_η T_arr ∧
      ∀ {U : M.Domain → Prop} (hU : Generic_d M B_η R_η B_η U), U e₀ → U p₀ →
        ∀ {e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η U).Domain},
          Function.Injective e →
          (∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η U).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) →
          (∀ a s, Check_d M e₀ a s → Qval_d M B_η R_η B_η U s (e a)) →
          ∀ {α_A_val α_F_val},
            Qval_d M B_η R_η B_η U α_A α_A_val →
            Qval_d M B_η R_η B_η U α_F α_F_val →
            ∀ {n F_n A_n A_n_val},
              M.mem n ω → Entry_d M n F_n T_arr →
              Ns_nice_fam_name_d M e₀ η F_n A_n →
              Qval_d M B_η R_η B_η U A_n A_n_val →
              (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η U).PairMember
                (kpair_interpretation_l _ (extension_ext_l O (ZFC.models_zf_l hZFC) hU)
                  (internal_pair_l O (ZFC.models_zf_l hZFC) hU))
                (e n) A_n_val α_A_val := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hBsubV : M.MemberSubset B_η V_η :=
    (lcoll_v_eta_equinum_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη).1
  have hcκN : Name_d M B_η c_κ := check_name_l M (check_range_l M hZF) he₀B hcκ
  -- 1. 构造与 `p₀` 不相容的极大反链 `A_perp`
  let ρAp : Env M 3 := (⟨Fin.elim0, fun _ => B_η⟩ : Env M 0) |>.push B_η |>.push R_η |>.push p₀
  let φAp : UnarySchema 3 := {
    code := closedₛ[⟨(Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
      cmp_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩] .conj (.neg (Formula.extensionalEq .newest (.bound 3)))
      (.neg (cmp_m (.bound 3) (.bound 2) (.bound 3) .newest (.bound 1))) }
  obtain_dep ⟨D_perp, hDperp⟩ := ZF.separation_exists_d hZF φAp ρAp B_η
  have hDperpSpec a : M.mem a D_perp ↔ M.mem a B_η ∧ a ≠ B_η ∧ ¬ Cmp_d M B_η R_η B_η a p₀ := by
    refine (hDperp a).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φAp, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, cmp_sat_l M hZF.1, ρAp,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
  obtain_dep ⟨A_perp, hApSub, hApAnti, hApMax⟩ := antichain_subset_l hZFC O D_perp
  have hPerpD : (∀ a, M.mem a A_perp → M.mem a B_η ∧ a ≠ B_η ∧ ¬ Cmp_d M B_η R_η B_η a p₀) ∧
      ∀ r, M.mem r B_η → r ≠ B_η → ∃ v, Below_d M B_η R_η B_η v r ∧
        (Below_d M B_η R_η B_η v p₀ ∨ ∃ a, M.mem a A_perp ∧ Below_d M B_η R_η B_η v a) := by
    refine ⟨fun a ha => (hDperpSpec a).mp (hApSub a ha), fun r hrB hrne => ?_⟩
    by_cases hCmp : Cmp_d M B_η R_η B_η r p₀
    · obtain_dep ⟨v, hvr, hvp₀⟩ := hCmp
      exact ⟨v, hvr, Or.inl ⟨hvr.1, hvr.2.1, hvp₀⟩⟩
    · obtain_dep ⟨a, haAp, v, hvr, hva⟩ := hApMax r ((hDperpSpec r).mpr ⟨hrB, hrne, hCmp⟩) hrB hrne
      exact ⟨v, hvr, Or.inr ⟨a, haAp, ⟨hvr.1, hvr.2.1, hva⟩⟩⟩
  have hApLess := lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη hApAnti
  obtain_dep ⟨μ_p, hμpη, hApLeq⟩ := ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hApLess
  -- 2. 将 `{⟨c_α, a⟩ | α ∈ κ ∧ a ∈ A_perp}` 打包成 `K_perp ∈ V_η`
  let ρPerp : Env M 2 := (⟨Fin.elim0, fun _ => A_perp⟩ : Env M 0) |>.push e₀ |>.push A_perp
  let φPerp : BinarySchema 2 := {
    code := closedₛ[⟨check_m_freeClosed _ _ _ rfl rfl rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, kpair_m_freeClosed _ _ _ rfl rfl rfl⟩] .existsE (.conj (check_m (.bound 4) (.bound 2) .newest)
      (.forallE (.iff (.mem .newest (.bound 2))
        (.existsE (.conj (.mem .newest (.bound 5)) (kpair_m (.bound 1) (.bound 2) .newest)))))) }
  have hPerpSpec α P : φPerp.denote ρPerp α P ↔
      ∃ s, Check_d M e₀ α s ∧ ∀ w, M.mem w P ↔ ∃ a, M.mem a A_perp ∧ KPair_d M w s a := by
    dsimp only [φPerp]
    simp only [schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      check_sat_l M hZF.1, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, kpair_sat_l M hZF.1, ρPerp, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push]
  obtain_dep ⟨F_perp, hFperp, hFperpSpec⟩ := ZFC.uniformize_formula_l I hZFC φPerp ρPerp (X := κ) (Y := V_η) (fun α hα => by
    obtain_dep ⟨s, hs, _, _⟩ := zf_check_l M hZF he₀B α
    let ρPair : Env M 1 := (⟨Fin.elim0, fun _ => s⟩ : Env M 0).push s
    let ψPair : BinarySchema 1 := { code := closedₛ kpair_m .newest (.bound 2) (.bound 1) }
    have hψPair a w : ψPair.denote ρPair a w ↔ KPair_d M w s a := by
      simp only [schema_eval, ψPair, ρPair, kpair_sat_l M hZF.1,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push,
        Term.eval_bound_one_push, Term.eval_bound_two_push]
    obtain ⟨P_α, hPα⟩ := ZF.exists_functionalImageOn hZF ψPair ρPair A_perp
      (fun a _ => let ⟨w, hw⟩ := I.total s a; ⟨w, (hψPair a w).mpr hw⟩)
      (fun a _ w₁ w₂ h1 h2 => kpair_unique_l M hZF.1 ((hψPair a w₁).mp h1) ((hψPair a w₂).mp h2))
    have hPαSpec w : M.mem w P_α ↔ ∃ a, M.mem a A_perp ∧ KPair_d M w s a :=
      (hPα w).trans (exists_congr fun a => and_congr_right fun _ => hψPair a w)
    have hsV := lcoll_check_v_mem_l hZFC hRegη hVη he₀ α s (hRegη.isCardinal.1.transitive κ hκη α hα) hs
    have hPsubV : M.MemberSubset P_α V_η := fun w hw => by
      obtain_dep ⟨a, haAp, hKw⟩ := (hPαSpec w).mp hw
      exact wd_pair_mem_l hZF hVη hRegη.isLimitOrdinal hsV (hBsubV a (hPerpD.1 a haAp).1) hKw
    obtain_dep ⟨G_p, hGpFun, hGpSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψPair ρPair
      (source := A_perp) (target := P_α)
      (fun a _ => let ⟨w, hw⟩ := I.total s a; ⟨w, (hψPair a w).mpr hw⟩)
      (fun a _ w₁ w₂ h1 h2 => kpair_unique_l M hZF.1 ((hψPair a w₁).mp h1) ((hψPair a w₂).mp h2))
      (fun a w ha hw => (hPαSpec w).mpr ⟨a, ha, (hψPair a w).mp hw⟩)
    have hPleq : M.CardinalLessOrEqual I P_α μ_p := by
      have hSurj : M.IsSetSurjectiveOnto I G_p A_perp P_α := fun w hw => by
        obtain_dep ⟨a, haAp, hKw⟩ := (hPαSpec w).mp hw
        exact ⟨a, haAp, (hGpSpec a w).mpr ⟨haAp, (hψPair a w).mpr hKw⟩⟩
      obtain_dep ⟨gA, hgA⟩ := hApLeq
      obtain_dep ⟨gS, hgS⟩ := ZFC.surjection_bound_l I hZFC hGpFun hSurj
      exact ZF.exists_compositionInjection hZF I hgS hgA
    have hPless : M.CardinalLess I P_α η := by
      obtain_dep ⟨fP, hfP⟩ := hPleq
      obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive μ_p hμpη)
      refine ⟨ZF.exists_compositionInjection hZF I hfP hinc, fun hEq => ?_⟩
      obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
      exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hμpη
        (ZF.exists_compositionInjection hZF I hgE.1 hfP)
    exact ⟨P_α, lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hPsubV hPless,
      (hPerpSpec α P_α).mpr ⟨s, hs, hPαSpec⟩⟩)
  obtain_dep ⟨C_perp, hCperp⟩ := ZF.exists_range_of_setFunction hZF I hFperp.1 hFperp.2.1
  obtain_dep ⟨K_perp, hKperpU⟩ := KP.exists_union hKP C_perp
  have hKperpMem : ∀ w, M.mem w K_perp →
      ∃ α s a, M.mem α κ ∧ Check_d M e₀ α s ∧ M.mem a A_perp ∧ KPair_d M w s a := fun w hw => by
    obtain_dep ⟨P, hPC, hwP⟩ := (hKperpU w).mp hw
    obtain ⟨α, hαP⟩ := (hCperp P).mp hPC
    obtain_dep ⟨s, hs, hPspec⟩ := (hPerpSpec α P).mp (hFperpSpec α P hαP)
    obtain_dep ⟨a, haAp, hKw⟩ := (hPspec w).mp hwP
    exact_pack ⟨α, s, a, hFperp.input_mem_of_pairMember hαP, hs, haAp, hKw⟩
  have hKperpNice : Lcoll_nice_sub_d M e₀ κ B_η K_perp := fun w hw => by
    obtain_dep ⟨α, s, a, hα, hs, haAp, hKw⟩ := hKperpMem w hw
    exact_pack ⟨α, s, a, hα, hs, (hPerpD.1 a haAp).1, (hPerpD.1 a haAp).2.1, hKw⟩
  have hKperpSubV : M.MemberSubset K_perp V_η := fun w hw => by
    obtain_dep ⟨α, s, a, hα, hs, haAp, hKw⟩ := hKperpMem w hw
    exact wd_pair_mem_l hZF hVη hRegη.isLimitOrdinal
      (lcoll_check_v_mem_l hZFC hRegη hVη he₀ α s (hRegη.isCardinal.1.transitive κ hκη α hα) hs)
      (hBsubV a (hPerpD.1 a haAp).1) hKw
  have hCperpLeqκ : M.CardinalLessOrEqual I C_perp κ := by
    have hSurj : M.IsSetSurjectiveOnto I F_perp κ C_perp := fun P hP => by
      obtain ⟨α, hαP⟩ := (hCperp P).mp hP
      exact ⟨α, hFperp.input_mem_of_pairMember hαP, hαP⟩
    have hSubF : M.IsSetFunctionFromTo I F_perp κ C_perp :=
      ⟨hFperp.1, hFperp.2.1, fun α hα => let ⟨P, _, hαP⟩ := hFperp.2.2 α hα; ⟨P, (hCperp P).mpr ⟨α, hαP⟩, hαP⟩⟩
    exact ZFC.surjection_bound_l I hZFC hSubF hSurj
  obtain_dep ⟨ν_p, hνpη, hKperpLeq⟩ := ZFC.small_union_l I hZFC hω hRegη hωη hκη hCperpLeqκ hKperpU (fun P hPC => by
    obtain ⟨α, hαP⟩ := (hCperp P).mp hPC
    have hPV := hFperp.output_mem_of_pairMember hαP
    have hPη : M.CardinalLess I P η := by
      have hH := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
      obtain_dep ⟨T, μ, hT, hμη, hTleq⟩ := (hH P).mp hPV
      obtain_dep ⟨fT, hfT⟩ := hTleq
      obtain_dep ⟨incT, hincT⟩ := ZF.exists_inclusionInjection hZF I (hT.1 P hT.2.1)
      obtain ⟨incμ, hincμ⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive μ hμη)
      obtain ⟨fPleq, hPleqμ⟩ := ZF.exists_compositionInjection hZF I hincT hfT
      refine ⟨ZF.exists_compositionInjection hZF I hPleqμ hincμ, fun hEq => ?_⟩
      obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
      exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hμη
        (ZF.exists_compositionInjection hZF I hgE.1 hPleqμ)
    exact ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hPη)
  have hKperpLess : M.CardinalLess I K_perp η := by
    obtain_dep ⟨fK, hfK⟩ := hKperpLeq
    obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive ν_p hνpη)
    refine ⟨ZF.exists_compositionInjection hZF I hfK hinc, fun hEq => ?_⟩
    obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
    exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hνpη
      (ZF.exists_compositionInjection hZF I hgE.1 hfK)
  have hKperpV := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hKperpSubV hKperpLess
  have hKperpCov : ∀ α c_α a, M.mem α κ → Check_d M e₀ α c_α → M.mem a A_perp → Entry_d M c_α a K_perp := by
    intro α c_α a hα hcα haAp
    obtain_dep ⟨P, _, hαP⟩ := hFperp.2.2 α hα
    obtain_dep ⟨s, hs, hPspec⟩ := (hPerpSpec α P).mp (hFperpSpec α P hαP)
    have hEqs := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ α s c_α hs hcα
    subst s
    obtain_dep ⟨w, hKw⟩ := I.total c_α a
    exact ⟨w, hKw, (hKperpU w).mpr ⟨P, (hCperp P).mpr ⟨α, hαP⟩, (hPspec w).mpr ⟨a, haAp, hKw⟩⟩⟩
  -- 3. 对 `n ∈ ω` 均匀化整张阵列 `T_arr : ω → 𝒫(η × V_η)`
  obtain_dep ⟨Prod_row, hProdRow⟩ := ZF.exists_cartesianProduct hZF I η V_η
  obtain_dep ⟨P_row, hProw⟩ := ZF.exists_powerSet hZF Prod_row
  let ρT : Env M 8 := (⟨Fin.elim0, fun _ => B_η⟩ : Env M 0) |>.push B_η |>.push R_η |>.push e₀
    |>.push p₀ |>.push κ |>.push η |>.push α_F |>.push A_perp
  let φT : BinarySchema 8 := {
    code := closedₛ[⟨check_m_freeClosed _ _ _ rfl rfl rfl,
      Formula.isFunction_freeClosed _ _ rfl, Formula.isDomain_freeClosed _ _ _ rfl rfl,
      (Formula.forallMem_freeClosed _ _).mpr ⟨rfl,
        entry_m_freeClosed _ _ _ rfl rfl rfl, lcoll_nice_sub_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩,
      arr_sound_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      arr_comp_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      arr_top_cover_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩] .existsE (.conj (check_m (.bound 8) (.bound 2) .newest)
      (.conj (Formula.isFunction kpair_convention_l (.bound 1))
      (.conj (Formula.isDomain kpair_convention_l (.bound 5) (.bound 1))
      (.conj (Formula.forallMem (.bound 5) (.forallE (.imp (entry_m (.bound 1) .newest (.bound 3))
          (lcoll_nice_sub_m (.bound 10) (.bound 8) (.bound 12) .newest))))
      (.conj (arr_sound_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
          (.bound 4) .newest (.bound 1) (.bound 3))
      (.conj (arr_comp_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
          (.bound 4) .newest (.bound 1))
        (arr_top_cover_m (.bound 8) (.bound 6) (.bound 5) (.bound 3) (.bound 1)))))))) }
  have hTSpec n F_n : φT.denote ρT n F_n ↔
      ∃ c_n, Check_d M e₀ n c_n ∧
        M.IsSetFunction I F_n ∧ M.IsDomainOf I η F_n ∧
        (∀ ξ τ, M.mem ξ η → Entry_d M ξ τ F_n → Lcoll_nice_sub_d M e₀ κ B_η τ) ∧
        (∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_α c_ξ q,
          Check_d M e₀ α c_α → Check_d M e₀ ξ c_ξ → Entry_d M c_α q τ → ¬ M.mem q A_perp →
            Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
              (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q) ∧
        (∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_ξ c_α r,
          Check_d M e₀ ξ c_ξ → Check_d M e₀ α c_α → Below_d M B_η R_η B_η r p₀ →
          Forces_d M B_η R_η B_η arr_mem_m
            (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) r →
          ∃ q, Entry_d M c_α q τ ∧ Cmp_d M B_η R_η B_η r q) ∧
        (M.mem e₀ η ∧ ∃ τ₀, Entry_d M e₀ τ₀ F_n ∧
          ∀ α, M.mem α κ → ∀ c_α, Check_d M e₀ α c_α → ∀ a, M.mem a A_perp → Entry_d M c_α a τ₀) := by
    dsimp only [φT]
    simp only [schema_eval, Formula.satisfies_exists_iff]
    refine exists_congr fun c_n => ?_
    simp only [Formula.satisfies_conj_iff, check_sat_l M hZF.1,
      Formula.satisfies_isFunction_iff I hZF.1, Formula.satisfies_isDomain_iff I,
      Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      entry_sat_l M hZF.1, lcoll_nice_sub_sat_l hZF.1,
      arr_sound_sat_l hZF.1, arr_comp_sat_l hZF.1, arr_top_cover_sat_l hZF.1,
      ρT, Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
      Term.eval_bound_five_push, Term.eval_bound_six_push, Term.eval_bound_seven_push,
      arr_eval_bound_eight_push, arr_eval_bound_nine_push, arr_eval_bound_ten_push,
      arr_eval_bound_eleven_push, arr_eval_bound_twelve_push]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))))
    · exact ⟨fun h ξ τ hξ hEnt => h ξ hξ τ hEnt, fun h ξ hξ τ hEnt => h ξ τ hξ hEnt⟩
    · refine forall_congr' fun ξ => imp_congr_right fun _ => forall_congr' fun τ =>
        imp_congr_right fun _ => forall_congr' fun α => imp_congr_right fun _ =>
        forall_congr' fun c_α => forall_congr' fun c_ξ => forall_congr' fun q =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
        and_congr Iff.rfl ?_
      refine forces_env_l hZF.1 arr_mem_m arr_mem_m_freeClosed _ _ ?_ q
      intro ⟨k, _⟩
      match k with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
    · refine forall_congr' fun ξ => imp_congr_right fun _ => forall_congr' fun τ =>
        imp_congr_right fun _ => forall_congr' fun α => imp_congr_right fun _ =>
        forall_congr' fun c_ξ => forall_congr' fun c_α => forall_congr' fun r =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr ?_ Iff.rfl
      refine forces_env_l hZF.1 arr_mem_m arr_mem_m_freeClosed _ _ ?_ r
      intro ⟨k, _⟩
      match k with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
  obtain_dep ⟨T_arr, hT, hTSat⟩ := ZFC.uniformize_formula_l I hZFC φT ρT (X := ω) (Y := P_row) (fun n _ => by
    obtain_dep ⟨c_n, hcn, _, _⟩ := zf_check_l M hZF he₀B n
    obtain_dep ⟨F_n, hFnFun, hFnDom, hNiceAll, hSoundAll, hCompAll, hTopCovAll⟩ :=
      arr_row_build_l hZFC hω _hωκ hωη hκ hκη hRegη hStrη hVη hColη O
        he₀ he₀B he₀η hBsubV hKperpNice hKperpV hKperpMem hKperpCov hcn
    have hFnInRow : M.mem F_n P_row := (hProw F_n).mpr fun q hq => by
      obtain_dep ⟨ξ, τ, hξτC⟩ := hFnFun.1 q hq
      have hPm : M.PairMember I ξ τ F_n := ⟨q, hξτC, hq⟩
      have hξ := (hFnDom ξ).mpr ⟨τ, hPm⟩
      have hτV := (hNiceAll ξ τ hPm).2
      exact (hProdRow q).mpr ⟨ξ, hξ, τ, hτV, hξτC⟩
    exact ⟨F_n, hFnInRow, (hTSpec n F_n).mpr ⟨c_n, hcn, hFnFun, hFnDom,
      fun ξ τ hξ hEnt => (hNiceAll ξ τ ((arr_pm_iff_l hZF.1 I F_n ξ τ).mpr hEnt)).1,
      hSoundAll, hCompAll, hTopCovAll⟩⟩)
  have hRowTauV : ∀ n F_n, M.PairMember I n F_n T_arr → ∀ ξ τ, M.PairMember I ξ τ F_n → M.mem τ V_η := by
    intro n F_n hnFn ξ τ ⟨q, hqPair, hqFn⟩
    have hFnIn : M.mem F_n P_row := hT.output_mem_of_pairMember hnFn
    obtain_dep ⟨ξ', _, τ', hτ'V, hqPair'⟩ := (hProdRow q).mp ((hProw F_n).mp hFnIn q hqFn)
    exact (kpair_injective_l M ((arr_kpair_iff_l hZF.1 I q ξ τ).mp hqPair)
      ((arr_kpair_iff_l hZF.1 I q ξ' τ').mp hqPair')).2 ▸ hτ'V
  refine ⟨T_arr, ⟨hT.1, hT.2.1, he₀, he₀B, fun n F_n hnFn => ?_⟩, ?_⟩
  · have hnω := hT.input_mem_of_pairMember hnFn
    obtain_dep ⟨c_n, hcn, hFnFun, hFnDom, hNiceRow, hSoundRow, hCompRow, hTopCovRow⟩ :=
      (hTSpec n F_n).mp (hTSat n F_n hnFn)
    obtain_dep ⟨A_n, hFam⟩ := ns_nice_fam_name_exists_l hZF e₀ η F_n
    have hAnN := ns_nice_fam_name_name_l hZF he₀B hNiceRow hFam
    have hForceRow := arr_row_force_predense_l hZFC O he₀B he₀Bne hTop hp₀B hp₀ne hnω
      hcω hcκ hcη hcn hcκN hAAN hAFN hAnN hForceExt hPerpD hFnFun hFnDom hNiceRow hFam
      hSoundRow hCompRow hTopCovRow
    exact_pack ⟨hFnFun, hFnDom,
      fun ξ τ hPm => ⟨hNiceRow ξ τ ((hFnDom ξ).mpr ⟨τ, hPm⟩) ((arr_pm_iff_l hZF.1 I F_n ξ τ).mp hPm),
        hRowTauV n F_n hnFn ξ τ hPm⟩,
      c_κ, A_n, hcκ, hFam, hForceRow⟩
  · intro U hU he₀U hp₀U e hi he hv α_A_val α_F_val hAAVal hAFVal n F_n A_n A_n_val hnω hnFn hFam hAnVal
    have hUFn : M.PairMember I n F_n T_arr := (arr_pm_iff_l hZF.1 I T_arr n F_n).mpr hnFn
    obtain_dep ⟨c_n, hcn, _, hFnDom, hNiceRow, hSoundRow, hCompRow, _⟩ :=
      (hTSpec n F_n).mp (hTSat n F_n hUFn)
    let E := extension_l M hZF B_η R_η B_η U
    let hEext := extension_ext_l O hZF hU
    let J := kpair_interpretation_l E hEext (internal_pair_l O (ZFC.models_zf_l hZFC) hU)
    have hPerpDisj : ∀ a, M.mem a A_perp → ¬ Cmp_d M B_η R_η B_η a p₀ :=
      fun a ha => (hPerpD.1 a ha).2.2
    let σExt : Env M 5 := arr_env5_d c_ω c_κ c_η α_A α_F (fun _ => α_A)
    let ξExt : Env E 5 := arr_env5_d (e ω) (e κ) (e η) α_A_val α_F_val (fun _ => α_A_val)
    have hEnvExt : Env_val_d hZF σExt ξExt := fun v => by
      cases v with
      | free _ => exact hAAVal
      | bound i =>
        obtain_dep ⟨k, _⟩ := i
        match k with
        | 0 => exact hv _ _ hcω
        | 1 => exact hv _ _ hcκ
        | 2 => exact hv _ _ hcη
        | 3 => exact hAAVal
        | _ + 4 => exact hAFVal
    have hForceExt' : Forces_d M B_η R_η B_η
        (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) σExt p₀ :=
      (forces_env_l (B := B_η) (R := R_η) (z := B_η) hZF.1
        (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
        (arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
        (arr_env5_d c_ω c_κ c_η α_A α_F (fun _ => B_η)) σExt (fun _ => rfl) p₀).mp hForceExt
    obtain_dep ⟨_, hAADom, hAFFun, hAFDom, hExtAll⟩ :=
      (arr_ext_spec_sat_l hEext J ξExt (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
        ((forcing_truth_l O hZF hU (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
          (arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) σExt ξExt hEnvExt).mp ⟨p₀, hp₀U, hForceExt'⟩)
    have henω : E.mem (e n) (e ω) := (he ω (e n)).mpr ⟨n, hnω, rfl⟩
    obtain_dep ⟨A', hPairA'⟩ := (hAADom (e n)).mp henω
    obtain_dep ⟨f', hPairf'⟩ := (hAFDom (e n)).mp henω
    obtain_dep ⟨hPredA', hf'Fn, hf'Surj⟩ := hExtAll (e n) A' f' hPairA' hPairf'
    have hEqA' := arr_row_eval_eq_l hZF O hU (hEKext := hEext) (J := J)
      he₀U hp₀U e hi he hv hPerpDisj hFnDom hNiceRow hFam
      hSoundRow hCompRow hcn hAFN hAFVal hf'Fn hf'Surj hPredA'.1 hPairf' hAFFun hAnVal
    exact hEqA' ▸ hPairA'

end ArrayAssembly

end YesMetaZFC.SetTheory.Pmax.Prep
