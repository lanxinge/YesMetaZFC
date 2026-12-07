import YesMetaZFC.SetTheory.Stationary.BadShellContradiction
import YesMetaZFC.SetTheory.Stationary.BadShellBudgetTransfer
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinImageCover

/-! # Woodin 坏壳反证的实际闭包函数

从原预稠密族选择预算，编码两个谓词标签，沿同一强嵌入读回有界相容条件。
真实初始壳和 ST8 目标壳导致矛盾，故坏壳非平稳；最后实际取得避开坏壳的 club 图。
指定起点 a 属于 Vκ，供下一阶段保护低片段。整个入口不假设半适当性或捕获后继。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

-- 所有任务沿同一个强目标和同一个临界点作坏壳反证。
theorem bh_woodin_common_reflect_l {ω δ V A J a : M.Domain} (hω : M.IsOmega ω)
    (hd : Woodin_d I δ) (rank : V_d I δ V) (ha : M.mem a V)
    (fn : M.IsSetFunctionFromTo I A ω J)
    (tasks : ∀ n D, M.PairMember I n D A → Ct_predense_d I ω V D) :
    ∃ κ K U, M.mem κ δ ∧ Measurable_d I κ ∧ V_d I κ K ∧ M.mem a K ∧
      M.IsPowerSetOf U K ∧ ∀ n D, M.PairMember I n D A →
      ∃ E C T F, Sp_inter_d D K E ∧ Bh_badset_d I ω κ K U E C ∧
        Fseq_space_d I ω U T ∧ M.IsSetFunctionFromTo I F T U ∧
        (∀ Z, M.mem Z C → ¬ Fs_closed_d I ω F Z) ∧
        ∀ Z, Bh_elem_d I ω U Z → M.CardinalLessOrEqual I Z ω → M.mem κ Z → M.mem E Z →
          Fs_closed_d I ω F Z → Bh_extension_d I ω κ K U E Z := by
  classical
  obtain_dep ⟨κ,γ,A₀,hκ,_,hγ,ak,family⟩ := bh_woodin_budget_l hZFC hω hd rank ha fn tasks
  obtain_dep ⟨L,R,W,N,S,B₀,i,κ',_,hκL,hγL,regular,rankW,strong,budget⟩ := family κ hκ
  obtain_dep ⟨_,_,_,_,regularδ,_,_,_⟩ := hd
  have limit := regularδ.isLimitOrdinal
  have limitL := regular.isLimitOrdinal
  have measurable := strong.measurable_l Z₀ hω rank limit hκL
  obtain_dep ⟨K,rankK⟩ := ZF.v_exists_l I Z₀ strong.critical.ordinal
  obtain_dep ⟨U,power⟩ := ZF.exists_powerSet Z₀ K
  refine_pack ⟨κ,K,U,hκ,measurable,rankK,ak K rankK,power,?_⟩
  intro n D hD
  obtain_dep ⟨E,inter⟩ := sp_inter_exists_l (ZF.modelsKP Z₀) D K
  have subE : M.MemberSubset E K := fun x hx => ((inter x).mp hx).1
  have vt := v_transitive_l I rank
  have hwκ := ed_critical_omega_l I Z₀ hω strong.embedding vt strong.transitive strong.critical
  have hwL := limitL.1.transitive κ hκL ω hwκ
  obtain_dep ⟨C,T,_,_,bad,space,_,_⟩ := bh_strong_window_l Z₀ hω strong rankW limitL hκL hwL rankK power subE
  have notStationary : ¬ Fs_stationary_d I ω U T C := by
    intro stationary
    obtain_dep ⟨_,_,_,_,map,_,_⟩ := strong.models
    have hKV := ZF.v_mem_l I Z₀ rankK rank hκ
    have hUV := v_power_mem_l I rank limit hKV power
    have hEV := v_subset_mem_l I rank hKV subE
    obtain_dep ⟨K',_,ik⟩ := map.1.1.2.2 K hKV
    obtain_dep ⟨U',_,iu⟩ := map.1.1.2.2 U hUV
    obtain_dep ⟨E',_,ie⟩ := map.1.1.2.2 E hEV
    obtain_dep ⟨P,rankP⟩ := ZF.v_exists_l I Z₀ (limit.1.mem hγ)
    have coverK := strong.image_cover_l Z₀ hω rank limit rankW rankK ik
    obtain_dep ⟨b,c,_,hbE,hb,hc,ca,cb⟩ := budget n D hD K U E C T P K' E' rankK power inter bad
      ⟨stationary,fun z hz => ((bad z).mp hz).2.1⟩ rankP ik ie coverK
    have into : M.MemberSubset P V := vt P (ZF.v_mem_l I Z₀ rankP rank hγ)
    have bV : Ct_cond_d I ω V b := ⟨⟨into b hb.1.1,hb.1.2⟩,hb.2⟩
    have cV : Ct_cond_d I ω V c := ⟨⟨into c hc.1.1,hc.1.2⟩,hc.2⟩
    exact bh_stationary_incompatible_l hZFC hω rank limit strong rankW limitL hκL rankK power iu
      subE ie bad stationary hbE bV ⟨c,cV,ca,cb⟩
  -- 非平稳性给实际函数图；先造一个常值图，使空坏壳族也使用同一判据。
  obtain_dep ⟨F₀,fn₀,_⟩ := ZF.exists_constantFunction Z₀ I (source := T) ((power K).mpr (fun _ h => h))
  have avoiding : ∃ F, M.IsSetFunctionFromTo I F T U ∧ ∀ Z, M.mem Z C → ¬ Fs_closed_d I ω F Z := by
    apply Classical.byContradiction
    intro no
    have all F (fn : M.IsSetFunctionFromTo I F T U) : ∃ Z, M.mem Z C ∧ Fs_closed_d I ω F Z := by
      apply Classical.byContradiction
      intro none
      exact no ⟨F,fn,fun Z hz closed => none ⟨Z,hz,closed⟩⟩
    obtain_dep ⟨Z,hZ,_⟩ := all F₀ fn₀
    exact notStationary ⟨space,fun Z hz => ((bad Z).mp hz).1.subset_l I,⟨Z,hZ⟩,all⟩
  obtain_dep ⟨F,fn,avoid⟩ := avoiding
  refine_pack ⟨E,C,T,F,inter,bad,space,fn,avoid,?_⟩
  intro Z elem small hk he closed
  apply Classical.byContradiction
  intro no
  exact avoid Z ((bad Z).mpr ⟨elem,small,hk,he,no⟩) closed

/-- 单个预稠密任务的完整坏壳反证，同时生产实际避免 club 和捕获端延伸。 -/
theorem bh_woodin_reflect_l {ω δ V D a : M.Domain} (hω : M.IsOmega ω)
    (hd : Woodin_d I δ) (rank : V_d I δ V) (ha : M.mem a V)
    (predense : Ct_predense_d I ω V D) :
    ∃ κ K U E C T F, M.mem κ δ ∧ Measurable_d I κ ∧ V_d I κ K ∧ M.mem a K ∧
      M.IsPowerSetOf U K ∧ Sp_inter_d D K E ∧ Bh_badset_d I ω κ K U E C ∧
      Fseq_space_d I ω U T ∧ M.IsSetFunctionFromTo I F T U ∧
      (∀ Z, M.mem Z C → ¬ Fs_closed_d I ω F Z) ∧
      ∀ Z, Bh_elem_d I ω U Z → M.CardinalLessOrEqual I Z ω → M.mem κ Z → M.mem E Z →
        Fs_closed_d I ω F Z → Bh_extension_d I ω κ K U E Z := by
  obtain_dep ⟨J,hJ⟩ := KP.exists_singleton (ZF.modelsKP Z₀) D
  obtain_dep ⟨A,fn,read⟩ := ZF.exists_constantFunction Z₀ I (source := ω) ((hJ D).mpr rfl)
  obtain_dep ⟨κ,K,U,hκ,measurable,rankK,ak,power,reflect⟩ :=
    bh_woodin_common_reflect_l hZFC hω hd rank ha fn (fun n E edge => by
      have eq := ((read n E).mp edge).2
      subst E
      exact predense)
  obtain_dep ⟨n,_,hn⟩ := hω.1.1
  obtain_dep ⟨E,C,T,F,inter,bad,space,club,avoid,extension⟩ := reflect n D ((read n D).mpr ⟨hn,rfl⟩)
  exact_pack ⟨κ,K,U,E,C,T,F,hκ,measurable,rankK,ak,power,inter,bad,space,club,avoid,extension⟩

end YesMetaZFC.SetTheory.Stationary
