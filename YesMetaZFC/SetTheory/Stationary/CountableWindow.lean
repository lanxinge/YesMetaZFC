import YesMetaZFC.SetTheory.Stationary.CountableSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonTestAbsolute
import YesMetaZFC.Model.SetTheory.Reflection.ElementaryRecovery
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 坏壳与 club 检验的共同秩窗口

Vℓ 被同一传递目标覆盖时，低载体上的函数图、计数图和全部内部有限列都有实际秩界。
由这些界覆盖原公式的量词，而不把平稳性或可数性的绝对性作为参数。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ℓ V N : M.Domain} (limit : M.IsLimitOrdinal ℓ)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ V)
  (cover : M.MemberSubset V N) (trans : M.TransitiveSet N)
  (nn : Nonempty {x // M.mem x N})
local_alias "𝒩" => rt_model_l N nn
include limit rank

/-- 两个低秩坐标集上的每一张函数图都属于同一窗口。 -/
theorem cw_function_rank_l {A B f : M.Domain} (hA : M.mem A V) (hB : M.mem B V)
    (fn : M.IsSetFunctionFromTo I f A B) : M.mem f V := by
  obtain_dep ⟨C,hC,ac,bc⟩ := v_joint_bound_l I rank hA hB
  exact v_relation_mem_l I rank limit hC (fun p hp => by
    obtain_dep ⟨a,b,pair⟩ := fn.1.1 p hp
    exact ⟨a,ac a (fn.input_mem_of_pairMember ⟨p,pair,hp⟩),
      b,bc b (fn.output_mem_of_pairMember ⟨p,pair,hp⟩),pair⟩)

include cover trans

/-- 可数性的见证图由窗口回收；反向只用传递性读取原图。 -/
theorem cw_countable_absolute_l {d} (ρ : Env 𝒩 d) (a w : Term d)
    (ha : M.mem (a.eval ρ).val V) (hw : M.mem (w.eval ρ).val V) :
    Formula.satisfies ρ (Formula.cardinalLessOrEqual kpair_convention_l a w) ↔
      M.CardinalLessOrEqual I (a.eval ρ).val (w.eval ρ).val := by
  simp only [Formula.cardinalLessOrEqual,Formula.satisfies_exists_iff,
    rt_injection_formula_l trans nn hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),Definitional.Term.eval_weaken]
  exact ⟨fun ⟨f,hf⟩ => ⟨f.val,hf⟩,fun ⟨f,hf⟩ =>
    ⟨⟨f,cover f (cw_function_rank_l hZF limit rank ha hw hf.1)⟩,hf⟩⟩

/-- 完整有限列空间的定义在覆盖窗口的目标中保持，不截断内部 ω。 -/
theorem cw_fseq_absolute_l {ω : M.Domain} (hwV : M.mem ω V)
    {d} (ρ : Env 𝒩 d) (w x s : Term d) (hw : (w.eval ρ).val = ω)
    (hx : M.mem (x.eval ρ).val V) :
    Formula.satisfies ρ (fseq_space_m (𝒞 := kpair_convention_l) w x s) ↔
      Fseq_space_d I ω (x.eval ρ).val (s.eval ρ).val := by
  have number n (hn : M.mem n ω) := cover n (v_transitive_l I rank ω hwV n hn)
  have finite {n f} (hn : M.mem n ω) (fn : M.IsSetFunctionFromTo I f n (x.eval ρ).val) :=
    cover f (cw_function_rank_l hZF limit rank (v_transitive_l I rank ω hwV n hn) hx fn)
  simp only [fseq_space_m,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    rt_function_from_formula_l trans nn hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),Definitional.Term.eval_weaken]
  change (∀ f : (𝒩).Domain, M.mem f.val (s.eval ρ).val ↔
    ∃ n : (𝒩).Domain, M.mem n.val (w.eval ρ).val ∧ M.IsSetFunctionFromTo I f.val n.val (x.eval ρ).val) ↔ _
  rw [hw]
  constructor
  · intro h f
    exact ⟨fun hf => ((h ⟨f,trans _ (s.eval ρ).property f hf⟩).mp hf).elim fun n hn => ⟨n.val,hn⟩,
      fun ⟨n,hn,fn⟩ => (h ⟨f,finite hn fn⟩).mpr ⟨⟨n,number n hn⟩,hn,fn⟩⟩
  · intro h f
    exact ⟨fun hf => ((h f.val).mp hf).elim fun n hn => ⟨⟨n,number n hn.1⟩,hn⟩,
      fun ⟨n,hn,fn⟩ => (h f.val).mpr ⟨n.val,hn,fn⟩⟩

/-- 原 club 闭性公式的每个有限输入都实际属于目标。 -/
theorem cw_closed_absolute_l {ω : M.Domain} (hwV : M.mem ω V)
    {d} (ρ : Env 𝒩 d) (w f a : Term d) (hw : (w.eval ρ).val = ω)
    (ha : M.mem (a.eval ρ).val V) :
    Formula.satisfies ρ (fs_closed_m (𝒞 := kpair_convention_l) w f a) ↔
      Fs_closed_d I ω (f.eval ρ).val (a.eval ρ).val := by
  simp only [fs_closed_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff,rt_function_from_formula_l trans nn hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),
    rt_entry_formula_l trans nn hZF.1,Definitional.Term.eval_weaken]
  change (∀ n s x : (𝒩).Domain, M.mem n.val (w.eval ρ).val →
    M.IsSetFunctionFromTo I s.val n.val (a.eval ρ).val → Rd_entry_d s.val x.val (f.eval ρ).val →
      M.mem x.val (a.eval ρ).val) ↔ _
  rw [hw]
  constructor
  · intro closed n s x hn fn edge
    have hnV := v_transitive_l I rank ω hwV n hn
    have hsN := cover s (cw_function_rank_l hZF limit rank hnV ha fn)
    exact closed ⟨n,cover n hnV⟩ ⟨s,hsN⟩
      ⟨x,(rd_entry_transitive_l trans (f.eval ρ).property edge).2⟩ hn fn edge
  · exact fun closed n s x hn fn edge => closed n.val s.val x.val hn fn edge

/-- 所有 club 函数图均落在窗口中，故原平稳公式的全称检验没有遗漏。 -/
theorem cw_stationary_absolute_l {ω : M.Domain} (hω : M.IsOmega ω) (hwV : M.mem ω V)
    {d} (ρ : Env 𝒩 d) (w x s a : Term d) (hw : (w.eval ρ).val = ω)
    (hx : M.mem (x.eval ρ).val V) :
    Formula.satisfies ρ (fs_stationary_m (𝒞 := kpair_convention_l) w x s a) ↔
      Fs_stationary_d I ω (x.eval ρ).val (s.eval ρ).val (a.eval ρ).val := by
  have subset {k} (η : Env 𝒩 k) (p q : Term k) :=
    (Formula.satisfies_subset_iff η p q).trans (rt_member_subset_l trans nn (p.eval η) (q.eval η))
  have close (F z : (𝒩).Domain) (hz : M.MemberSubset z.val (x.eval ρ).val) :
      Formula.satisfies ((ρ.push F).push z)
        (fs_closed_m (𝒞 := kpair_convention_l) w.weaken.weaken (.bound 1) .newest) ↔
      Fs_closed_d I ω F.val z.val :=
    cw_closed_absolute_l hZF limit rank cover trans nn hwV _ _ _ _
      (by simpa only [Definitional.Term.eval_weaken] using hw) (v_subset_mem_l I rank hx hz)
  simp only [fs_stationary_m,Formula.satisfies_conj_iff,
    cw_fseq_absolute_l hZF limit rank cover trans nn hwV ρ w x s hw hx,
    Formula.satisfies_forallMem_iff,subset,Formula.satisfies_exists_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    rt_function_from_formula_l trans nn hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨space,points,ne,test⟩
    have points' : ∀ z, M.mem z (a.eval ρ).val → M.MemberSubset z (x.eval ρ).val :=
      fun z hz => points ⟨z,trans _ (a.eval ρ).property z hz⟩ hz
    refine ⟨space,points',ne.elim (fun z hz => ⟨z.val,hz⟩),fun F fn => ?_⟩
    have hs := ZF.v_fseq_mem_l I hZF rank limit hω hwV hx space
    obtain_dep ⟨z,hz,closed⟩ := test ⟨F,cover F (cw_function_rank_l hZF limit rank hs hx fn)⟩ fn
    exact ⟨z.val,hz,(close _ z (points' z.val hz)).mp closed⟩
  · intro h
    refine ⟨h.1,fun z hz => h.2.1 z.val hz,?_,fun F fn => ?_⟩
    · obtain_dep ⟨z,hz⟩ := h.2.2.1
      exact ⟨⟨z,trans _ (a.eval ρ).property z hz⟩,hz⟩
    · obtain_dep ⟨z,hz,closed⟩ := h.2.2.2 F.val fn
      let t : (𝒩).Domain := ⟨z, trans _ (a.eval ρ).property z hz⟩
      exact ⟨t, hz, (close F t (h.2.1 z hz)).mpr closed⟩

/-- 可数点平稳性的完整双向绝对性，同时覆盖 club 图和各点的计数图。 -/
theorem cw_countable_stationary_l {ω : M.Domain} (hω : M.IsOmega ω) (hwV : M.mem ω V)
    {d} (ρ : Env 𝒩 d) (w x s a : Term d) (hw : (w.eval ρ).val = ω)
    (hx : M.mem (x.eval ρ).val V) :
    Formula.satisfies ρ (cs_stationary_m (𝒞 := kpair_convention_l) w x s a) ↔
      Cs_stationary_d I ω (x.eval ρ).val (s.eval ρ).val (a.eval ρ).val := by
  rw [cs_stationary_m,Formula.satisfies_conj_iff,
    cw_stationary_absolute_l hZF limit rank cover trans nn hω hwV ρ w x s a hw hx]
  apply and_congr_right
  intro stationary
  rw [Formula.satisfies_forallMem_iff]
  have count (z : (𝒩).Domain) (hz : M.mem z.val (a.eval ρ).val) :
      Formula.satisfies (ρ.push z) (Formula.cardinalLessOrEqual kpair_convention_l .newest w.weaken) ↔
        M.CardinalLessOrEqual I z.val ω := by
    have read := cw_countable_absolute_l hZF limit rank cover trans nn (ρ.push z) .newest w.weaken
      (v_subset_mem_l I rank hx (stationary.2.1 z.val hz))
      (by simpa only [Definitional.Term.eval_weaken,hw] using hwV)
    simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest,hw] using read
  constructor
  · intro h z hz
    exact (count ⟨z,trans _ (a.eval ρ).property z hz⟩ hz).mp (h _ hz)
  · intro h z hz
    exact (count z hz).mpr (h z.val hz)

/-- 窗口以下的实际秩历史与目标内部的相对历史精确一致。 -/
theorem cw_rank_absolute_l {d} (ρ : Env 𝒩 d) (a b : Term d)
    (ha : M.mem (a.eval ρ).val ℓ) :
    Formula.satisfies ρ (v_sigma_m a b) ↔ V_d I (a.eval ρ).val (b.eval ρ).val := by
  rw [vr_sat_l (ZF.modelsKP hZF) trans nn]
  constructor
  · intro relative
    obtain_dep ⟨P,hP⟩ := ZF.v_exists_l I hZF (limit.1.mem ha)
    have hPV := ZF.v_mem_l I hZF hP rank ha
    have eq := vr_agree_l hZF trans (b.eval ρ).property hP
      (fun x hx => cover x (v_transitive_l I rank P hPV x hx)) relative
    exact eq.symm ▸ hP
  · intro actual
    obtain_dep ⟨B,F,hB,hF,history,_⟩ := vr_source_l hZF rank limit ha actual
    exact ⟨B,F,cover B hB,cover F hF,fun t _ => history t⟩

end YesMetaZFC.SetTheory.Stationary
