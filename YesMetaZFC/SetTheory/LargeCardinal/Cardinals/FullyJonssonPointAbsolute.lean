import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonSyntax
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Source.Theory
import YesMetaZFC.SetTheory.CumulativeFinite

/-! # 完全 Jónsson 点及有限元闭性在共同幂集层中的绝对性

使用原有点公式和闭性公式。关键是完整量词覆盖：交迹及双射图都是 Vκ 的
子集，内部有限列本身属于 Vκ；因此 P(Vκ) 确实容纳所有背景见证。
P(Vκ) 只作解释结构的载体，从未作为其自身的内部参数。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Stationary
universe u
variable {M : Structure.{u}}

theorem fj_power_transitive_l {V P : M.Domain} (trans : M.TransitiveSet V) (power : M.IsPowerSetOf P V) :
    M.TransitiveSet P := fun a ha x hx => (power x).mpr (trans x ((power a).mp ha x hx))

theorem fj_power_nonempty_l {V P : M.Domain} (power : M.IsPowerSetOf P V) :
    Nonempty {x // M.mem x P} := ⟨⟨V, (power V).mpr (fun _ h => h)⟩⟩

theorem fj_inter_absolute_l {P : M.Domain} (trans : M.TransitiveSet P)
    (np : Nonempty {x // M.mem x P}) {d} (ρ : Env (rt_model_l P np) d) (X Z t : Term d) :
    Formula.satisfies ρ (sp_inter_m X Z t) ↔ Sp_inter_d (X.eval ρ).val (Z.eval ρ).val (t.eval ρ).val := by
  simp only [sp_inter_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Definitional.Term.eval_weaken]
  constructor
  · intro h x
    exact ⟨fun hx => (h ⟨x, trans _ (t.eval ρ).property x hx⟩).mp hx,
      fun hx => (h ⟨x, trans _ (Z.eval ρ).property x hx.1⟩).mpr hx⟩
  · exact fun h x => h x.val

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 极限秩层对实际有序对封闭；故低坐标关系图属于其幂集。 -/
theorem fj_graph_power_l {κ V P D B f : M.Domain} (limit : M.IsLimitOrdinal κ)
    (rank : V_d I κ V) (power : M.IsPowerSetOf P V)
    (subD : M.MemberSubset D V) (subB : M.MemberSubset B V) (fn : M.IsSetFunctionFromTo I f D B) : M.mem f P := by
  have pair := sc_v_pair_l (ZF.modelsKP hZF) limit rank
  apply (power f).mpr
  intro p hp
  obtain_dep ⟨a, b, code⟩ := fn.1.1 p hp
  have ha := subD a (fn.input_mem_of_pairMember ⟨p, code, hp⟩)
  have hb := subB b (fn.output_mem_of_pairMember ⟨p, code, hp⟩)
  obtain_dep ⟨s, hs, ps⟩ := pair a a ha ha
  obtain_dep ⟨t, ht, pt⟩ := pair a b ha hb
  obtain_dep ⟨q, hq, pq⟩ := pair s t hs ht
  have cq : KPair_d M q a b := ⟨s, t, fun z => (ps z).trans ⟨fun h => h.elim id id, Or.inl⟩, pt, pq⟩
  exact kpair_unique_l M hZF.1 cq code ▸ hq

/-- 原点公式在 P(Vκ) 中读取的就是背景中的完整 Jónsson 点条件。 -/
theorem fj_point_absolute_l {κ V P : M.Domain} (limit : M.IsLimitOrdinal κ)
    (rank : V_d I κ V) (power : M.IsPowerSetOf P V) (np : Nonempty {x // M.mem x P})
    {d} (ρ : Env (rt_model_l P np) d) (kt vt xt atm zt : Term d)
    (hk : (kt.eval ρ).val = κ) (hv : (vt.eval ρ).val = V) :
    Formula.satisfies ρ (fj_point_m (𝒞 := kpair_convention_l) kt vt xt atm zt) ↔
      Fj_point_d I κ V (xt.eval ρ).val (atm.eval ρ).val (zt.eval ρ).val := by
  have trans := fj_power_transitive_l (v_transitive_l I rank) power
  have subset {d} (η : Env (rt_model_l P np) d) (a b : Term d) :
      Formula.satisfies η (Formula.subset a b) ↔ M.MemberSubset (a.eval η).val (b.eval η).val := by
    rw [Formula.satisfies_subset_iff]
    exact ⟨fun h x hx => h ⟨x, trans _ (a.eval η).property x hx⟩ hx, fun h x hx => h x.val hx⟩
  simp only [fj_point_m, Fj_point_d, Formula.equinumerous, Formula.satisfies_conj_iff,
    subset, Formula.satisfies_exists_iff, fj_inter_absolute_l trans np, Formula.satisfies_mem_iff,
    rt_bijection_formula_l trans np hZF.1 (KP.exists_pair (ZF.modelsKP hZF)), Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest, hk, hv]
  constructor
  · rintro ⟨subZ, t, q, ht, hta, hq, f, hf⟩
    exact_pack ⟨subZ, t.val, q.val, ht, hta, hq, f.val, hf⟩
  · rintro ⟨subZ, t, q, ht, hta, hq, f, hf⟩
    have subκ := ZF.v_ordinal_subset_l I hZF rank
    have subt : M.MemberSubset t V := fun x hx => subZ x ((ht x).mp hx).1
    have subq : M.MemberSubset q V := fun x hx => subκ x ((hq x).mp hx).2
    have hfP := fj_graph_power_l hZF limit rank power subq subκ hf.1.1
    exact_pack ⟨subZ, ⟨t, (power t).mpr subt⟩, ⟨q, (power q).mpr subq⟩,
      ht, hta, hq, ⟨f, hfP⟩, hf⟩

/-- 全部实际内部有限列都在 Vκ 中，故原闭性公式的量词无遗漏。 -/
theorem fj_closed_absolute_l {ω κ V P : M.Domain} (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal κ)
    (above : M.mem ω κ) (rank : V_d I κ V) (power : M.IsPowerSetOf P V)
    (np : Nonempty {x // M.mem x P}) {d} (ρ : Env (rt_model_l P np) d) (wt ft zt : Term d)
    (hw : (wt.eval ρ).val = ω) :
    Formula.satisfies ρ (fs_closed_m (𝒞 := kpair_convention_l) wt ft zt) ↔
      Fs_closed_d I ω (ft.eval ρ).val (zt.eval ρ).val := by
  have vt := v_transitive_l I rank
  have trans := fj_power_transitive_l vt power
  have into x (hx : M.mem x V) : M.mem x P := (power x).mpr (vt x hx)
  have omegaV := ZF.v_ordinal_mem_l I hZF rank above
  have subZ := (power (zt.eval ρ).val).mp (zt.eval ρ).property
  simp only [fs_closed_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff, rt_function_from_formula_l trans np hZF.1 (KP.exists_pair (ZF.modelsKP hZF)),
    rt_entry_formula_l trans np hZF.1, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  change (∀ n s x : (rt_model_l P np).Domain, M.mem n.val (wt.eval ρ).val →
    M.IsSetFunctionFromTo I s.val n.val (zt.eval ρ).val → Rd_entry_d s.val x.val (ft.eval ρ).val →
      M.mem x.val (zt.eval ρ).val) ↔ _
  rw [hw]
  constructor
  · intro closed n s x hn fn edge
    obtain_dep ⟨_, _, _, hsV⟩ := ZF.v_finite_function_l hZF hω limit rank omegaV hn (fn.mono_target_l I subZ)
    have hnP := into n (vt ω omegaV n hn)
    have hxP := (rd_entry_transitive_l trans (ft.eval ρ).property edge).2
    exact closed ⟨n, hnP⟩ ⟨s, into s hsV⟩ ⟨x, hxP⟩ hn fn edge
  · exact fun closed n s x hn fn edge => closed n.val s.val x.val hn fn edge

end YesMetaZFC.SetTheory.LargeCardinal
