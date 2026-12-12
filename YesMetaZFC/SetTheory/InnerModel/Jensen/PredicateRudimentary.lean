import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGrowth
import YesMetaZFC.SetTheory.InnerModel.Condensation.Collapse
import YesMetaZFC.Model.SetTheory.Internal.PredicateCollapse

/-! # 带谓词闭包沿初等逆坍塌转移

对角边解释谓词，非对角反向不相连的边解释真正隶属。交谓词的见证和
普通有限基的见证都沿完整内部初等图回拉。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def pr_mem_m {n} (x y : Term n) : Formula 1 n :=
  .conj (.mem x y) (.neg (.mem y x))

@[simp] theorem pr_mem_closed_l {n} (x y : Term n) (hx : x.freeSupport = []) (hy : y.freeSupport = []) :
    (pr_mem_m x y).FreeClosed := ⟨⟨hx, hy⟩, hy, hx⟩

noncomputable def pr_all_m {n} (s : Term n) (φ : Formula 1 (n + 1)) : Formula 1 n :=
  .forallE (.imp (pr_mem_m .newest s.weaken) φ)

@[simp] theorem pr_all_closed_l {n} (s : Term n) (p : Formula 1 (n + 1))
    (hs : s.freeSupport = []) (hp : p.FreeClosed) : (pr_all_m s p).FreeClosed := by
  exact ⟨pr_mem_closed_l _ _ rfl (by simpa using hs), hp⟩

theorem pr_mem_sat_l (h : M.Models KP) {c X A R : M.Domain} (hs : Spred_d I c X A R)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (x y : Term n) :
    Formula.satisfies ρ (pr_mem_m x y) ↔ M.mem (x.eval ρ).val (y.eval ρ).val := by
  rw [pr_mem_m, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_mem_iff]
  exact spred_mem_l I h hs (x.eval ρ).property (y.eval ρ).property

private theorem pr_mark_sat_l (h : M.Models KP) {c X A R : M.Domain} (hs : Spred_d I c X A R)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (x : Term n) :
    Formula.satisfies ρ (.mem x x) ↔ M.mem (x.eval ρ).val A := by
  rw [Formula.satisfies_mem_iff]
  exact (spred_read_l I h hs (x.eval ρ).val (x.eval ρ).val).1

theorem pr_all_sat_l (h : M.Models KP) {c X A R : M.Domain} (hs : Spred_d I c X A R)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (s : Term n) (φ : Formula 1 (n + 1)) :
    Formula.satisfies ρ (pr_all_m s φ) ↔ ∀ x : {z // M.mem z X},
      M.mem x.val (s.eval ρ).val → Formula.satisfies (ρ.push x) φ := by
  simp only [pr_all_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    pr_mem_sat_l I h hs, Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  rfl

noncomputable def pr_cut_m {n} (x y : Term n) : Formula 1 n :=
  .conj (pr_all_m y (.conj (pr_mem_m .newest x.weaken) (.mem .newest .newest)))
    (pr_all_m x (.imp (.mem .newest .newest) (pr_mem_m .newest y.weaken)))

@[simp] theorem pr_cut_closed_l {n} (x y : Term n) (hx : x.freeSupport = []) (hy : y.freeSupport = []) :
    (pr_cut_m x y).FreeClosed :=
  ⟨pr_all_closed_l _ _ hy ⟨pr_mem_closed_l _ _ rfl (by simpa using hx), rfl, rfl⟩,
    pr_all_closed_l _ _ hx ⟨⟨rfl, rfl⟩, pr_mem_closed_l _ _ rfl (by simpa using hy)⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem pr_cut_term_sat_l (h : M.Models KP) {c X A R : M.Domain} (hs : Spred_d I c X A R)
    (ht : M.TransitiveSet X) {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (s t : Term n) :
    Formula.satisfies ρ (pr_cut_m s t) ↔ Ra_cut_d A (s.eval ρ).val (t.eval ρ).val := by
  simp only [pr_cut_m, Formula.satisfies_conj_iff, pr_all_sat_l I h hs, Formula.satisfies_imp_iff,
    pr_mem_sat_l I h hs, pr_mark_sat_l I h hs, Definitional.Term.eval_weaken]
  let x := s.eval ρ
  let y := t.eval ρ
  change ((∀ z : {z // M.mem z X}, M.mem z.val y.val → M.mem z.val x.val ∧ M.mem z.val A) ∧
    (∀ z : {z // M.mem z X}, M.mem z.val x.val → M.mem z.val A → M.mem z.val y.val)) ↔ _
  exact ⟨fun h => ⟨fun z hz => h.1 ⟨z, ht y.val y.property z hz⟩ hz,
      fun z hz => h.2 ⟨z, ht x.val x.property z hz⟩ hz⟩,
    fun h => ⟨fun z => h.1 z.val, fun z => h.2 z.val⟩⟩

private noncomputable def pr_cut_s : UnarySchema 1 where
  code := closedₛ pr_cut_m (.bound 1) .newest

private theorem pr_cut_sat_l (h : M.Models KP) {c X A R : M.Domain} (hs : Spred_d I c X A R)
    (ht : M.TransitiveSet X) (x y : {z // M.mem z X}) :
    pr_cut_s.denote (⟨fun _ => x, fun _ => x⟩ : Env (smdl_structure_l I (R := R) hs.1.2.1) 1) y ↔
      Ra_cut_d A x.val y.val := by
  let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 1 := ⟨fun _ => x, fun _ => x⟩
  exact (UnarySchema.denote_iff pr_cut_s ρ y).trans (pr_cut_term_sat_l I h hs ht (ρ.push y) (.bound 1) .newest)

/-- 原 Δ₀ 公式先恢复实际隶属，再在传递载体上用有界绝对性读取。 -/
noncomputable def pr_base_m {n} (p : Formula 1 n) : Formula 1 n := spred_core_l (source_core_l p)

@[simp] theorem pr_base_closed_l {n} (p : Formula 1 n) (hp : p.FreeClosed) : (pr_base_m p).FreeClosed :=
  spred_core_closed_l _ (source_core_closed_l p hp)

def pr_env_l {c X A R : M.Domain} {hs : Spred_d I c X A R} {n}
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) : Env M n :=
  ⟨fun i => (ρ.bound i).val, fun i => (ρ.free i).val⟩

theorem pr_eval_l {c X A R : M.Domain} {hs : Spred_d I c X A R} {n}
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (t : Term n) :
    t.eval (pr_env_l I (hs := hs) ρ) = (t.eval ρ).val := by cases t <;> rfl

theorem pr_base_sat_l (h : M.Models KP) {c X A R : M.Domain} (hs : Spred_d I c X A R)
    (ht : M.TransitiveSet X) {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n)
    (p : Formula 1 n) (hp : p.IsDelta0) : Formula.satisfies ρ (pr_base_m p) ↔
      Formula.satisfies (pr_env_l I (hs := hs) ρ) p := by
  obtain ⟨x, hx⟩ := hs.1.2.1
  let ne : Nonempty {x // M.mem x X} := ⟨⟨x, hx⟩⟩
  let η : Env (rt_model_l X ne) n := ⟨ρ.bound, ρ.free⟩
  exact (spred_core_sat_l I h hs ne (source_core_l p) η).trans
    ((source_core_sat_l p η).trans (rt_model_delta_l ht ne hp η))

theorem spred_cut_image_l (Z : M.Models ZF) {ω X A Y B j x u y v : M.Domain}
    (hw : M.IsOmega ω) (ed : Spred_emb_d I ω X A Y B j) (hx : M.TransitiveSet X) (hy : M.TransitiveSet Y)
    (hxj : M.PairMember I x u j) (hyj : M.PairMember I y v j) : Ra_cut_d A x y ↔ Ra_cut_d B u v := by
  obtain_dep ⟨c, R, d, S, hs, ht, hj⟩ := ed
  let a : {z // M.mem z X} := ⟨x, hj.1.1.input_mem_of_pairMember hxj⟩
  let b : {z // M.mem z X} := ⟨y, hj.1.1.input_mem_of_pairMember hyj⟩
  let a' : {z // M.mem z Y} := ⟨u, hj.1.1.output_mem_of_pairMember hxj⟩
  let b' : {z // M.mem z Y} := ⟨v, hj.1.1.output_mem_of_pairMember hyj⟩
  have sat := smap_source_l I Z hw hs.1 ht.1 hj pr_cut_s.code.erase pr_cut_s.code.closed
    ((⟨fun _ => a, fun _ => a⟩ : Env _ 1).push b) ((⟨fun _ => a', fun _ => a'⟩ : Env _ 1).push b')
    (Fin.cases hyj (fun _ => hxj))
  exact (pr_cut_sat_l I (ZF.modelsKP Z) hs hx a b).symm.trans
    (sat.trans (pr_cut_sat_l I (ZF.modelsKP Z) ht hy a' b'))

private theorem pr_cut_exists_sat_l (h : M.Models KP) {c X A R : M.Domain} (hs : Spred_d I c X A R)
    (ht : M.TransitiveSet X) (x : {z // M.mem z X}) :
    Formula.satisfies (⟨fun _ => x, fun _ => x⟩ : Env (smdl_structure_l I (R := R) hs.1.2.1) 1)
      (.existsE pr_cut_s.code.erase) ↔ ∃ v, M.mem v X ∧ Ra_cut_d A x.val v := by
  rw [Formula.satisfies_exists_iff]
  exact ⟨fun ⟨v, hv⟩ => ⟨v.val, v.property, (pr_cut_sat_l I h hs ht x v).mp hv⟩,
    fun ⟨v, hv, hc⟩ => ⟨⟨v, hv⟩, (pr_cut_sat_l I h hs ht x ⟨v, hv⟩).mpr hc⟩⟩

private theorem spred_cut_exists_iff_l (Z : M.Models ZF) {ω X A Y B j x u : M.Domain}
    (hw : M.IsOmega ω) (ed : Spred_emb_d I ω X A Y B j) (hx : M.TransitiveSet X) (hy : M.TransitiveSet Y)
    (hjx : M.PairMember I x u j) :
    (∃ v, M.mem v X ∧ Ra_cut_d A x v) ↔ ∃ v, M.mem v Y ∧ Ra_cut_d B u v := by
  obtain_dep ⟨c, R, d, S, hs, ht, hj⟩ := ed
  let a : {z // M.mem z X} := ⟨x, hj.1.1.input_mem_of_pairMember hjx⟩
  let a' : {z // M.mem z Y} := ⟨u, hj.1.1.output_mem_of_pairMember hjx⟩
  have sat := smap_source_l I Z hw hs.1 ht.1 hj (.existsE pr_cut_s.code.erase) pr_cut_s.code.closed
    ⟨fun _ => a, fun _ => a⟩ ⟨fun _ => a', fun _ => a'⟩ (fun _ => hjx)
  exact (pr_cut_exists_sat_l I (ZF.modelsKP Z) hs hx a).symm.trans
    (sat.trans (pr_cut_exists_sat_l I (ZF.modelsKP Z) ht hy a'))

/-- 对原成员语言的有界矩阵，完全初等性回拉实际存在见证。 -/
private theorem spred_exists_delta_l (Z : M.Models ZF) {ω X A Y B j : M.Domain}
    (hw : M.IsOmega ω) (ed : Spred_emb_d I ω X A Y B j) (hx : M.TransitiveSet X) (hy : M.TransitiveSet Y)
    {n} (p : Delta0UnarySchema n) (ρ η : Env M n) (hρη : ∀ i, M.PairMember I (ρ.bound i) (η.bound i) j) :
    (∃ v, M.mem v X ∧ p.toUnarySchema.denote ρ v) ↔ ∃ v, M.mem v Y ∧ p.toUnarySchema.denote η v := by
  classical
  have e := spred_forall_delta_l I Z hw ed hx hy (.neg p.code.erase) p.code.closed (.neg p.delta0) ρ η hρη
  simp only [Formula.satisfies_neg_iff, ← UnarySchema.denote_iff] at e
  have e' : (¬ ∃ v, M.mem v X ∧ p.toUnarySchema.denote ρ v) ↔
      ¬ ∃ v, M.mem v Y ∧ p.toUnarySchema.denote η v := by simpa only [not_exists, not_and] using e
  exact Classical.not_not.symm.trans ((not_congr e').trans Classical.not_not)

theorem spred_rud_closed_l (Z : M.Models ZF) {ω X A Y B j : M.Domain}
    (hw : M.IsOmega ω) (ed : Spred_emb_d I ω X A Y B j) (hx : M.TransitiveSet X) (hy : M.TransitiveSet Y)
    (hB : Ra_closed_d B Y) : Ra_closed_d A X := by
  let h := ZF.modelsKP Z
  have fn : M.IsSetFunctionFromTo I j X Y := ed.elim fun c ⟨R, d, S, _, _, hm⟩ => hm.1.1
  constructor
  · intro k x y z hx' hy' hz' v hv
    obtain_dep ⟨a, ha, hxa⟩ := fn.2.2 x hx'
    obtain_dep ⟨b, hb, hyb⟩ := fn.2.2 y hy'
    obtain_dep ⟨c, hc, hzc⟩ := fn.2.2 z hz'
    let ρ : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => z)), fun _ => x⟩
    let η : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
    have read (r : Env M 3) t : (jc_rud_s k).toUnarySchema.denote r t ↔
        Rd_fun_d k (r.bound 0) (r.bound 1) (r.bound 2) t := by
      simp only [schema_read, jc_rud_s, rd_graph_sat_l h]; rfl
    obtain_dep ⟨w, hw', hkw⟩ := hB.1.exists_l h k ha hb hc
    obtain_dep ⟨t, ht, hv'⟩ := (spred_exists_delta_l I Z hw ed hx hy (jc_rud_s k) ρ η
      (Fin.cases hxa (Fin.cases hyb (fun _ => hzc)))).mpr ⟨w, hw', (read η w).mpr hkw⟩
    exact rd_fun_unique_l h.1 ((read ρ t).mp hv') hv ▸ ht
  · intro x hx' v hv
    obtain_dep ⟨u, hu, hxu⟩ := fn.2.2 x hx'
    obtain ⟨w, hw'⟩ := ra_cut_exists_l h B u
    obtain_dep ⟨v', hv', hcut⟩ := (spred_cut_exists_iff_l I Z hw ed hx hy hxu).mpr
      ⟨w, hB.2 u hu w hw', hw'⟩
    exact ra_cut_unique_l h.1 hcut hv ▸ hv'

/-- 微后继的有限见证沿初等图搬运。谓词参数只取初始集上的实际迹。 -/
theorem spred_micro_image_l (Z : M.Models ZF) {ω X A Y B j x u y v : M.Domain}
    (hw : M.IsOmega ω) (ed : Spred_emb_d I ω X A Y B j) (hx : M.TransitiveSet X) (hy : M.TransitiveSet Y)
    (hX : Ra_closed_d A X) (tx : M.TransitiveSet x) (hxj : M.PairMember I x u j) (hyj : M.PairMember I y v j) :
    Ra_micro_d A x y ↔ Ra_micro_d B u v := by
  let h := ZF.modelsKP Z
  have inj : M.IsSetInjectionFromTo I j X Y := by
    obtain_dep ⟨c, R, d, S, hs, ht, hj⟩ := ed
    exact hj.1
  have forward {y v : M.Domain} (edge : M.PairMember I y v j) (step : Ra_micro_d A x y) : Ra_micro_d B u v := by
    obtain_dep ⟨S, V, hs, hv, hstep⟩ := step
    have hSX := rd_succ_closed_l h hX.1 (inj.1.input_mem_of_pairMember hxj) hs
    have ts := ra_succ_trans_l h.1 tx hs
    have hVX := rd_step_closed_l h hX.1 hSX ts hv
    obtain ⟨C, hc⟩ := ra_cut_exists_l h A S
    obtain_dep ⟨s, _, es⟩ := inj.1.2.2 S hSX
    obtain_dep ⟨w, _, ew⟩ := inj.1.2.2 V hVX
    obtain_dep ⟨D, _, eD⟩ := inj.1.2.2 C (hX.2 S hSX C hc)
    let pair (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    have next := spred_delta_l I Z hw ed hx hy (KP.succ0_m .newest (.bound 1)) (KP.succ0_m_freeClosed _ _ rfl rfl)
      (KP.succ0_delta_l ..) (pair S x) (pair s u) (Fin.cases es (fun _ => hxj))
    have next' : M.SuccessorOf s u := (KP.succ0_sat_l h.1 (pair s u) .newest (.bound 1)).mp
      (next.mp ((KP.succ0_sat_l h.1 (pair S x) .newest (.bound 1)).mpr hs))
    have ts' : M.TransitiveSet s := by
      let ρ : Env M 1 := ⟨fun _ => S, fun _ => S⟩
      let η : Env M 1 := ⟨fun _ => s, fun _ => s⟩
      have abs := spred_delta_l I Z hw ed hx hy (Formula.isTransitive .newest) (Formula.isTransitive_freeClosed _ rfl)
        (Formula.isTransitive_delta0 _) ρ η (fun _ => es)
      exact (Formula.satisfies_isTransitive_iff ..).mp (abs.mp ((Formula.satisfies_isTransitive_iff ..).mpr ts))
    have hv' : Rd_step_d s w := by
      have abs := spred_delta_l I Z hw ed hx hy (rd_step_m (.bound 1) .newest) (rd_step_m_freeClosed _ _ rfl rfl)
        (rd_step_delta_l ..) (pair V S) (pair w s) (Fin.cases ew (fun _ => es))
      exact (rd_step_sat_l h ..).mp (abs.mp ((rd_step_sat_l h ..).mpr hv))
    have hd := (spred_cut_image_l I Z hw ed hx hy es eD).mp hc
    let row (a b c d : M.Domain) : Env M 4 := ⟨Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))), fun _ => a⟩
    have abs := spred_delta_l I Z hw ed hx hy (ra_extend_m (.bound 3) (.bound 2) (.bound 1) .newest)
      (ra_extend_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (ra_extend_delta_l ..) (row y V S C) (row v w s D)
      (Fin.cases edge (Fin.cases ew (Fin.cases es (fun _ => eD))))
    have hcut := (ra_extend_trace_l h ts hc).mp hstep
    have hw' : Ra_extend_d D s w v := (ra_extend_sat_l ..).mp (abs.mp ((ra_extend_sat_l ..).mpr hcut))
    exact ⟨s, w, next', hv', (ra_extend_trace_l h ts' hd).mpr hw'⟩
  refine ⟨forward hyj, fun hk => ?_⟩
  obtain ⟨z, hz⟩ := ra_micro_exists_l h A x
  obtain_dep ⟨t, _, hzt⟩ := inj.1.2.2 z (ra_micro_closed_l h hX (inj.1.input_mem_of_pairMember hxj) tx hz)
  have e := ra_micro_unique_l h (forward hzt hz) hk
  exact inj.2 z y v (e ▸ hzt) hyj ▸ hz

end YesMetaZFC.SetTheory.InnerModel
