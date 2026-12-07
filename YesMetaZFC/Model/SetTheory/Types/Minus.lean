import YesMetaZFC.Model.SetTheory.Internal.RelativizationCorrect
import YesMetaZFC.Model.SetTheory.Internal.LargestSet
import YesMetaZFC.Model.SetTheory.Types.Embedding
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 类型向前一秩层限制的纯语法代码

先编译所有量词的载体限制，再绑定该载体为当前结构的最大集合。
输出证书只包含原指令、自然数坐标和实际函数图，不包含真值假设。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule stm_bound := sbound_sat_l
set_predicate_rule stm_state := sr_state_sat_l
set_predicate_rule stm_entry := Formula.satisfies_orderedPairMem_iff
set_predicate_rule stm_top := sr_top_code_sat_l
set_predicate_rule stm_and := sr_and_sat_l
set_predicate_rule stm_at := sr_at_sat_l
set_predicate_rule stm_num := sc_num_sat_l
set_predicate_rule stm_formula := sformula_sat_l
set_predicate_rule stm_code := OrderedPairConvention.Interpretation.satisfies_code_iff

set_predicate Sr_minus_d / sr_minus_m (ω F n r G m u) in M using I :=
  ⟪∃ b T v w t, b ∈ ω ∧ stm_bound(F, b) ∧ stm_state(ω, b, F, n, m, G, T) ∧
    stm_entry(r, v, T) ∧ stm_top(b, G, w) ∧ stm_and(G, t, w, v) ∧ stm_at[3] (G, u, b, t)⟫

theorem sr_minus_build_l (hZF : M.Models ZF) {ω F n r : M.Domain} (hω : M.IsOmega ω)
    (hF : Sfm_d I ω n F) (hr : M.mem r n) : ∃ m G u, Sr_minus_d I ω F n r G m u := by
  obtain_dep ⟨b, m, G, T, hb, bound, state⟩ := sr_compile_l I hZF hω hF
  obtain_dep ⟨v, hv, hrv⟩ := state.map.2.2 r hr
  obtain_dep ⟨m₁, G₁, w, h₁, top⟩ := sr_top_build_l I hZF hω hb state.program
  obtain_dep ⟨m₂, G₂, t, h₂, conj⟩ := sr_and_build_l I hZF hω h₁.program h₁.root (h₁.span v hv)
  obtain_dep ⟨l, H, h₃, ex⟩ := sr_ex_add_l I hZF hω h₂.program hb h₂.root
  exact_pack ⟨l, H, m₂, b, T, v, w, t, hb, bound, state.extend_l I ((h₁.comp I h₂).comp I h₃),
    hrv, top.extend_l I (h₂.comp I h₃), conj.extend_l I h₃, ex⟩

theorem Sr_minus_d.program_l {ω F n r G m u : M.Domain} (h : Sr_minus_d I ω F n r G m u) :
    Sfm_d I ω m G ∧ M.mem u m := by
  obtain_dep ⟨_, _, _, _, _, _, _, state, _, _, _, c, hc, _⟩ := h
  exact ⟨state.program, (state.program.2.1.2.2 u).mpr ⟨c, hc⟩⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 向前一秩层限制的语义

最大集合代码使新绑定的载体唯一等于指定小载体；限制证书随后恢复
原程序的真值；类型查询仍只使用原来的参数赋值。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem Sr_minus_d.correct_l (hZF : M.Models ZF) {ω F n r G m u c X R d Y S E D f : M.Domain}
    (hω : M.IsOmega ω) (hF : Sfm_d I ω n F) (h : Sr_minus_d I ω F n r G m u)
    (hm : Smem_d I c X R) (hn : Smem_d I d Y S) (hY : M.TransitiveSet Y) (top : Sr_top_d Y X)
    (hE : M.IsFunctionSpace I E ω X) (hD : M.IsFunctionSpace I D ω Y) (hf : M.mem f E) :
    Ssat_d I X R E F n r f ↔ Ssat_d I Y S D G m u f := by
  obtain_dep ⟨b, T, v, w, t, hb, bound, state, hrv, topcode, conj, cu, hcu, op⟩ := h
  have sub := hY X top.1
  have context := sr_context_l I hm hn sub top.1 hE hD
  have row := state.correct_l I hZF hF bound context (state.map.input_mem_of_pairMember hrv) hrv
  have ff := (hE f).mp hf
  have fg : M.IsSetFunctionFromTo I f ω Y := ⟨ff.1, ff.2.1, fun i hi =>
    (ff.2.2 i hi).imp fun x hx => ⟨sub x hx.1, hx.2⟩⟩
  have hg := (hD f).mpr fg
  obtain_dep ⟨H, hH⟩ := seval_exists_l I hZF Y S D G state.program.2.1.1
  have read Z g (hZ : M.mem Z Y) (update : Senv_update_d I f b Z g) :
      Ssat_d I Y S D G m t g ↔ Sr_top_d Y Z ∧ Ssat_d I Y S D G m v g := by
    have hg := (hD g).mpr (update.function_l I fg hb hZ)
    exact (conj.correct_l I hZF state.program hg).trans (and_congr
      (topcode.correct_l I hZF hω state.program hn hY hD hg ((update.2 b Z).mpr (Or.inl ⟨rfl, rfl⟩))) Iff.rfl)
  rw [ssat_exists_l I hZF state.program hH hcu op hg]
  constructor
  · intro truth
    obtain_dep ⟨g, update, fn⟩ := senv_update_exists_l I hZF fg hb top.1
    have agree := update.agree_l I (KP.mem_irrefl_d (ZF.modelsKP hZF) b)
    exact ⟨X, g, top.1, update, (read X g top.1 update).mpr
      ⟨top, (row f g hf ((hD g).mpr fn) ((update.2 b X).mpr (Or.inl ⟨rfl, rfl⟩)) agree).mp truth⟩⟩
  · rintro ⟨Z, g, hZ, update, truth⟩
    obtain_dep ⟨top', truth'⟩ := (read Z g hZ update).mp truth
    have eq := top'.unique_l hZF.1 top
    subst Z
    exact (row f g hf ((hD g).mpr (update.function_l I fg hb top.1))
      ((update.2 b X).mpr (Or.inl ⟨rfl, rfl⟩)) (update.agree_l I (KP.mem_irrefl_d (ZF.modelsKP hZF) b))).mpr truth'

/-- 自动构造两边的赋值空间，把同一语法证书接回统一满足关系。 -/
theorem Sr_minus_d.satisfies_l (hZF : M.Models ZF) {ω F n r G m u c X R d Y S a a' f : M.Domain}
    (hω : M.IsOmega ω) (h : Sr_minus_d I ω F n r G m u)
    (ha : Sformula_d I ω a n F r) (ha' : Sformula_d I ω a' m G u)
    (hm : Smem_d I c X R) (hn : Smem_d I d Y S) (hY : M.TransitiveSet Y) (top : Sr_top_d Y X)
    (hf : M.IsSetFunctionFromTo I f ω X) : Satisfies_d I ω c a f ↔ Satisfies_d I ω d a' f := by
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace hZF I ω X
  obtain_dep ⟨D, hD⟩ := ZF.exists_functionSpace hZF I ω Y
  exact (satisfies_decode_l I hZF.1 hm.1 ha hE).trans
    ((h.correct_l I hZF hω ha.2.1 hm hn hY top hE hD ((hE f).mpr hf)).trans
      (satisfies_decode_l I hZF.1 hn.1 ha' hD).symm)

theorem sr_minus_formula_l (hZF : M.Models ZF) {ω a n F r : M.Domain} (hω : M.IsOmega ω)
    (ha : Sformula_d I ω a n F r) : ∃ a' m G u, Sformula_d I ω a' m G u ∧ Sr_minus_d I ω F n r G m u := by
  obtain_dep ⟨m, G, u, h⟩ := sr_minus_build_l I hZF hω ha.2.1 ha.2.2
  obtain_dep ⟨a', code⟩ := I.total G u
  have shape := h.program_l I
  exact_pack ⟨a', m, G, u, ⟨code, shape.1, shape.2⟩, h⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 完整类型的前驱算子

只改变查询的公式码，保留原名字列。查询之间的关系由实际语法证书定义，
不量化真值保持条件；前驱类型是上一级类型在这条关系下的逆像。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Tm_code_d / tm_code_m (ω z z') in M using I :=
  ⟪∃ a a' n F r m G u, stm_num(ω, a, z) ∧ stm_num(ω, a', z') ∧
    stm_formula(ω, a, n, F, r) ∧ stm_formula(ω, a', m, G, u) ∧ Sr_minus_d(ω, F, n, r, G, m, u)⟫

theorem Tm_code_d.natural_l (hZF : M.Models ZF) {ω z w : M.Domain} (hω : M.IsOmega ω)
    (h : Tm_code_d I ω z w) : M.mem z ω ∧ M.mem w ω := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, hz, hw, _⟩ := h
  exact ⟨sc_num_natural_l I hZF hω hz, sc_num_natural_l I hZF hω hw⟩

set_predicate Tm_query_d / tm_query_m (ω p q) in M using I :=
  ⟪∃ z e z', stm_code(p, z, e) ∧ stm_code(q, z', e) ∧ Tm_code_d(ω, z, z')⟫

set_predicate Tm_minus_d / tm_minus_m (ω D t u) in M using I :=
  ⟪∀ p, p ∈ u ↔ p ∈ D ∧ ∃ q, Tm_query_d(ω, p, q) ∧ q ∈ t⟫

theorem tm_minus_exists_l (hZF : M.Models ZF) (ω D t : M.Domain) : ∃ u, Tm_minus_d I ω D t u := by
  let φ : UnarySchema 2 := { code := closedₛ .existsE (.conj
    (tm_query_m (.bound 3) (.bound 1) .newest) (.mem .newest (.bound 2))) }
  let ρ : Env M 2 := ⟨Fin.cases t (fun _ => ω), fun _ => ω⟩
  obtain_dep ⟨u, sep⟩ := ZF.separation_exists_d hZF φ ρ D
  refine ⟨u, fun p => (sep p).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, tm_query_sat_l I hZF.1,
    Formula.satisfies_mem_iff]; rfl

theorem Tm_minus_d.unique_l (hE : Extensional M) {ω D t u v : M.Domain}
    (h : Tm_minus_d I ω D t u) (k : Tm_minus_d I ω D t v) : u = v :=
  hE.eq_of_same_members u v (fun p => (h p).trans (k p).symm)

end YesMetaZFC.SetTheory.Internal

/-! ## 查询域对公式码替换的封闭性

查询域只约束名字列，允许全部自然数公式码。这个有界条件可送到初等像，
因此目标查询不必属于旧查询的逐点像，限制算子仍可在同一名字列内往返。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Tt_slots_d (ω D : M.Domain) : Prop := ∀ p z e w,
  M.mem p D → M.mem z ω → M.mem w ω → KPair_d M p z e → ∃ q, M.mem q D ∧ KPair_d M q w e

set_predicate Tt_slots_check_d / tt_slots_m (ω D) in M satisfies tt_slots_read_l :=
  ⟪∀ p ∈ D, ∀ z ∈ ω, ∀ a ∈ p, ∀ e ∈ a, ∀ w ∈ ω, kpair0_sat_l(p, z, e) → (∃ q ∈ D, kpair0_sat_l(q, w, e))⟫


theorem tt_slots_delta_l {d} (ω D : Term d) : (tt_slots_m ω D).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (kpair0_delta_l ..) (.existsMem _ (kpair0_delta_l ..)))))))

theorem tt_slots_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω D : Term d) :
    Formula.satisfies ρ (tt_slots_m ω D) ↔ Tt_slots_d (ω.eval ρ) (D.eval ρ) := by
  simp (disch := assumption) only [tt_slots_read_l (M := M), Tt_slots_check_d]
  constructor
  · intro h p z e w hp hz hw code
    obtain_dep ⟨a, ha, he⟩ := (kpair_union_l M code e).mpr (Or.inr rfl)
    exact h p hp z hz a ha e he w hw code
  · intro h p hp z hz _ _ e _ w hw code
    exact h p z e w hp hz hw code

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem Tt_pool_d.slots_l {ω n U D : M.Domain} (h : Tt_pool_d I ω n U D) : Tt_slots_d ω D := by
  obtain_dep ⟨N, E, _, _, prod⟩ := h
  intro p z e w hp _ hw code
  obtain_dep ⟨z', _, e', he, cp⟩ := (prod p).mp hp
  obtain_dep ⟨ez, ee⟩ := kpair_injective_l M cp code
  subst z' e'
  obtain_dep ⟨q, cq⟩ := (I).total w e
  exact ⟨q, (prod q).mpr ⟨w, hw, e, he, cq⟩, cq⟩

theorem Smap_d.type_slots_l {ω X R c Y S d j D D' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y) (hωX : M.mem ω X)
    (hm : Smem_d I c X R) (hn : Smem_d I d Y S) (hj : Smap_d I ω c d X Y j)
    (hD : Rd_entry_d D D' j) (h : Tt_slots_d ω D) : Tt_slots_d ω D' := by
  have hωj := hj.omega_l I hZF hω hX hY hm hn hωX
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => ω), fun _ => ω⟩
  let η : Env M 2 := ⟨Fin.cases D' (fun _ => ω), fun _ => ω⟩
  have tr := smap_delta_l I hZF hω hX hY hm hn hj (tt_slots_m (.bound 1) .newest)
    (tt_slots_m_freeClosed _ _ rfl rfl) (tt_slots_delta_l ..) ρ η (Fin.cases hD (fun _ => hωj))
  exact (tt_slots_sat_l hZF.1 η (.bound 1) .newest).mp
    (tr.mp ((tt_slots_sat_l hZF.1 ρ (.bound 1) .newest).mpr h))

end YesMetaZFC.SetTheory.Internal

/-! ## 前驱类型由同一元组在前一秩层实现

查询域不变，名字列不变；每个合法公式都有实际限制代码。
纯语法证书的正确性使所有编译结果给出同一真值，故逆像正是前一层的完整类型。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem tm_query_exists_l {ω p z e a : M.Domain} (hω : M.IsOmega ω) (hp : (I).Codes p z e)
    (hz : Sc_num_d I ω a z) : ∃ q, Tm_query_d I ω p q := by
  have code := hz
  obtain_dep ⟨n, F, r, _, _, ha, _⟩ := code
  obtain_dep ⟨a', m, G, u, ha', lower⟩ := sr_minus_formula_l I hZF hω ha
  obtain_dep ⟨z', hz'⟩ := sc_num_exists_l I hZF hω ha'
  obtain_dep ⟨q, hq⟩ := (I).total z' e
  exact_pack ⟨q, z, e, z', hp, hq, a, a', n, F, r, m, G, u, hz, hz', ha, ha', lower⟩

theorem Tm_query_d.pool_l {ω p q n U D : M.Domain} (hω : M.IsOmega ω)
    (h : Tm_query_d I ω p q) (pool : Tt_pool_d I ω n U D) (hp : M.mem p D) : M.mem q D := by
  obtain_dep ⟨z, e, z', cp, cq, _, a', _, _, _, _, _, _, _, hz', _⟩ := h
  obtain_dep ⟨N, E, _, _, prod⟩ := pool
  obtain_dep ⟨v, _, s, he, code⟩ := (prod p).mp hp
  obtain_dep ⟨ez, ee⟩ := (I).injective code cp
  subst v s
  exact (prod q).mpr ⟨z', sc_num_natural_l I hZF hω hz', e, he, cq⟩

theorem Tm_query_d.slots_l {ω p q D : M.Domain} (hω : M.IsOmega ω)
    (h : Tm_query_d I ω p q) (slots : Tt_slots_d ω D) : M.mem p D ↔ M.mem q D := by
  obtain_dep ⟨z, e, w, cp, cq, code⟩ := h
  have zw := code.natural_l I hZF hω
  constructor
  · intro hp
    obtain_dep ⟨q', hq', cq'⟩ := slots p z e w hp zw.1 zw.2 cp
    exact kpair_unique_l M hZF.1 cq' cq ▸ hq'
  · intro hq
    obtain_dep ⟨p', hp', cp'⟩ := slots q w e z hq zw.2 zw.1 cq
    exact kpair_unique_l M hZF.1 cp' cp ▸ hp'

theorem Tm_query_d.sat_l {ω c X R d Y S n s δ p q z b e a f : M.Domain}
    (hω : M.IsOmega ω) (h : Tm_query_d I ω p q)
    (hm : Smem_d I c X R) (hn : Smem_d I d Y S) (hY : M.TransitiveSet Y) (top : Sr_top_d Y X)
    (hp : (I).Codes p z e) (hz : M.mem z ω) (hb : M.mem b ω) (he : M.IsDomainOf I b e)
    (ha : Tn_assign_d n s δ e a) (hf : Senv_fill_d I ω δ b a f) (ff : Fn0_d ω X f) :
    Tt_query_d I ω c n s δ p ↔ Tt_query_d I ω d n s δ q := by
  obtain_dep ⟨z₀, e₀, z', cp, cq, c₀, c₁, l, F, r, m, G, u, code₀, code₁, form₀, form₁, lower⟩ := h
  obtain_dep ⟨ez, ee⟩ := (I).injective cp hp
  subst z₀ e₀
  exact (tt_query_decode_l I (ZF.modelsKP hZF) hp hz hb he ha hf).trans
    ((sc_sat_decode_l I hZF hω code₀).trans ((lower.satisfies_l I hZF hω form₀ form₁ hm hn hY top
      (fn0_function_l (ZF.modelsKP hZF) ff)).trans ((sc_sat_decode_l I hZF hω code₁).symm.trans
        (tt_query_decode_l I (ZF.modelsKP hZF) cq (sc_num_natural_l I hZF hω code₁) hb he ha hf).symm)))

/-- 最大元素给出的限制类型自动存在，且由原元组及同一常量域实现。 -/
theorem Tt_realized_d.minus_l {ω d Y S n s δ U D t X : M.Domain} (hω : M.IsOmega ω)
    (h : Tt_realized_d I ω d Y S n s δ U D t) (model : Smem_d I d Y S)
    (hY : M.TransitiveSet Y) (top : Sr_top_d Y X) (tuple : Fn0_d n X s)
    (point : M.mem δ X) (constants : M.MemberSubset U X) : ∃ c R u,
      Smem_d I c X R ∧ Tm_minus_d I ω D t u ∧ Tt_realized_d I ω c X R n s δ U D u := by
  obtain_dep ⟨c, R, code⟩ := smdl_membership_l I hZF ⟨δ, point⟩
  obtain_dep ⟨u, truth, _⟩ := tt_truth_exists_l I hZF ω c n s δ D
  refine_pack ⟨c, R, u, code, ?_, ⟨code.1, h.finite, tuple, point, constants, h.pool, truth⟩⟩
  intro p
  refine (truth p).trans (and_congr_right fun hpD => ?_)
  obtain_dep ⟨z, b, e, a, f, hp, hz, hb, he, ha, hf, ff, decode⟩ :=
    Tt_pool_d.realize_l hZF (c := c) hω h.finite tuple point constants h.pool hpD
  constructor
  · intro hp'
    obtain_dep ⟨a₀, code₀, _⟩ := decode.mp hp'
    obtain_dep ⟨q, hq⟩ := tm_query_exists_l hZF hω hp code₀
    exact ⟨q, hq, (h.truth q).mpr ⟨hq.pool_l hZF hω h.pool hpD,
      (hq.sat_l hZF hω code model hY top hp hz hb he ha hf ff).mp hp'⟩⟩
  · rintro ⟨q, hq, hqt⟩
    exact (hq.sat_l hZF hω code model hY top hp hz hb he ha hf ff).mpr ((h.truth q).mp hqt).2

/-- Neeman 3.5 的类型保持结论：V(η+1) 中的类型经限制后，由同一元组在 Vη 中实现。 -/
theorem tt_minus_rank_l {ω ν μ X Y d S n s δ U D t : M.Domain} (hω : M.IsOmega ω)
    (hV : V_d I ν X) (hW : V_d I μ Y) (hs : M.SuccessorOf μ ν)
    (h : Tt_realized_d I ω d Y S n s δ U D t) (model : Smem_d I d Y S)
    (tuple : Fn0_d n X s) (point : M.mem δ X) (constants : M.MemberSubset U X) : ∃ c R u,
      Smem_d I c X R ∧ Tm_minus_d I ω D t u ∧ Tt_realized_d I ω c X R n s δ U D u :=
  h.minus_l hZF hω model (v_transitive_l I hW)
    (sr_top_power_l (ZF.v_successor_l I hZF hV hW hs)) tuple point constants

/-- 缩小常量域与取前驱交换；实际构造限制后的前驱，而非另加投影存在前提。 -/
theorem tm_minus_project_l {ω D E t t₀ u : M.Domain} (hω : M.IsOmega ω)
    (small : Tt_slots_d ω D) (large : Tt_slots_d ω E) (sub : M.MemberSubset t E)
    (cut : ∀ p, M.mem p t₀ ↔ M.mem p D ∧ M.mem p t) (h : Tm_minus_d I ω E t u) :
    ∃ u₀, Tm_minus_d I ω D t₀ u₀ ∧ ∀ p, M.mem p u₀ ↔ M.mem p D ∧ M.mem p u := by
  obtain ⟨u₀, h₀⟩ := tm_minus_exists_l I hZF ω D t₀
  refine ⟨u₀, h₀, fun p => (h₀ p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hp, q, code, hq⟩
    have qt := ((cut q).mp hq).2
    exact ⟨hp, (h p).mpr ⟨(code.slots_l hZF hω large).mpr (sub q qt), q, code, qt⟩⟩
  · rintro ⟨hp, hu⟩
    obtain_dep ⟨_, q, code, hq⟩ := (h p).mp hu
    exact ⟨hp, q, code, (cut q).mpr ⟨(code.slots_l hZF hω small).mp hp, hq⟩⟩

end YesMetaZFC.SetTheory.Internal
