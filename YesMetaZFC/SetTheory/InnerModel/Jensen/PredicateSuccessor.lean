import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition

/-! # 后继 Jensen 层的有限生成与凝聚

在扩张语言中表达从同一起层有限生成任一成员。这个句子沿初等图回拉；
源载体的 rudimentary 闭性给出反向包含，从而识别同一个宏后继。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private noncomputable def pr_micro_m {n} (x y : Term n) : Formula 1 n :=
  .existsE (.existsE (.existsE (.conj
    (pr_base_m (KP.succ0_m (.bound 2) x.weaken.weaken.weaken))
    (.conj (pr_base_m (rd_step_m (.bound 2) (.bound 1)))
      (.conj (pr_cut_m (.bound 2) .newest)
        (pr_base_m (ra_extend_m .newest (.bound 2) (.bound 1) y.weaken.weaken.weaken)))))))

@[simp] private theorem pr_micro_closed_l {n} (x y : Term n) (hx : x.freeSupport = []) (hy : y.freeSupport = []) :
    (pr_micro_m x y).FreeClosed := by
  simp -implicitDefEqProofs [pr_micro_m, Definitional.Formula.FreeClosed, hx, hy]

private theorem pr_micro_sigma1_l {n} (x y : Term n) : Pr_sigma1_d (pr_micro_m x y) :=
  .existsE (.existsE (.existsE (.bounded (.conj (.pure (KP.succ0_delta_l ..))
    (.conj (.pure (rd_step_delta_l ..)) (.conj (.cut ..) (.pure (ra_extend_delta_l ..))))))))

set_option backward.isDefEq.respectTransparency false in
private theorem pr_micro_cert_l (h : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (x y : Term n) :
    Formula.satisfies ρ (pr_micro_m x y) ↔
      ∃ S V B : {x // M.mem x C}, M.SuccessorOf S.val (x.eval ρ).val ∧
        Rd_step_d S.val V.val ∧ Ra_cut_d A S.val B.val ∧ Ra_extend_d B.val S.val V.val (y.eval ρ).val := by
  have ad (η : Env (smdl_structure_l I (R := R) hs.1.2.1) (n+3)) (s x : Term (n+3)) :
      Formula.satisfies η (pr_base_m (KP.succ0_m s x)) ↔ M.SuccessorOf (s.eval η).val (x.eval η).val :=
    (pr_base_sat_l I h hs hc η _ (KP.succ0_delta_l ..)).trans
      (by simpa only [pr_eval_l] using KP.succ0_sat_l h.1 (pr_env_l I (hs := hs) η) s x)
  have grow (η : Env (smdl_structure_l I (R := R) hs.1.2.1) (n+3)) (s w : Term (n+3)) :
      Formula.satisfies η (pr_base_m (rd_step_m s w)) ↔ Rd_step_d (s.eval η).val (w.eval η).val :=
    (pr_base_sat_l I h hs hc η _ (rd_step_delta_l ..)).trans
      (by simpa only [pr_eval_l] using rd_step_sat_l h (pr_env_l I (hs := hs) η) s w)
  have add (η : Env (smdl_structure_l I (R := R) hs.1.2.1) (n+3)) (b s w y : Term (n+3)) :
      Formula.satisfies η (pr_base_m (ra_extend_m b s w y)) ↔
        Ra_extend_d (b.eval η).val (s.eval η).val (w.eval η).val (y.eval η).val :=
    (pr_base_sat_l I h hs hc η _ (ra_extend_delta_l ..)).trans
      (by simpa only [pr_eval_l] using ra_extend_sat_l (pr_env_l I (hs := hs) η) b s w y)
  simp only [pr_micro_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, ad, grow, add,
    pr_cut_term_sat_l I h hs hc, Definitional.Term.eval_weaken]
  rfl

private theorem pr_micro_sound_l (h : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (x y : Term n)
    (tx : M.TransitiveSet (x.eval ρ).val) (sat : Formula.satisfies ρ (pr_micro_m x y)) :
    Ra_micro_d A (x.eval ρ).val (y.eval ρ).val := by
  obtain_dep ⟨S,V,B,hs',hv,hb,hy⟩ := (pr_micro_cert_l I h hs hc ρ x y).mp sat
  exact ⟨S.val,V.val,hs',hv,(ra_extend_trace_l h (ra_succ_trans_l h.1 tx hs') hb).mpr hy⟩

private theorem pr_micro_sat_l (h : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (closed : Ra_closed_d A C)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (x y : Term n)
    (tx : M.TransitiveSet (x.eval ρ).val) : Formula.satisfies ρ (pr_micro_m x y) ↔ Ra_micro_d A (x.eval ρ).val (y.eval ρ).val := by
  refine ⟨pr_micro_sound_l I h hs hc ρ x y tx, ?_⟩
  rintro ⟨S,V,hs',hv,hy⟩
  have hS := rd_succ_closed_l h closed.1 (x.eval ρ).property hs'
  have ts := ra_succ_trans_l h.1 tx hs'
  obtain ⟨B,hb⟩ := ra_cut_exists_l h A S
  exact (pr_micro_cert_l I h hs hc ρ x y).mpr
    ⟨⟨S,hS⟩,⟨V,rd_step_closed_l h closed.1 hS ts hv⟩,⟨B,closed.2 S hS B hb⟩,
      hs',hv,hb,(ra_extend_trace_l h ts hb).mp hy⟩

/-- 微后继的三个局部见证已经属于源层，有界初等性即可搬运。 -/
theorem Spred_s0map_d.micro_l (k : M.Models KP) {c d X A R Y B S j x u y v : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Ra_closed_d A X)
    (hx : M.TransitiveSet x) (xu : M.PairMember I x u j) (yv : M.PairMember I y v j)
    (step : Ra_micro_d A x y) : Ra_micro_d B u v := by
  let a : {t // M.mem t X} := ⟨x,f.inject.1.input_mem_of_pairMember xu⟩
  let b : {t // M.mem t Y} := ⟨u,f.inject.1.output_mem_of_pairMember xu⟩
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 :=
    ⟨Fin.cases ⟨y,f.inject.1.input_mem_of_pairMember yv⟩ (fun _ => a),fun _ => a⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 :=
    ⟨Fin.cases ⟨v,f.inject.1.output_mem_of_pairMember yv⟩ (fun _ => b),fun _ => b⟩
  have sat := (pr_micro_sat_l I k sx tx cl ρ (.bound 1) .newest hx).mpr step
  exact pr_micro_sound_l I k sy ty η (.bound 1) .newest ((f.transitive_l I k sx sy tx ty xu).mp hx)
    (f.sigma1_forward_l I (pr_micro_sigma1_l ..) (pr_micro_closed_l _ _ rfl rfl) ρ η
      (Fin.cases yv (fun _ => xu)) sat)

section
variable (h : M.Models KP)

private set_predicate Ra_arc_d / ra_arc_m (F i j U V) in M using h.1 :=
  ⟪KP.succ0_sat_l(j, i) ∧ rd_entry0_sat_l(i, U, F) ∧ rd_entry0_sat_l(j, V, F)⟫

private set_predicate Ra_route_d / ra_route_m (X t n P F) in M using h.1 :=
  ⟪KP.n0_sat_l(n) ∧ Fn0_d(n, P, F) ∧
    (∀ U ∈ P, Formula.satisfies_isTransitive_iff(U)) ∧
    (∃ e ∈ n, (∀ z ∈ e, ⊥) ∧ rd_entry0_sat_l(e, X, F)) ∧
    ∃ i ∈ n, ∃ U ∈ P, rd_entry0_sat_l(i, U, F) ∧ t ∈ U⟫

end

private theorem ra_arc_delta_l {n} (F i j U V : Term n) : (ra_arc_m F i j U V).IsDelta0 :=
  .conj (KP.succ0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

private theorem ra_route_delta_l {n} (X t k P F : Term n) : (ra_route_m X t k P F).IsDelta0 :=
  .conj (KP.n0_delta_l _) (.conj (fn0_delta_l ..) (.conj (.forallMem _ (Formula.isTransitive_delta0 _))
    (.conj (.existsMem _ (.conj (.forallMem _ .falsum) (rd_entry0_delta_l ..)))
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _)))))))

private noncomputable def pr_route_steps_m {n} (k P F : Term n) : Formula 1 n :=
  pr_all_m k (pr_all_m k.weaken (pr_all_m P.weaken.weaken (pr_all_m P.weaken.weaken.weaken
    (.imp (pr_base_m (ra_arc_m F.weaken.weaken.weaken.weaken (.bound 3) (.bound 2) (.bound 1) .newest))
      (pr_micro_m (.bound 1) .newest)))))

@[simp] private theorem pr_route_steps_closed_l {n} (k P F : Term n)
    (hk : k.freeSupport = []) (hP : P.freeSupport = []) (hF : F.freeSupport = []) : (pr_route_steps_m k P F).FreeClosed := by
  refine pr_all_closed_l _ _ hk (pr_all_closed_l _ _ (by simpa using hk)
    (pr_all_closed_l _ _ (by simpa using hP) (pr_all_closed_l _ _ (by simpa using hP) ?_)))
  exact ⟨pr_base_closed_l _ (ra_arc_m_freeClosed _ _ _ _ _ (by simpa using hF) rfl rfl rfl rfl),
    pr_micro_closed_l _ _ rfl rfl⟩

private def Ra_route_steps_d (A n P F : M.Domain) : Prop :=
  ∀ i, M.mem i n → ∀ j, M.mem j n → M.SuccessorOf j i →
    ∀ U, M.mem U P → ∀ V, M.mem V P → Rd_entry_d i U F → Rd_entry_d j V F → Ra_micro_d A U V

set_option backward.isDefEq.respectTransparency false in
private theorem pr_route_steps_sat_l (h : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (closed : Ra_closed_d A C)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (k P F : Term n)
    (tr : ∀ U, M.mem U (P.eval ρ).val → M.TransitiveSet U) :
    Formula.satisfies ρ (pr_route_steps_m k P F) ↔ Ra_route_steps_d A (k.eval ρ).val (P.eval ρ).val (F.eval ρ).val := by
  have arc (η : Env (smdl_structure_l I (R := R) hs.1.2.1) (n+4)) (F i j U V : Term (n+4)) :
      Formula.satisfies η (pr_base_m (ra_arc_m F i j U V)) ↔
        Ra_arc_d (F.eval η).val (i.eval η).val (j.eval η).val (U.eval η).val (V.eval η).val :=
    (pr_base_sat_l I h hs hc η _ (ra_arc_delta_l ..)).trans
      (by simpa only [pr_eval_l] using ra_arc_sat_l h (pr_env_l I (hs := hs) η) F i j U V)
  simp only [pr_route_steps_m, pr_all_sat_l I h hs, Formula.satisfies_imp_iff, arc, Definitional.Term.eval_weaken]
  constructor
  · intro e i hi j hj hs' U hu V hv ei ej
    have uC := hc (P.eval ρ).val (P.eval ρ).property U hu
    have vC := hc (P.eval ρ).val (P.eval ρ).property V hv
    let i' : {x // M.mem x C} := ⟨i, hc (k.eval ρ).val (k.eval ρ).property i hi⟩
    let j' : {x // M.mem x C} := ⟨j, hc (k.eval ρ).val (k.eval ρ).property j hj⟩
    let η := (((ρ.push i').push j').push ⟨U, uC⟩).push ⟨V, vC⟩
    exact (pr_micro_sat_l I h hs hc closed η (.bound 1) .newest (tr U hu)).mp
      (e i' hi j' hj ⟨U, uC⟩ hu ⟨V, vC⟩ hv ⟨hs', ei, ej⟩)
  · intro e i hi j hj U hu V hv edge
    have hs' := (e i.val hi j.val hj edge.1 U.val hu V.val hv edge.2.1 edge.2.2)
    exact (pr_micro_sat_l I h hs hc closed ((((ρ.push i).push j).push U).push V) (.bound 1) .newest (tr U.val hu)).mpr hs'

private noncomputable def pr_generated_m {n} (x t : Term n) : Formula 1 n :=
  .existsE (.existsE (.existsE (.conj
    (pr_base_m (ra_route_m x.weaken.weaken.weaken t.weaken.weaken.weaken (.bound 2) .newest (.bound 1)))
    (pr_route_steps_m (.bound 2) .newest (.bound 1)))))

@[simp] private theorem pr_generated_closed_l {n} (x t : Term n) (hx : x.freeSupport = []) (ht : t.freeSupport = []) :
    (pr_generated_m x t).FreeClosed := by
  simp -implicitDefEqProofs [pr_generated_m, Definitional.Formula.FreeClosed, hx, ht]

set_option backward.isDefEq.respectTransparency false in
private theorem pr_generated_sat_l (h : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (closed : Ra_closed_d A C)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (x t : Term n) :
    Formula.satisfies ρ (pr_generated_m x t) ↔ ∃ k F P, M.mem k C ∧ M.mem F C ∧ M.mem P C ∧
      Ra_route_d (x.eval ρ).val (t.eval ρ).val k P F ∧ Ra_route_steps_d A k P F := by
  have route (η : Env (smdl_structure_l I (R := R) hs.1.2.1) (n+3)) (x t k P F : Term (n+3)) :
      Formula.satisfies η (pr_base_m (ra_route_m x t k P F)) ↔
        Ra_route_d (x.eval η).val (t.eval η).val (k.eval η).val (P.eval η).val (F.eval η).val :=
    (pr_base_sat_l I h hs hc η _ (ra_route_delta_l ..)).trans
      (by simpa only [pr_eval_l] using ra_route_sat_l h (pr_env_l I (hs := hs) η) x t k P F)
  simp only [pr_generated_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, route, Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨k, F, P, hr, hsteps⟩
    exact ⟨k.val, F.val, P.val, k.property, F.property, P.property, hr,
      (pr_route_steps_sat_l I h hs hc closed (((ρ.push k).push F).push P) (.bound 2) .newest (.bound 1) hr.2.2.1).mp hsteps⟩
  · rintro ⟨k, F, P, hk, hF, hP, hr, hsteps⟩
    exact ⟨⟨k, hk⟩, ⟨F, hF⟩, ⟨P, hP⟩, hr,
      (pr_route_steps_sat_l I h hs hc closed (((ρ.push ⟨k, hk⟩).push ⟨F, hF⟩).push ⟨P, hP⟩)
        (.bound 2) .newest (.bound 1) hr.2.2.1).mpr hsteps⟩

private theorem ra_generated_sound_l (Z : M.Models ZF) {ω A X Y t k P F : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (hy : Ja_step_d A X Y)
    (hr : Ra_route_d X t k P F) (hs : Ra_route_steps_d A k P F) : M.mem t Y := by
  obtain_dep ⟨Q, G, hg, zero, succ, _, _, union⟩ := ja_step_finite_l Z hw tx hy
  obtain_dep ⟨e, _, he, hX⟩ := hr.2.2.2.1
  obtain_dep ⟨i, _, U, _, hU, htU⟩ := hr.2.2.2.2
  exact (union t).mpr ⟨i, U, ra_finite_agree_l Z hw hr.1 hr.2.1 ⟨e, he, hX⟩ hs hg zero succ i U hU, htU⟩

private theorem ra_generated_in_l (Z : M.Models ZF) {ω A X Y t : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (hy : Ja_step_d A X Y) (ht : M.mem t Y) :
    ∃ k F P, M.mem k Y ∧ M.mem F Y ∧ M.mem P Y ∧ Ra_route_d X t k P F ∧ Ra_route_steps_d A k P F := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨Q, G, hg, zero, succ, inside, loc, union⟩ := ja_step_finite_l Z hw tx hy
  obtain_dep ⟨i, U, hU, htU⟩ := (union t).mp ht
  have iω := hg.input_mem_of_pairMember hU
  obtain_dep ⟨k, hk, hkω⟩ := hw.1.2 i iω
  obtain_dep ⟨hkY, F, hFY, hf⟩ := loc k hkω
  obtain_dep ⟨P, hPY, hp⟩ := (ja_step_spec_l K hy).1.1.exists_l h .range hFY hFY hFY
  have fn := (fn0_of_function_l h (hf.isSetFunctionFromTo hg ((hw.isOrdinal h).transitive k hkω))).retarget_l
    (fun j V hv => (hp V).mpr ⟨j, hv⟩)
  obtain_dep ⟨ω', hw', nat⟩ := KPi.exists_omega_l K
  have e := h.1.eq_of_same_members ω ω' (fun t => ⟨hw.2 ω' hw'.1 t, hw'.2 ω hw.1 t⟩)
  obtain_dep ⟨z, hz, _⟩ := hw.1.1
  have zk : M.mem z k := by
    rcases KP.ordinal_trichotomy_l h (Structure.IsOrdinal.of_no_members hz) ((hw.isOrdinal h).mem iω) with eq | hi | hi
    · exact eq ▸ hk.predecessor_mem
    · exact (hk z).mpr (Or.inl hi)
    · exact (hz i hi).elim
  have hiF := (hf.2 i U).mpr ⟨hk.predecessor_mem, hU⟩
  refine ⟨k, F, P, hkY, hFY, hPY, ⟨(nat k).mp (e ▸ hkω), fn, fun V hV => ?_,
    ⟨z, zk, hz, (hf.2 z X).mpr ⟨zk, zero z hz⟩⟩, i, hk.predecessor_mem, U, (hp U).mpr ⟨i, hiF⟩, hiF, htU⟩,
    fun i _ j _ hs U _ V _ ei ej => succ i j U V hs ((hf.2 i U).mp ei).2 ((hf.2 j V).mp ej).2⟩
  obtain ⟨j, hj⟩ := (hp V).mp hV
  exact (inside j V ((hf.2 j V).mp hj).2).2

private noncomputable def pr_successor_m : Formula 1 0 :=
  .existsE (.conj (pr_level_m .newest) (.forallE (pr_generated_m (.bound 1) .newest)))

set_option backward.isDefEq.respectTransparency false in
private theorem pr_successor_sat_l (Z : M.Models ZF) {ω c C A R : M.Domain} (hw : M.IsOmega ω)
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (closed : Ra_closed_d A C)
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 0) : Formula.satisfies ρ pr_successor_m ↔
      ∃ X, Ra_level_d A X ∧ Ja_step_d A X C := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  simp only [pr_successor_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_forall_iff,
    pr_level_sat_l I Z hs hc closed, pr_generated_sat_l I h hs hc closed]
  change (∃ x : {t // M.mem t C}, Ra_level_d A x.val ∧ ∀ t : {t // M.mem t C},
    ∃ k F P, M.mem k C ∧ M.mem F C ∧ M.mem P C ∧ Ra_route_d x.val t.val k P F ∧ Ra_route_steps_d A k P F) ↔ _
  constructor
  · rintro ⟨x, ⟨a, oa, hx⟩, paths⟩
    obtain ⟨Y, hy⟩ := ja_step_exists_l K A x.val
    have eq : C = Y := by
      apply h.1.eq_of_same_members; intro t
      refine ⟨fun ht => ?_, ja_step_le_l K (hc x.val x.property) x.property closed hy t⟩
      obtain_dep ⟨k, F, P, _, _, _, hr, hsteps⟩ := paths ⟨t, ht⟩
      balance [ra_generated_sound_l, ja_value_trans_l]
    exact ⟨x.val, ⟨a, oa, hx⟩, eq.symm ▸ hy⟩
  · rintro ⟨x, ⟨a, oa, hx⟩, hy⟩
    exact ⟨⟨x, (ja_step_spec_l K hy).2.2⟩, ⟨a, oa, hx⟩, fun t =>
      ra_generated_in_l Z hw (ja_value_trans_l K hx) hy t.property⟩

/-- 后继 Jensen 层的初等逆像由某一层作同一个宏后继取得。 -/
theorem spred_successor_condensation_l (Z : M.Models ZF) {ω A B C D a b j : M.Domain}
    (hw : M.IsOmega ω) (hc : M.TransitiveSet C) (ob : M.IsOrdinal b) (hb : M.SuccessorOf a b)
    (hd : Ja_value_d B a D) (ed : Spred_emb_d I ω C A D B j) :
    ∃ s i, M.IsOrdinal s ∧ M.SuccessorOf s i ∧ Ja_value_d A s C := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have td := ja_value_trans_l K hd
  obtain ⟨U, hu⟩ := ja_value_exists_l K B b
  have target := ja_successor_l K ob hb hu hd
  have cd := (ja_step_spec_l K target).1
  have cc := spred_rud_closed_l I Z hw ed hc td cd
  obtain_dep ⟨c, R, d, S, hs, ht, hj⟩ := ed
  obtain ⟨x, hx⟩ := hs.1.2.1
  obtain ⟨y, hy⟩ := ht.1.2.1
  let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 0 := ⟨Fin.elim0, fun _ => ⟨x, hx⟩⟩
  let η : Env (smdl_structure_l I (R := S) ht.1.2.1) 0 := ⟨Fin.elim0, fun _ => ⟨y, hy⟩⟩
  have eq := smap_source_l I Z hw hs.1 ht.1 hj pr_successor_m
    (show pr_successor_m.FreeClosed from ⟨pr_level_closed_l _ rfl, pr_generated_closed_l _ _ rfl rfl⟩)
    ρ η (fun i => i.elim0)
  have top := (pr_successor_sat_l I Z hw ht td cd η).mpr ⟨U, ⟨b, ob, hu⟩, target⟩
  obtain_dep ⟨V, ⟨i, oi, hv⟩, step⟩ := (pr_successor_sat_l I Z hw hs hc cc ρ).mp (eq.mpr top)
  obtain_dep ⟨s, os, hsi⟩ := KP.ordinal_successor_l h oi
  obtain ⟨W, hW⟩ := ja_value_exists_l K A s
  have e := ja_step_unique_l K (ja_successor_l K oi hsi hv hW) step
  exact ⟨s, i, os, hsi, e ▸ hW⟩

/-- 带谓词弱凝聚的完整初等版本。 -/
theorem spred_condensation_l (Z : M.Models ZF) {ω A B C D a j : M.Domain}
    (hw : M.IsOmega ω) (hc : M.TransitiveSet C) (oa : M.IsOrdinal a)
    (hd : Ja_value_d B a D) (ed : Spred_emb_d I ω C A D B j) : Ra_level_d A C := by
  balance [spred_sigma1_condensation_l, spred_s1_of_emb_l]

end YesMetaZFC.SetTheory.InnerModel
