import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistorySubsets

/-! # 单测度后继的成员逆像迹

目标集合的原像元素都落在其超幂代表函数的值域之并内。原层在这个集合上
读取实际测度纤维并作分离，因此无需把目标集合假定为某个序数的子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_succ_d.member_trace_l (Z : M.Models ZF) {D X U b Y V j A : M.Domain}
    (stage : Dj_stage_d D X U) (next : Dj_succ_d D X U b Y V j) (hA : M.mem A Y) :
    ∃ B, M.mem B X ∧ ∀ x, M.mem x B ↔ ∃ y, Rd_entry_d x y j ∧ M.mem y A := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨α, oa, lev⟩ := stage.level
  have tx := ja_value_trans_l K lev
  have cl := (ja_value_closed_l K oa lev).1
  obtain_dep ⟨R, G, c, p, C, T, F, raw, iso, _, _, _, read⟩ := next
  have hG := raw.2.2.1
  have h := (rp_model0_iff_l k).mp raw.2.2.2
  obtain_dep ⟨a, ha, aA⟩ := iso.onto A hA
  obtain_dep ⟨f, fa⟩ := (h.map.range a).mp ha
  have fX := ((hG f).mp (h.map.projection.input_mem_of_pairMember fa)).1
  obtain_dep ⟨S, hS, ran⟩ := cl.exists_l k .range fX fX fX
  obtain_dep ⟨E, hE, un⟩ := cl.exists_l k .union hS hS hS
  obtain_dep ⟨B, hB, trace⟩ := dj_collapsed_trace_l Z oa lev stage.index hE stage.ultra raw.2.1 hG h iso fa aA
  refine ⟨B, hB, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain_dep ⟨xE, J, y, cx, Jy, hy⟩ := (trace x).mp hx
    exact ⟨y, (read x y).mpr ⟨tx E hE x xE, J, cx, Jy⟩, hy⟩
  · rintro ⟨y, xy, hy⟩
    obtain_dep ⟨xX, J, cx, Jy⟩ := (read x y).mp xy
    have hJ := (iso.function.bound_l Jy).1
    have yY := (iso.function.bound_l Jy).2
    have edge := (iso.member J hJ a ha y yY A hA Jy aA).mpr hy
    obtain_dep ⟨P, hP, val⟩ := (dj_const_member_l Z raw.2.1 stage.ultra.base h xX cx fa).mp edge
    obtain_dep ⟨i, hi⟩ := stage.ultra.proper P hP
    obtain_dep ⟨w, iw, xw⟩ := val i hi
    exact (trace x).mpr ⟨(un x).mpr ⟨w, (ran w).mpr ⟨i, iw⟩, xw⟩, J, y, cx, Jy, hy⟩

variable (hE : Extensional M) in
private set_predicate Dj_trace_row_d / dj_trace_row_m (Q G K V j) in M using hE :=
  ⟪∀ i a A U c R b B W d S f, It_map_d(G,i,j,f) → Dj_at_d(Q,K,V,i,a,A,U,c,R) →
    Dj_at_d(Q,K,V,j,b,B,W,d,S) → ∀ C ∈ B, ∃ T ∈ A,
      ∀ x, x ∈ T ↔ ∃ y ∈ C, rd_entry0_sat_l(x,y,f)⟫

/-- 任意长迭代的成员逆像在源层内成集。极限在包含原阶段的同一条腿上读回目标集合。 -/
theorem Dj_history_d.member_trace_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a A N c R b B W d S f C : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S) (hC : M.mem C B) :
    ∃ T, M.mem T A ∧ ∀ x, M.mem x T ↔ ∃ y, M.mem y C ∧ Rd_entry_d x y f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ρ : Env M 5 := ⟨fun t => [Q,G,K,V,α].get t, fun _ => α⟩
  let φ : UnarySchema 5 := ⟨closedₛ (.imp (.mem .newest (.bound 5))
    (dj_trace_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest))⟩
  have sat j : φ.denote ρ j ↔ (M.mem j α → Dj_trace_row_d Q G K V j) := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, dj_trace_row_sat_l Z.1]
    rfl
  have oα := h.diagram.order.ordinal
  apply (sat j).mp (ZF.mem_ind_l M Z I φ ρ ?_ j) ((h.index_domain j).mpr ⟨b, sj.1⟩)
    i a A N c R b B W d S f ij si sj C hC
  intro j ih
  apply (sat j).mpr
  intro hj i a A N c R b B W d S f ij si sj C hC
  have hi := (h.diagram.order.bound i j (h.diagram.map_bound_l ij)).1
  rcases h.diagram.order.forward i j (h.diagram.map_bound_l ij) with rfl | lt
  · have cd := h.diagram.model_function.2 i c d si.2.2.1 sj.2.2.1
    subst d
    have ab := (smdl_unique_l I ((smdl0_iff_l k).mp si.2.2.2) ((smdl0_iff_l k).mp sj.2.2.2)).1
    have cA : M.mem C A := ab.symm ▸ hC
    obtain_dep ⟨_, _, level⟩ := (h.stages i a A N c R si).1.level
    refine ⟨C, cA, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      obtain_dep ⟨y, _, xy⟩ := (h.arrow_function_l ij si sj).2.2 x (ja_value_trans_l (ZF.models_kpi_l Z) level C cA x hx)
      exact ⟨y, h.diagram.identity i f ij x y xy ▸ hx, xy⟩
    · rintro ⟨y, hy, xy⟩
      exact (h.diagram.identity i f ij x y xy).symm ▸ hy
  · have finish {t e E P u H g : M.Domain} (ht : M.mem t j) (st : Dj_at_d Q K V t e E P u H)
        (it : i = t ∨ M.mem i t) (tj : It_map_d G t j g) {C₀ : M.Domain} (cE : M.mem C₀ E)
        (eq : ∀ x, M.mem x C₀ ↔ ∃ y, M.mem y C ∧ Rd_entry_d x y g) :
        ∃ T, M.mem T A ∧ ∀ x, M.mem x T ↔ ∃ y, M.mem y C ∧ Rd_entry_d x y f := by
      obtain_dep ⟨v, iv⟩ := h.map_l hi (oα.transitive j hj t ht) it
      obtain_dep ⟨T, hT, read⟩ := (sat t).mp (ih t ht) (oα.transitive j hj t ht)
        i a A N c R e E P u H v iv si st C₀ cE
      refine ⟨T, hT, fun x => (read x).trans ⟨?_, ?_⟩⟩
      · rintro ⟨y, hy, xy⟩
        obtain_dep ⟨z, hz, yz⟩ := (eq y).mp hy
        exact ⟨z, hz, h.diagram.comp i t j v g f iv tj ij x y z xy yz⟩
      · rintro ⟨z, hz, xz⟩
        obtain_dep ⟨y, hy, xy⟩ := (h.arrow_function_l iv si st).2.2 x ((h.arrow_function_l ij si sj).input_mem_of_pairMember xz)
        obtain_dep ⟨z', hz', yz⟩ := (h.arrow_function_l tj st sj).2.2 y hy
        have e := (h.arrow_function_l ij si sj).1.2 x z' z (h.diagram.comp i t j v g f iv tj ij x y z' xy yz) xz
        exact ⟨y, (eq y).mpr ⟨z', e.symm ▸ hz, yz⟩, xy⟩
    rcases (oα.mem hj).classify Z.1 with zero | ⟨t, _, suc⟩ | lim
    · exact (zero i lt).elim
    · obtain_dep ⟨e, E, P, u, H, st⟩ := h.at_l (oα.transitive j hj t suc.predecessor_mem)
      obtain_dep ⟨g, tj, next⟩ := h.successor t j e E P u H b B W d S suc st sj
      obtain_dep ⟨C₀, cE, eq⟩ := next.member_trace_l Z (h.stages t e E P u H st).1 hC
      have it := ((suc i).mp lt).elim Or.inr (fun eq => .inl (Z.1.eq_of_same_members i t eq))
      exact finish suc.predecessor_mem st it tj cE (fun x => (eq x).trans (exists_congr (fun _ => and_comm)))
    · obtain_dep ⟨_, q, _, _, _, P, pref, access, _, legs⟩ := h.limit_access_l Z hj lim sj
      obtain_dep ⟨_, T, src⟩ := h.stages i a A N c R si
      let start : Dj_lim_node_m I q P := ⟨i, c, A, T, R, f,
        (pref.2.2.1.2 i c).mpr ⟨lt, si.2.2.1⟩, (legs i f).mpr ⟨lt, ij⟩, src.2⟩
      obtain_dep ⟨t, v, C₀, iv, _, _, ca⟩ := access.lift start C hC
      have ⟨ht, tj⟩ := (legs t.index t.map).mp t.map_in
      have iv' := ((pref.map_l k h.diagram.map_domain).mp iv).2.2
      have it := h.diagram.order.forward i t.index (h.diagram.map_bound_l iv')
      obtain_dep ⟨e, E, _, st, stage, _⟩ := h.measured_l ((pref.2.2.1.2 _ _).mp t.code_in).2 t.stage.1
      obtain_dep ⟨_, _, level⟩ := stage.level
      have tr := ja_value_trans_l (ZF.models_kpi_l Z) level
      have fn := h.arrow_function_l tj st sj
      refine finish ht st it tj (fn.input_mem_of_pairMember ca) (fun x => ⟨?_, ?_⟩)
      · intro hx
        obtain_dep ⟨y, _, xy⟩ := fn.2.2 x (tr C₀ (fn.input_mem_of_pairMember ca) x hx)
        exact ⟨y, (h.mem_iff_l tj xy ca).mp hx, xy⟩
      · exact fun ⟨_, hy, xy⟩ => (h.mem_iff_l tj xy ca).mpr hy

/-- 若目标集合的成员沿整条迭代逐点固定，则目标集合本身已经属于源层。 -/
theorem Dj_history_d.of_fixed_members_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a A N c R b B W d S f C : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S) (hC : M.mem C B)
    (fixed : ∀ x, M.mem x C → Rd_entry_d x x f) : M.mem C A := by
  obtain_dep ⟨T, hT, trace⟩ := h.member_trace_l Z ij si sj hC
  obtain_dep ⟨_, P, src⟩ := h.stages i a A N c R si
  obtain_dep ⟨_, H, dst⟩ := h.stages j b B W d S sj
  have map := (h.elementary_l Z).arrows i j f c A P R d B H S ij si.2.2.1 sj.2.2.1 src.2 dst.2
  have eq := Z.1.eq_of_same_members C T (fun x => ⟨fun hx => (trace x).mpr ⟨x, hx, fixed x hx⟩, fun hx => by
    obtain_dep ⟨y, hy, xy⟩ := (trace x).mp hx
    exact map.inject.2 x y y xy (fixed y hy) ▸ hy⟩)
  exact eq.symm ▸ hT

/-- 原层中由临界点以下的序数枚举的集合，一旦元素逐点固定，集合也逐点固定。 -/
theorem Dj_history_d.fixed_enumerated_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a A N c R b B W d S f r C g : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S)
    (ra : M.mem r a) (hC : M.mem C A) (hg : M.mem g A) (fn : Fn0_d r C g)
    (ran : Rd_fun_d .range g g g C) (fixed : ∀ x, M.mem x C → Rd_entry_d x x f) : Rd_entry_d C C f := by
  let k := ZF.modelsKP Z
  have rr := h.fixed_l Z ij si.1 ra
  have arrow := h.arrow_function_l ij si sj
  obtain_dep ⟨C', _, cc⟩ := arrow.2.2 C hC
  obtain_dep ⟨g', _, gg⟩ := arrow.2.2 g hg
  let env (x y z : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => z)), fun _ => z⟩
  let φ : Formula 1 3 := (fn0_m (.bound 0) (.bound 1) (.bound 2)).conj
    (rd_graph_m .range (.bound 2) (.bound 2) (.bound 2) (.bound 1))
  have sat x y z : Formula.satisfies (env x y z) φ ↔ Fn0_d x y z ∧ Rd_fun_d .range z z z y := by
    simp only [φ, Formula.satisfies_conj_iff, fn0_sat_l k.1, rd_graph_sat_l k]
    rfl
  have delta : φ.IsDelta0 := .conj (fn0_delta_l ..) (rd_graph_delta_l ..)
  have closed : φ.FreeClosed := ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl, rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl⟩
  obtain ⟨out, onto⟩ := (sat r C' g').mp ((h.delta_l Z ij si sj delta closed (env r C g) (env r C' g')
    (Fin.cases rr (Fin.cases cc (fun _ => gg)))).mp ((sat r C g).mpr ⟨fn, ran⟩))
  have run x y (xr : M.mem x r) (yc : M.mem y C) : Rd_entry_d x y g ↔ Rd_entry_d x y g' := by
    have p := rd_entry0_m_freeClosed (.bound 0 : Term 3) (.bound 1) (.bound 2) rfl rfl rfl
    exact (rd_entry0_sat_l k.1 (env x y g) (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((h.delta_l Z ij si sj (rd_entry0_delta_l ..) p (env x y g) (env x y g')
        (Fin.cases (h.fixed_l Z ij si.1 ((h.stages i a A N c R si).1.ordinal.transitive r ra x xr))
          (Fin.cases (fixed y yc) (fun _ => gg)))).trans
        (rd_entry0_sat_l k.1 (env x y g') (.bound 0) (.bound 1) (.bound 2)))
  have eq := Z.1.eq_of_same_members C' C (fun x => ⟨fun hx => by
    obtain_dep ⟨i, ix⟩ := (onto x).mp hx
    have ir := (out.bound_l ix).1
    obtain_dep ⟨y, hy, iy⟩ := fn.2.1 i ir
    have iy' := (run i y ir hy).mp iy
    exact out.2.2 i ir y (out.bound_l iy').2 x (out.bound_l ix).2 iy' ix ▸ hy,
    fun hx => by
      obtain_dep ⟨i, ix⟩ := (ran x).mp hx
      exact (onto x).mpr ⟨i, (run i x (fn.bound_l ix).1 hx).mp ix⟩⟩)
  exact eq ▸ cc

end YesMetaZFC.SetTheory.InnerModel
