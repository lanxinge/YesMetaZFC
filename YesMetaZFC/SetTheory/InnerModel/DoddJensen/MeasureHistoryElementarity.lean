import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryUnique
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryFormula

/-! # 从实际单测度历史恢复 Σ₁ 初等性

对固定有限片段在对象模型内分离反例，按箭头的终点取最早反例。后继用
规范超幂及图复合，极限只使用该片段在严格前缀中的保持性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_history_d.measured_l {k : M.Models KP} {D X U α L Q G K V i c Y R : M.Domain}
    (h : Dj_history_d k D X U α L Q G K V) (ic : Rd_entry_d i c Q) (sm : Smdl_d (kp_pair_l k) c Y R) :
    ∃ a W B, Dj_at_d Q K V i a Y W c R ∧ Dj_stage_d a Y W ∧ Dj_stage_model_d (kp_pair_l k) Y W c B R := by
  have hi := (h.diagram.model_domain i).mpr ⟨c, ic⟩
  obtain_dep ⟨a, ia⟩ := (h.index_domain i).mp hi
  obtain_dep ⟨W, iw⟩ := (h.measure_domain i).mp hi
  have s : Dj_at_d Q K V i a Y W c R := ⟨ia, iw, ic, (smdl0_iff_l k).mpr sm⟩
  obtain_dep ⟨st, B, m⟩ := h.stages i a Y W c R s
  exact ⟨a, W, B, s, st, m⟩

theorem Dj_history_d.arrow_function_l {k : M.Models KP}
    {D X U α L Q G K V i j a A N c R b B W d S f : M.Domain}
    (h : Dj_history_d k D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S) :
    M.IsSetFunctionFromTo (kp_pair_l k) f A B :=
  (h.diagram.relation i j f c A R d B S ij si.2.2.1 sj.2.2.1
    ((smdl0_iff_l k).mp si.2.2.2) ((smdl0_iff_l k).mp sj.2.2.2)).1.1

theorem Dj_limit_succ_d.access_l (Z : M.Models ZF)
    {D X U α L Q G K V b Y W P d B S : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (next : Dj_limit_succ_d α L Q G K b Y W P)
    (dst : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y W d B S) :
    B = W ∧ Dj_lim_access_d (kp_pair_l (ZF.modelsKP Z)) Q G P Y W := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨A, p, H, R, q, c, C, T, E, F, raw, iso, mark, proj, _, _⟩ := next
  have sub y (hy : M.mem y W) := ((mark y).mp hy).1
  have cut : Ra_cut_d W Y W := ⟨fun y hy => ⟨sub y hy, hy⟩, fun _ _ hy => hy⟩
  have sys := raw.1
  have lim := raw.2.1
  obtain_dep ⟨P', cone, proj'⟩ := dj_lim_cone_l Z h.diagram sys lim iso
  have eq := proj.unique_l k proj'
  subst P'
  exact ⟨ra_cut_unique_l Z.1 dst.1 cut, dj_lim_access_l Z h.diagram sys lim raw.2.2.2.2.1 iso mark cone
    (fun i c A R ic sm => by
      obtain_dep ⟨_, _, B, _, _, model⟩ := h.measured_l ic sm
      exact ⟨B, model.2⟩)⟩

/-- 从历史中的极限条目读出原前缀、实际投影和共同阶段运输。 -/
theorem Dj_history_d.limit_access_l (Z : M.Models ZF) {D X U α L Q G K V j b Y W d S : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (hj : M.mem j α)
    (lim : M.IsLimitOrdinal j) (sj : Dj_at_d Q K V j b Y W d S) :
    ∃ l q g a u P, Dj_prefix_d j L Q G K V l q g a u ∧
      Dj_lim_access_d (kp_pair_l (ZF.modelsKP Z)) q g P Y W ∧
      Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y W S ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i j ∧ It_map_d G i j f := by
  obtain_dep ⟨l, q, g, a, u, P, pref, next, legs⟩ := h.limit j b Y W d S lim sj
  obtain_dep ⟨_, B, dst⟩ := h.stages j b Y W d S sj
  have old := h.prefix_l lim.1 (h.diagram.order.ordinal.transitive j hj) pref
  obtain ⟨rfl, access⟩ := next.access_l Z old dst
  exact ⟨l, q, g, a, u, P, pref, access, dst.2, legs⟩

private theorem pr_map_comp_l (k : M.Models KP) {c X R d Y S e V T f g h : M.Domain}
    {sx : Smdl_d (kp_pair_l k) c X R} {sy : Smdl_d (kp_pair_l k) d Y S} {sv : Smdl_d (kp_pair_l k) e V T}
    (fn : M.IsSetFunctionFromTo (kp_pair_l k) f X Y) (comp : It_comp_d f g h)
    {n} {p : Formula 1 n} (hf : Pr_map_d (kp_pair_l k) sx sy f p) (hg : Pr_map_d (kp_pair_l k) sy sv g p) :
    Pr_map_d (kp_pair_l k) sx sv h p := by
  let I := kp_pair_l k
  intro ρ η rep
  have mid i : ∃ y, M.mem y Y ∧ Rd_entry_d (ρ.bound i).val y f ∧ Rd_entry_d y (η.bound i).val g := by
    obtain_dep ⟨y, xy, yz⟩ := (comp.2 _ _).mp (rep i)
    exact ⟨y, fn.output_mem_of_pairMember xy, xy, yz⟩
  obtain_dep ⟨y, hy⟩ := sy.2.1
  let σ : Env (smdl_structure_l I (R := S) sy.2.1) n :=
    ⟨fun i => ⟨Classical.choose (mid i), (Classical.choose_spec (mid i)).1⟩, fun _ => ⟨y, hy⟩⟩
  exact (hf ρ σ fun i => (Classical.choose_spec (mid i)).2.1).trans
    (hg σ η fun i => (Classical.choose_spec (mid i)).2.2)

private theorem Dj_history_d.fragment_l (Z : M.Models ZF) {D X U α L Q G K V : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (A : List (Σ n, Formula 1 n))
    (forms : ∀ a ∈ A, a.2.FreeClosed ∧ Pr_sigma1_d a.2)
    (read : ∀ a ∈ A, Dj_lim_support_read_d M a.2 A) :
    ∀ j, M.mem j α → ∀ a ∈ A, Dj_row_map_d (ZF.modelsKP Z) a.2 j Q G := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have oα := h.diagram.order.ordinal
  have forward j (hj : M.mem j α)
      (ih : ∀ l, M.mem l j → ∀ a ∈ A, Dj_row_map_d k a.2 l Q G) :
      ∀ a ∈ A, Dj_row_map_d k a.2 j Q G := by
    intro p hp i f c X R d Y S ij ic jd sx sy
    have ⟨cp, dp⟩ := forms p hp
    rcases h.diagram.order.forward i j (h.diagram.map_bound_l ij) with rfl | lt
    · have eq := h.diagram.model_function.2 i c d ic jd
      subst d
      obtain ⟨rfl, rfl⟩ := smdl_unique_l I sx sy
      exact fun ρ η rep => Formula.closed_env_l p.2 cp
        (funext fun t => Subtype.ext (h.diagram.identity i f ij _ _ (rep t)))
    · obtain_dep ⟨b, W, B, sj, _, dst⟩ := h.measured_l jd sy
      rcases (oα.mem hj).classify Z.1 with zero | ⟨l, _, jl⟩ | lim
      · exact (zero i lt).elim
      · have hl := oα.transitive j hj l jl.predecessor_mem
        have il := (dj_linear_order_read_l k h.diagram.order (fun i j hi hj => h.linear i hi j hj)).mpr
          ⟨oα.transitive j hj i lt, hl, ((jl i).mp lt).elim Or.inr (fun eq => .inl (Z.1.eq_of_same_members i l eq))⟩
        obtain_dep ⟨g, ig⟩ := h.diagram.map_l il
        obtain_dep ⟨t, T, R', lt', sm⟩ := h.diagram.model_l hl
        obtain_dep ⟨a, N, C, sl, stage, model⟩ := h.measured_l lt' sm
        obtain_dep ⟨e, ej, next⟩ := h.successor l j a T N t R' b Y W d S jl sl sj
        have last := dj_succ_arrow_l Z stage next model dst
        have first := ih l jl.predecessor_mem p hp i g c X R t T R' ig ic lt' sx sm
        have fn := (h.diagram.relation i l g c X R t T R' ig ic lt' sx sm).1.1
        exact pr_map_comp_l k fn (h.diagram.comp_graph_l ig ej ij) first (last.source p.2 cp dp)
      · obtain_dep ⟨l, q, g, a, u, P, pref, access, target, legs⟩ := h.limit_access_l Z hj lim sj
        have old := h.prefix_l lim.1 (oα.transitive j hj) pref
        have ic' := (pref.2.2.1.2 i c).mpr ⟨lt, ic⟩
        obtain_dep ⟨_, _, A', _, _, src⟩ := old.measured_l ic' sx
        let s : Dj_lim_node_m I q P := ⟨i, c, X, A', R, f, ic', (legs i f).mpr ⟨lt, ij⟩, src.2⟩
        have move (r : Σ n, Formula 1 n) (hr : r ∈ A) : Dj_lim_transport_d I q g P r.2 := by
          intro s t g edge
          have info := (pref.map_l k h.diagram.map_domain).mp edge
          exact ih t.index info.2.1 r hr s.index g s.code s.carrier s.rel t.code t.carrier t.rel info.2.2
            ((pref.2.2.1.2 _ _).mp s.code_in).2 ((pref.2.2.1.2 _ _).mp t.code_in).2 s.stage.1 t.stage.1
        exact read p hp k access target move s
  obtain_dep ⟨φ, sat⟩ := dj_row_fragment_schema_l k h.diagram A fun a ha => (forms a ha).1
  let ρ : Env M 2 := ⟨fun i => [Q, G].get i, fun _ => α⟩
  obtain_dep ⟨B, spec⟩ := ZF.separation_exists_d Z φ.neg ρ α
  have bad j : M.mem j B ↔ M.mem j α ∧ ¬ ∀ a ∈ A, Dj_row_map_d k a.2 j Q G := by
    rw [spec, UnarySchema.denote_neg, sat]
  intro j hj
  apply Classical.byContradiction
  intro failed
  obtain_dep ⟨l, hl, first⟩ := KP.mem_minimal_exists_d k ⟨j, (bad j).mpr ⟨hj, failed⟩⟩
  have ⟨hlα, error⟩ := (bad l).mp hl
  exact error (forward l hlα fun i hi => Classical.byContradiction fun err =>
    first i ((bad i).mpr ⟨oα.transitive l hlα i hi, err⟩) hi)

/-- 实际历史中的每条箭头，对于每个给定的闭 Σ₁ 公式都保持并反射真值。 -/
theorem Dj_history_d.formula_l (Z : M.Models ZF) {D X U α L Q G K V : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) {n} (p : Formula 1 n)
    (cp : p.FreeClosed) (dp : Pr_sigma1_d p) (j : M.Domain) (hj : M.mem j α) :
    Dj_row_map_d (ZF.modelsKP Z) p j Q G := by
  obtain_dep ⟨A, hA⟩ := dj_lim_sigma_support_l (M := M) dp cp
  let B := (⟨n, p⟩ : Σ n, Formula 1 n) :: A
  have forms a (ha : a ∈ B) : a.2.FreeClosed ∧ Pr_sigma1_d a.2 := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨cp, dp⟩
    · exact hA.form a ha
  have read a (ha : a ∈ B) : Dj_lim_support_read_d M a.2 B := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact fun k h dst tr => hA.read k h dst fun r hr => tr r (List.mem_cons_of_mem _ hr)
    · exact fun k h dst tr => hA.stable a ha k h dst fun r hr => tr r (List.mem_cons_of_mem _ hr)
  balance [h.fragment_l, List.mem_cons_self]

/-- 历史里的正确阶段与公式保持性共同给出带谓词 Σ₁ 阶段图。 -/
theorem Dj_history_d.elementary_l (Z : M.Models ZF) {D X U α L Q G K V : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) :
    Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K := by
  refine ⟨h.diagram, (fun i j hi hj => h.linear i hi j hj), h.index_function, h.index_domain, ?_, ?_, h.critical⟩
  · intro i c Y R ic sm
    obtain_dep ⟨a, W, B, s, st, model⟩ := h.measured_l ic sm
    exact ⟨a, W, B, s.1, st, model⟩
  · intro i j f c X A R d Y B S ij ic jd sx sy
    have hj := (h.diagram.order.bound i j (h.diagram.map_bound_l ij)).2
    exact ⟨(h.diagram.relation i j f c X R d Y S ij ic jd sx.1 sy.1).1, fun p cp dp =>
      h.formula_l Z p cp dp j hj i f c X R d Y S ij ic jd sx.1 sy.1⟩

end YesMetaZFC.SetTheory.InnerModel
