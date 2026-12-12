import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryElementarity

/-! # 单测度迭代的临界点

后继箭头固定源临界点以下的序数，复合保留这项性质。极限处把像的任意
成员拉到共同阶段，在所有投影上同时对被搬运的序数作成员归纳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_history_d.at_index_l {k : M.Models KP} {D X U α L Q G K V i a : M.Domain}
    (h : Dj_history_d k D X U α L Q G K V) (ia : Rd_entry_d i a K) :
    ∃ Y W c R, Dj_at_d Q K V i a Y W c R := by
  obtain_dep ⟨b, Y, W, c, R, s⟩ := h.at_l ((h.index_domain i).mpr ⟨a, ia⟩)
  exact ⟨Y, W, c, R, h.index_function.2 i b a s.1 ia ▸ s⟩

/-- 阶段图的原子关系同时编码了成员和谓词。这里读取真正的成员关系。 -/
theorem Dj_history_d.mem_iff_l {k : M.Models KP} {D X U α L Q G K V i j f x y u v : M.Domain}
    (h : Dj_history_d k D X U α L Q G K V) (ij : It_map_d G i j f)
    (xu : Rd_entry_d x u f) (yv : Rd_entry_d y v f) : M.mem x y ↔ M.mem u v := by
  let I := kp_pair_l k
  have ⟨hi, hj⟩ := h.diagram.order.bound i j (h.diagram.map_bound_l ij)
  obtain_dep ⟨c, X, R, ic, sx⟩ := h.diagram.model_l hi
  obtain_dep ⟨d, Y, S, jd, sy⟩ := h.diagram.model_l hj
  obtain_dep ⟨_, _, _, _, _, src⟩ := h.measured_l ic sx
  obtain_dep ⟨_, _, _, _, _, dst⟩ := h.measured_l jd sy
  have rel := h.diagram.relation i j f c X R d Y S ij ic jd sx sy
  have eq : x = y ↔ u = v :=
    ⟨fun e => rel.1.1.1.2 x u v xu (e.symm ▸ yv), fun e => rel.1.2 x y u xu (e.symm ▸ yv)⟩
  have source := (spred_read_l I k src.2 x y).2.trans
    ((and_iff_right (rel.1.1.input_mem_of_pairMember xu)).trans (and_iff_right (rel.1.1.input_mem_of_pairMember yv)))
  have target := (spred_read_l I k dst.2 u v).2.trans
    ((and_iff_right (rel.1.1.output_mem_of_pairMember xu)).trans (and_iff_right (rel.1.1.output_mem_of_pairMember yv)))
  exact source.symm.trans ((and_congr (rel.2 x y u v xu yv) (not_congr eq)).trans target)

private set_predicate Dj_legs_fixed_d / dj_legs_fixed_m (K P x) in M :=
  ⟪∀ i a f, rd_entry0_sat_l(i, a, K) → rd_entry0_sat_l(i, f, P) → x ∈ a → rd_entry0_sat_l(x, x, f)⟫

private set_predicate Dj_row_fixed_d / dj_row_fixed_m (G K j) in M :=
  ⟪∀ i a f, rd_entry0_sat_l(i, a, K) → It_map_d(G, i, j, f) → ∀ x ∈ a, rd_entry0_sat_l(x, x, f)⟫

private theorem dj_lim_fixed_l (Z : M.Models ZF) {D X U α L Q G K V Y W P : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (access : Dj_lim_access_d (kp_pair_l (ZF.modelsKP Z)) Q G P Y W) (tr : M.TransitiveSet Y)
    (fixed : ∀ j, M.mem j α → Dj_row_fixed_d G K j) : ∀ x, Dj_legs_fixed_d K P x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let φ : UnarySchema 2 := {code := closedₛ dj_legs_fixed_m (.bound 1) (.bound 2) .newest}
  let ρ : Env M 2 := ⟨fun i => [K, P].get i, fun _ => α⟩
  have read x : φ.denote ρ x ↔ Dj_legs_fixed_d K P x := by
    simp only [φ, schema_eval, dj_legs_fixed_sat_l Z.1]; rfl
  suffices step : ∀ x, (∀ y, M.mem y x → φ.denote ρ y) → φ.denote ρ x by
    exact fun x => (read x).mp (ZF.mem_ind_l M Z I φ ρ step x)
  intro x ih
  apply (read x).mpr
  intro i a f ia fi hx
  obtain_dep ⟨c, T, R, ic, sm⟩ := h.diagram.model_l ((h.index_domain i).mpr ⟨a, ia⟩)
  obtain_dep ⟨a', N, A, si, st, src⟩ := h.measured_l ic sm
  have ea := h.index_function.2 i a' a si.1 ia
  subst a'
  obtain_dep ⟨_, _, ht⟩ := st.level
  have tt := ja_value_trans_l (ZF.models_kpi_l Z) ht
  let s : Dj_lim_node_m I Q P := ⟨i, c, T, A, R, f, ic, fi, src.2⟩
  have fn := (access.inject s).1
  obtain_dep ⟨w, hw, xw⟩ := fn.2.2 x (tt a st.index x hx)
  suffices eq : w = x by exact eq ▸ xw
  apply Z.1.eq_of_same_members
  intro y
  constructor
  · intro hy
    obtain_dep ⟨t, g, z, ig, inj, comp, zy⟩ := access.lift s y (tr w hw y hy)
    have htg := (h.diagram.order.bound i t.index (h.diagram.map_bound_l ig)).2
    have xx := fixed t.index htg i a g ia ig x hx
    have fn' := (access.inject t).1
    obtain_dep ⟨v, _, xv⟩ := fn'.2.2 x (inj.1.output_mem_of_pairMember xx)
    have ev := fn.1.2 x v w (comp x x v xx xv) xw
    have xw' : Rd_entry_d x w t.map := ev ▸ xv
    have zx := ((access.atoms t z x y w zy xw').1).mpr hy
    obtain_dep ⟨b, _, _, sj, st', _⟩ := h.measured_l t.code_in t.stage.1
    have ab := h.critical i t.index g a b ig ia sj.1
    have xb := (h.mem_iff_l ig xx ab).mp hx
    have zz := (read z).mp (ih z zx) t.index b t.map sj.1 t.map_in (st'.ordinal.transitive x xb z zx)
    exact (fn'.1.2 z y z zy zz).symm ▸ zx
  · intro hy
    have yy := (read y).mp (ih y hy) i a f ia fi (st.ordinal.transitive x hx y hy)
    exact ((access.atoms s y x y w yy xw).1).mp hy

/-- 所有过渡箭头逐点固定源临界点以下的序数。 -/
theorem Dj_history_d.fixed_l (Z : M.Models ZF) {D X U α L Q G K V i j a f x : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (ij : It_map_d G i j f) (ia : Rd_entry_d i a K) (hx : M.mem x a) : Rd_entry_d x x f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have oα := h.diagram.order.ordinal
  let φ : UnarySchema 3 := {code := closedₛ .imp (.mem .newest (.bound 3)) (dj_row_fixed_m (.bound 1) (.bound 2) .newest)}
  let ρ : Env M 3 := ⟨fun i => [G, K, α].get i, fun _ => α⟩
  have read j : φ.denote ρ j ↔ (M.mem j α → Dj_row_fixed_d G K j) := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, dj_row_fixed_sat_l Z.1]; rfl
  have step j (ih : ∀ i, M.mem i j → φ.denote ρ i) : φ.denote ρ j := by
    apply (read j).mpr
    intro hj i a f ia ij x hx
    rcases h.diagram.order.forward i j (h.diagram.map_bound_l ij) with rfl | lt
    · obtain_dep ⟨Y, W, c, R, s⟩ := h.at_index_l ia
      have sm := (smdl0_iff_l k).mp s.2.2.2
      obtain_dep ⟨st, _, _⟩ := h.stages i a Y W c R s
      obtain_dep ⟨_, _, ht⟩ := st.level
      have tr := ja_value_trans_l (ZF.models_kpi_l Z) ht
      have fn := (h.diagram.relation i i f c Y R c Y R ij s.2.2.1 s.2.2.1 sm sm).1.1
      obtain_dep ⟨y, _, xy⟩ := fn.2.2 x (tr a st.index x hx)
      exact (h.diagram.identity i f ij x y xy).symm ▸ xy
    · obtain_dep ⟨b, Y, W, d, S, sj⟩ := h.at_l hj
      rcases (oα.mem hj).classify Z.1 with zero | ⟨l, _, jl⟩ | lim
      · exact (zero i lt).elim
      · have hl := oα.transitive j hj l jl.predecessor_mem
        obtain_dep ⟨g, ig⟩ := h.map_l (oα.transitive j hj i lt) hl
          (((jl i).mp lt).elim Or.inr (fun eq => .inl (Z.1.eq_of_same_members i l eq)))
        obtain_dep ⟨a', T, N, c, R, sl⟩ := h.at_l hl
        obtain_dep ⟨e, ej, next⟩ := h.successor l j a' T N c R b Y W d S jl sl sj
        have xx := (read l).mp (ih l jl.predecessor_mem) hl i a g ia ig x hx
        have ab := h.critical i l g a a' ig ia sl.1
        have hx' := (h.mem_iff_l ig xx ab).mp hx
        have last := (dj_succ_stage_l Z (h.stages l a' T N c R sl).1 next).2.2.1 x hx'
        exact h.diagram.comp i l j g e f ig ej ij x x x xx last
      · obtain_dep ⟨l, q, g, a', u, P, pref, access, _, legs⟩ := h.limit_access_l Z hj lim sj
        have old := h.prefix_l lim.1 (oα.transitive j hj) pref
        obtain_dep ⟨st, _, _⟩ := h.stages j b Y W d S sj
        obtain_dep ⟨_, _, ht⟩ := st.level
        have tt := ja_value_trans_l (ZF.models_kpi_l Z) ht
        have earlier t (ht : M.mem t j) : Dj_row_fixed_d g a' t := by
          intro i b f ib fi x hx
          exact (read t).mp (ih t ht) (oα.transitive j hj t ht) i b f
            ((pref.2.2.2.2.1.2 i b).mp ib).2 ((pref.map_l k h.diagram.map_domain).mp fi).2.2 x hx
        exact dj_lim_fixed_l Z old access tt earlier x i a f
          ((pref.2.2.2.2.1.2 i a).mpr ⟨lt, ia⟩) ((legs i f).mpr ⟨lt, ij⟩) hx
  exact (read j).mp (ZF.mem_ind_l M Z I φ ρ step j)
    (h.diagram.order.bound i j (h.diagram.map_bound_l ij)).2 i a f ia ij x hx

theorem dj_successor_le_l (k : M.Models KP) {i l j : M.Domain}
    (oi : M.IsOrdinal i) (oj : M.IsOrdinal j) (sl : M.SuccessorOf l i) (ij : M.mem i j) :
    l = j ∨ M.mem l j := by
  rcases KP.ordinal_trichotomy_l k (KP.successor_isOrdinal k oi sl) oj with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · rcases (sl j).mp gt with ji | eq
    · exact (KP.mem_irrefl_d k i (oi.transitive j ji i ij)).elim
    · exact (KP.mem_irrefl_d k i (k.1.eq_of_same_members j i eq ▸ ij)).elim

/-- 临界点列严格递增。源临界点在第一步后落到新临界点之下，此后固定。 -/
theorem Dj_history_d.index_lt_l (Z : M.Models ZF) {D X U α L Q G K V i j a b : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (ij : M.mem i j) (ia : Rd_entry_d i a K) (jb : Rd_entry_d j b K) : M.mem a b := by
  let k := ZF.modelsKP Z
  have hi := (h.index_domain i).mpr ⟨a, ia⟩
  have hj := (h.index_domain j).mpr ⟨b, jb⟩
  have oα := h.diagram.order.ordinal
  have oi := oα.mem hi
  obtain_dep ⟨l, _, sl⟩ := KP.ordinal_successor_l k oi
  have lj := dj_successor_le_l k oi (oα.mem hj) sl ij
  have hl := lj.elim (fun e => e.symm ▸ hj) (oα.transitive j hj l)
  obtain_dep ⟨T, N, c, R, si⟩ := h.at_index_l ia
  obtain_dep ⟨a', Y, W, d, S, sk⟩ := h.at_l hl
  obtain_dep ⟨f, _, next⟩ := h.successor i l a T N c R a' Y W d S sl si sk
  have ha := (dj_succ_stage_l Z (h.stages i a T N c R si).1 next).2.1
  obtain_dep ⟨g, gj⟩ := h.map_l hl hj lj
  exact (h.mem_iff_l gj (h.fixed_l Z gj sk.1 ha) (h.critical l j g a' b gj sk.1 jb)).mp ha

/-- 极限临界点是此前所有临界点的并。 -/
theorem Dj_history_d.index_limit_l (Z : M.Models ZF) {D X U α L Q G K V j b : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (lim : M.IsLimitOrdinal j) (jb : Rd_entry_d j b K) :
    ∀ x, M.mem x b ↔ ∃ i a, M.mem i j ∧ Rd_entry_d i a K ∧ M.mem x a := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have hj := (h.index_domain j).mpr ⟨b, jb⟩
  have sub := h.diagram.order.ordinal.transitive j hj
  obtain_dep ⟨Y, W, d, S, sj⟩ := h.at_index_l jb
  obtain_dep ⟨st, _, _⟩ := h.stages j b Y W d S sj
  obtain_dep ⟨_, _, ht⟩ := st.level
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) ht
  obtain_dep ⟨l, q, g, a, u, P, pref, access, _, legs⟩ := h.limit_access_l Z hj lim sj
  have old := h.prefix_l lim.1 sub pref
  obtain_dep ⟨i, hi⟩ := lim.2.1
  obtain_dep ⟨f, ij⟩ := h.map_l (sub i hi) hj (.inr hi)
  obtain_dep ⟨c, T, R, ic, sm⟩ := old.diagram.model_l hi
  obtain_dep ⟨_, _, A, _, _, src⟩ := old.measured_l ic sm
  let s : Dj_lim_node_m I q P := ⟨i, c, T, A, R, f, ic, (legs i f).mpr ⟨hi, ij⟩, src.2⟩
  intro x
  constructor
  · intro hx
    obtain_dep ⟨t, _, y, _, _, _, yx⟩ := access.lift s x (tr b st.index x hx)
    have ⟨ht, tj⟩ := (legs t.index t.map).mp t.map_in
    obtain_dep ⟨b', _, _, ti, _, _⟩ := old.measured_l t.code_in t.stage.1
    have tb := ((pref.2.2.2.2.1.2 t.index b').mp ti.1).2
    have ab := h.critical t.index j t.map b' b tj tb jb
    have ya := ((access.atoms t y b' x b yx ab).1).mpr hx
    have yy := h.fixed_l Z tj tb ya
    exact ⟨t.index, b', ht, tb, ((access.inject t).1.1.2 y x y yx yy).symm ▸ ya⟩
  · rintro ⟨i, a, hi, ia, hx⟩
    balance [st.ordinal.transitive, h.index_lt_l]

end YesMetaZFC.SetTheory.InnerModel
