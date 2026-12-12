import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureFiniteSeed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteApplication
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalFubini

/-! # 规范迭代的有限支撑生成

后继元素由旧层代表函数在恒等种子处的值给出。把代表函数的旧支撑
追加一个临界点，逐点应用表就给出原层中的新代表。极限只搬运原有支撑。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
/-- 坍塌像的每个成员均可写成 j(g)(a)，其中 g 是源层中的实际代表函数。 -/
theorem Dj_succ_d.seed_rep_l {a Y N b T W f y : M.Domain}
    (next : Dj_succ_d a Y N b T W f) (st : Dj_stage_d a Y N) (yt : M.mem y T) :
    ∃ g g', M.mem g Y ∧ Fn0_d a Y g ∧ Rd_entry_d g g' f ∧ Rd_entry_d a y g' := by
  obtain_dep ⟨β, ob, lev⟩ := st.level
  obtain_dep ⟨R, G, c, p, C, S, F, raw, iso, _, fn, _, read⟩ := next
  have q := (rp_model0_iff_l k).mp raw.2.2.2
  obtain_dep ⟨g, hg, gy⟩ := dj_real_rep_exists_l Z q.map iso yt
  obtain ⟨gY, fg⟩ := (raw.2.2.1 g).mp hg
  obtain_dep ⟨g', _, gg⟩ := fn.2.1 g gY
  obtain_dep ⟨u, B, _, _, id, ub, ba, _⟩ :=
    dj_seed_l Z ob lev st.ordinal st.index st.ultra st.normal st.tails raw.2.1 raw.2.2.1 q iso
  obtain_dep ⟨J, ⟨v, vj, const⟩, jg⟩ := ((read g g').mp gg).2
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases y (fun _ => g')), fun _ => a⟩
  let r : Fin 3 → M.Domain := Fin.cases u (Fin.cases g (fun _ => v))
  let φ := rd_entry0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have rep : ∀ l, Dj_real_rep_d p F (r l) (ρ.bound l) :=
    Fin.cases ⟨B, ub, ba⟩ (Fin.cases gy (fun _ => ⟨J, vj, jg⟩))
  have los := dj_realized_los_l Z ob lev st.index st.ultra raw.2.2.1 q raw.2.1 iso
    (φ := φ) (rd_entry0_delta_l ..) (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) r ρ rep
  refine ⟨g, g', gY, fg, gg, (rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
    (los.mpr ⟨a, st.ultra.base.top, ?_⟩)⟩
  intro i hi
  obtain_dep ⟨x, _, ix⟩ := fg.2.1 i hi
  let e : Fin 3 → M.Domain := Fin.cases i (Fin.cases x (fun _ => g))
  exact ⟨e, Fin.cases ((id i i).mpr ⟨hi, rfl⟩) (Fin.cases ix (fun _ => const i hi)),
    (rd_entry0_sat_l Z.1 ⟨e, fun _ => i⟩ (.bound 0) (.bound 1) (.bound 2)).mpr ix⟩

set_predicate Dj_label_d / dj_label_m (ω κ X K j b p y t) in M using Z, Z.1, I :=
  ⟪∃ n ∈ ω, ∃ P ∈ X, ∃ F ∈ X, ∃ s F', kpair0_sat_l(t,F,s) ∧
    Formula.satisfies_isFunctionSpace_iff(P,n,κ) ∧ Fn0_d(P,X,F) ∧ Dj_seeds_d(K,j,b,n,s) ∧
    Rd_entry_d(F,F',p) ∧ Rd_entry_d(s,y,F')⟫

private set_predicate Dj_support_row_d / dj_support_row_m (ω κ X o Q G K V j) in M using Z, Z.1 :=
  ⟪∀ b T W d S q, Dj_at_d(Q,K,V,j,b,T,W,d,S) → It_map_d(G,o,j,q) →
    ∀ y ∈ T, ∃ t, Dj_label_d(ω,κ,X,K,j,b,q,y,t)⟫

namespace Dj_history_d
variable {ω κ X U α L Q G K V o c₀ R₀ i j a Y N c R b T W d S f p q : M.Domain}
  (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (so : Dj_at_d Q K V o κ X U c₀ R₀)
  (si : Dj_at_d Q K V i a Y N c R) (sj : Dj_at_d Q K V j b T W d S)
  (op : It_map_d G o i p) (fq : It_map_d G i j f) (oq : It_map_d G o j q)
include h

include si sj fq in
theorem trans_image_l {A B : M.Domain} (ab : Rd_entry_d A B f) (ta : M.TransitiveSet A) :
    M.TransitiveSet B := by
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  exact (h.delta_l Z fq si sj (Formula.isTransitive_delta0 (.newest : Term 1))
    (Formula.isTransitive_freeClosed _ rfl) (ρ A) (ρ B) (fun _ => ab)).mp ta

include so sj oq in
theorem app_image_l {n P D H F J P' D' H' F' J' : M.Domain}
    (nk : M.mem n κ) (pp : Rd_entry_d P P' q) (dd : Rd_entry_d D D' q)
    (hh : Rd_entry_d H H' q) (ff : Rd_entry_d F F' q) (jj : Rd_entry_d J J' q)
    (tab : Ra_app_table_d κ n P D H F J) : Ra_app_table_d b n P' D' H' F' J' := by
  let ρ (x u v w r s : M.Domain) : Env M 7 := ⟨fun l => [x,n,u,v,w,r,s].get l, fun _ => x⟩
  let φ := ra_app_table_m (.bound 0 : Term 7) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have read x u v w r s : Formula.satisfies (ρ x u v w r s) φ ↔ Ra_app_table_d x n u v w r s :=
    ra_app_table_sat_l Z.1 ..
  have kb := h.critical o j q κ b oq so.1 sj.1
  have nn := h.fixed_l Z oq so.1 nk
  have test := h.delta_l Z oq so sj (p := φ) (ra_app_table_delta_l ..)
    (by simp -implicitDefEqProofs [φ]) (ρ κ P D H F J) (ρ b P' D' H' F' J')
    (Fin.cases kb (Fin.cases nn (Fin.cases pp (Fin.cases dd (Fin.cases hh
      (Fin.cases ff (Fin.cases jj (fun l => l.elim0))))))))
  exact (read b P' D' H' F' J').mp (test.mp ((read κ P D H F J).mpr tab))

include hw so si sj op fq oq in
theorem label_image_l {x y t : M.Domain} (rep : Dj_label_d Z ω κ X K i a p x t) (xy : Rd_entry_d x y f) :
    Dj_label_d Z ω κ X K j b q y t := by
  obtain_dep ⟨n, hn, P, px, F, fx, s, F', tag, space, ff, seeds, ff', sx⟩ := rep
  have ss := h.fixed_tuple_l Z fq si sj hw hn seeds.1
  have sc : Dj_seeds_d Z K j b n s := by
    rcases h.diagram.order.forward i j (h.diagram.map_bound_l fq) with rfl | ij
    · exact h.index_function.2 i a b si.1 sj.1 ▸ seeds
    have ab := h.index_lt_l Z ij si.1 sj.1
    have ob := (h.stages j b T W d S sj).1.ordinal
    have oj := h.diagram.order.ordinal.mem ((h.index_domain j).mpr ⟨b, sj.1⟩)
    exact ⟨seeds.1.mono_target_l (ob.transitive a ab), seeds.2.1,
      fun l x lx => (seeds.2.2 l x lx).imp fun t ht => ⟨oj.transitive i ij t ht.1, ht.2⟩⟩
  obtain_dep ⟨F'', _, ff''⟩ := (h.arrow_function_l fq si sj).2.2 F'
    ((h.arrow_function_l op so si).output_mem_of_pairMember ff')
  exact ⟨n, hn, P, px, F, fx, s, F'', tag, space, ff, sc,
    h.diagram.comp o i j p f q op fq oq F F' F'' ff' ff'', (h.entry_image_l Z fq si sj ss xy ff'').mp sx⟩

include hw so si sj op fq oq in
private theorem support_succ_l {y : M.Domain} (ij : M.SuccessorOf j i)
    (next : Dj_succ_d a Y N b T W f) (yt : M.mem y T)
    (old : ∀ x, M.mem x Y → ∃ t, Dj_label_d Z ω κ X K i a p x t) :
    ∃ t, Dj_label_d Z ω κ X K j b q y t := by
  have st := (h.stages o κ X U c₀ R₀ so).1
  obtain_dep ⟨β, ob, lev⟩ := st.level
  obtain_dep ⟨g, g', gy, fg, gg, ay⟩ := next.seed_rep_l Z (h.stages i a Y N c R si).1 yt
  obtain_dep ⟨_, n, hn, P, px, F, fx, s, F₁, _, sp, ff, seeds, ff₁, sg⟩ := old g gy
  obtain_dep ⟨m, hm, mw⟩ := hw.1.2 n hn
  have nk := hw.subset_limitOrdinal k st.limit_l n hn
  have nx := ja_value_trans_l (ZF.models_kpi_l Z) lev κ st.index n nk
  obtain_dep ⟨D, dx, sd⟩ := ja_finite_space_l Z hw ob lev st.index mw
  obtain_dep ⟨H, J, hx, th, fh, jx, fj, tab⟩ := ja_app_table_l Z ob lev st.index nx hm px dx sp sd fx ff
  have fp := h.arrow_function_l op so si
  have fq' := h.arrow_function_l fq si sj
  have oq' := h.arrow_function_l oq so sj
  obtain_dep ⟨H₁, hy, hh₁⟩ := fp.2.2 H hx
  obtain_dep ⟨H₂, _, hh₂⟩ := fq'.2.2 H₁ hy
  obtain_dep ⟨F₂, _, ff₂⟩ := fq'.2.2 F₁ (fp.output_mem_of_pairMember ff₁)
  obtain_dep ⟨J', _, jj⟩ := oq'.2.2 J jx
  obtain_dep ⟨P', _, pp⟩ := oq'.2.2 P px
  obtain_dep ⟨D', _, dd⟩ := oq'.2.2 D dx
  have comp := h.diagram.comp o i j p f q op fq oq
  have row := h.app_image_l Z so sj oq nk pp dd (comp H H₁ H₂ hh₁ hh₂)
    (comp F F₁ F₂ ff₁ ff₂) jj tab
  -- 把实际代表的值域限制到原函数的传递包络，才能沿后继搬运函数性。
  have th₁ := h.trans_image_l Z so si op hh₁ th
  have gh := (rd_entry_transitive_l th₁ ((h.mem_iff_l op ff₁ hh₁).mp fh) sg).2
  have fg₁ := fg.retarget_l fun _ _ ax => (rd_entry_transitive_l th₁ gh ax).2
  have fg₂ := (h.fn_image_l Z fq si sj (h.critical i j f a b fq si.1 sj.1) hh₂ gg).mp fg₁
  have ss := h.fixed_tuple_l Z fq si sj hw hn seeds.1
  have sg' := (h.entry_image_l Z fq si sj ss gg ff₂).mp sg
  have ab := h.index_lt_l Z ij.predecessor_mem si.1 sj.1
  have oa := (h.stages i a Y N c R si).1.ordinal
  have ob' := (h.stages j b T W d S sj).1.ordinal
  have fs := seeds.1.mono_target_l (ob'.transitive a ab)
  obtain_dep ⟨t, app, ft, inc⟩ := nm_append_l Z (hw.members_areOrdinals k n hn) hm fs seeds.2.1 ab oa
    (fun _ _ lx => (seeds.1.bound_l lx).2)
  have ps := (h.tuple_space_l Z oq so sj hw hn sp pp s).mpr (fn0_function_l k fs)
  have td := (h.tuple_space_l Z oq so sj hw mw sd dd t).mpr (fn0_function_l k ft)
  have add := ra_fs_append_of_l k (fn0_function_l k fs).1.1 app.1.1 app.2
  obtain_dep ⟨u, tag⟩ := I.total J t
  refine ⟨u, m, mw, D, dx, J, jx, t, J', tag, sd, fj, ⟨ft, inc, ?_⟩, jj,
    row s ps t td a ab g' ((h.mem_iff_l fq gg hh₂).mp gh) y (fg₂.bound_l ay).2 add sg' fg₂ ay⟩
  intro l x lx
  rcases (app.2 l x).mp lx with old | ⟨_, rfl⟩
  · exact (seeds.2.2 l x old).imp fun r hr => ⟨(ij r).mpr (.inl hr.1), hr.2⟩
  · exact ⟨i, ij.predecessor_mem, si.1⟩

include hw in
/-- 原层的实际有限元函数在递增临界点列上的值，穷尽任一规范阶段。 -/
theorem supported_l (zero : ∀ x, ¬ M.mem x o) (sj : Dj_at_d Q K V j b T W d S)
    (oq : It_map_d G o j q) {y : M.Domain} (yt : M.mem y T) :
    ∃ t, Dj_label_d Z ω κ X K j b q y t := by
  have ord := h.diagram.order.ordinal
  have ho := (h.diagram.order.bound o j (h.diagram.map_bound_l oq)).1
  obtain_dep ⟨a₀, Y₀, N₀, c₀, R₀, so⟩ := h.at_l ho
  obtain ⟨ea, ey, en⟩ := h.root o a₀ Y₀ N₀ c₀ R₀ zero so
  subst a₀ Y₀ N₀
  have origin i (hi : M.mem i α) := h.map_l ho hi
    ((ord.compare_eq_l Z.1 ho hi).imp_right fun t => t.resolve_right (zero i))
  let ρ : Env M 8 := ⟨fun l => [ω,κ,X,o,Q,G,K,V].get l, fun _ => X⟩
  let φ : UnarySchema 8 := ⟨closedₛ dj_support_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest⟩
  have sat j : φ.denote ρ j ↔ Dj_support_row_d Z ω κ X o Q G K V j := readₛ dj_support_row_sat_l Z ..
  refine (sat j).mp (ZF.mem_ind_l M Z I φ ρ ?_ j) b T W d S q sj oq y yt
  intro j ih
  apply (sat j).mpr
  intro b T W d S q sj oq y yt
  have hj := (h.index_domain j).mpr ⟨b, sj.1⟩
  have sub := ord.transitive j hj
  rcases (ord.mem hj).classify Z.1 with empty | ⟨i, _, ij⟩ | lim
  · have eq := Z.1.eq_of_empty_l empty zero
    subst j
    obtain ⟨eb, et, ew⟩ := h.root o b T W d S zero sj
    subst b T W
    have st := (h.stages o κ X U c₀ R₀ so).1
    obtain_dep ⟨β, ob, lev⟩ := st.level
    obtain_dep ⟨r, er, rw⟩ := hw.1.1
    have ow := Z.1.eq_of_empty_l er zero ▸ rw
    obtain_dep ⟨P, px, sp⟩ := ja_finite_space_l Z hw ob lev st.index ow
    obtain_dep ⟨F, fx, ff, read⟩ := source_constant_l k (ja_value_closed_l (ZF.models_kpi_l Z) ob lev).1 px yt
    have nil : Fn0_d o κ o := ⟨fun l hl => (zero l hl).elim, fun l hl => (zero l hl).elim,
      fun l hl => (zero l hl).elim⟩
    have inc : M.IsIncreasingOrdinalSequence I o o :=
      ⟨⟨Structure.IsSequenceOfLength.empty I zero, fun l hl => (zero l hl).elim⟩, fun l hl => (zero l hl).elim⟩
    obtain_dep ⟨F', _, ff'⟩ := (h.arrow_function_l oq so sj).2.2 F fx
    have id := h.diagram.identity o q oq F F' ff'
    obtain_dep ⟨t, tag⟩ := I.total F o
    exact ⟨t, o, ow, P, px, F, fx, o, F, tag, sp, ff, ⟨nil, inc,
      fun l _ lx => (zero l (nil.bound_l lx).1).elim⟩, id.symm ▸ ff',
      (read o y).mpr ⟨(sp o).mpr (fn0_function_l k nil), rfl⟩⟩
  · have hi := sub i ij.predecessor_mem
    obtain_dep ⟨a, Y, N, c, R, si⟩ := h.at_l hi
    obtain_dep ⟨p, op⟩ := origin i hi
    obtain_dep ⟨f, fq, next⟩ := h.successor i j a Y N c R b T W d S ij si sj
    exact h.support_succ_l Z hw so si sj op fq oq ij next yt
      ((sat i).mp (ih i ij.predecessor_mem) a Y N c R p si op)
  · obtain_dep ⟨_, q₀, _, _, _, P, pref, access, _, legs⟩ := h.limit_access_l Z hj lim sj
    have oj := (ord.compare_eq_l Z.1 ho hj).resolve_left
      (fun eq => lim.2.1.elim fun r hr => zero r (eq.symm ▸ hr))
    have oj := oj.resolve_right (zero j)
    obtain_dep ⟨_, B, src⟩ := h.stages o κ X U c₀ R₀ so
    let root : Dj_lim_node_m I q₀ P := ⟨o, c₀, X, B, R₀, q,
      (pref.2.2.1.2 o c₀).mpr ⟨oj, so.2.2.1⟩, (legs o q).mpr ⟨oj, oq⟩, src.2⟩
    obtain_dep ⟨t, _, x, _, _, _, xy⟩ := access.lift root y yt
    obtain ⟨ij, fq⟩ := (legs t.index t.map).mp t.map_in
    obtain_dep ⟨a, N, _, si, _, _⟩ := h.measured_l ((pref.2.2.1.2 _ _).mp t.code_in).2 t.stage.1
    obtain_dep ⟨p, op⟩ := origin t.index (sub t.index ij)
    obtain_dep ⟨u, rep⟩ := (sat t.index).mp (ih t.index ij) a t.carrier N t.code t.rel p si op x
      ((access.inject t).1.input_mem_of_pairMember xy)
    exact ⟨u, h.label_image_l Z hw so si sj op fq oq rep xy⟩

end Dj_history_d
end YesMetaZFC.SetTheory.InnerModel
