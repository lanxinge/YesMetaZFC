import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportEdge
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportClub

/-! # 规范历史末端的原超幂良基

在旧支撑后留出一个共同的末坐标。代表函数的值用原层的逐点应用表
读取，比较两类时在该坐标上使用原商关系给出的实际测度见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

section Names
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

private set_predicate Dj_next_label_d / dj_next_label_m (ω κ X K j b f p B t) in M using Z, Z.1, I :=
  ⟪∃ g n m P F F' s v, Rd_entry_d(g,B,p) ∧ n ∈ ω ∧ m ∈ ω ∧ KP.succ0_sat_l(m,n) ∧
    P ∈ X ∧ Formula.satisfies_isFunctionSpace_iff(P,m,κ) ∧ Fn0_d(P,X,F) ∧ Rd_entry_d(F,F',f) ∧
    Dj_seeds_d(K,j,b,n,s) ∧ Ra_fs_append_d(n,s,v,b) ∧ kpair0_sat_l(t,F,v) ∧
    ∀ a ∈ b, ∀ x u, Rd_entry_d(a,x,g) → Ra_fs_append_d(n,s,u,a) → Rd_entry_d(u,x,F')⟫

include Z in
private theorem Ra_fs_append_d.fn_l {n m b s a t : M.Domain} (on : M.IsOrdinal n)
    (hm : M.SuccessorOf m n) (fs : Fn0_d n b s) (ab : M.mem a b) (app : Ra_fs_append_d n s t a) :
    Fn0_d m b t := by
  obtain_dep ⟨u, add, fu⟩ := nm_append_full_l Z on hm fs ab
  have same := (ra_fs_append_of_l k (fn0_function_l k fs).1.1 add.1.1 add.2).unique_l Z.1 app
  exact same ▸ fu

include Z in
private theorem Cp0_d.append_l {n m l r b q e s q' e' s' a : M.Domain} (on : M.IsOrdinal n)
    (nm : M.SuccessorOf m n) (lr : M.SuccessorOf r l) (ab : M.mem a b)
    (c : Cp0_d n l b q e s) (cq : Ra_fs_append_d n q q' l)
    (ce : Ra_fs_append_d l e e' a) (cs : Ra_fs_append_d n s s' a) :
    Cp0_d m r b q' e' s' := by
  refine ⟨cs.fn_l Z on nm c.1 ab, fun i hi => ?_⟩
  rcases (nm i).mp hi with hin | same
  · obtain_dep ⟨j, jl, x, xb, ij, jx, ix⟩ := c.2 i hin
    exact ⟨j, (lr j).mpr (.inl jl), x, xb, (cq.entry_l Z.1).mpr (.inl ij),
      (ce.entry_l Z.1).mpr (.inl jx), (cs.entry_l Z.1).mpr (.inl ix)⟩
  · have eq := Z.1.eq_of_same_members i n same
    exact ⟨l, lr.predecessor_mem, a, ab, (cq.entry_l Z.1).mpr (.inr ⟨eq, rfl⟩),
      (ce.entry_l Z.1).mpr (.inr ⟨rfl, rfl⟩), (cs.entry_l Z.1).mpr (.inr ⟨eq, rfl⟩)⟩

private theorem Dj_history_d.next_label_l
    {ω κ X U α L Q G K V o c R j b Y W d S f p B g : M.Domain}
    (h : Dj_history_d k κ X U α L Q G K V) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x o)
    (so : Dj_at_d Q K V o κ X U c R) (sj : Dj_at_d Q K V j b Y W d S) (oj : It_map_d G o j f)
    (gb : Rd_entry_d g B p) (gy : M.mem g Y) (fg : Fn0_d b Y g) :
    ∃ t, Dj_next_label_d Z ω κ X K j b f p B t := by
  have st := (h.stages o κ X U c R so).1
  obtain_dep ⟨β, ob, lev⟩ := st.level
  obtain_dep ⟨_, n, hn, P, px, F, fx, s, F', _, sp, ff, seeds, ff', sg⟩ := h.supported_l Z hw zero sj oj gy
  obtain_dep ⟨m, hm, mw⟩ := hw.1.2 n hn
  have nk := hw.subset_limitOrdinal k st.limit_l n hn
  have nx := ja_value_trans_l (ZF.models_kpi_l Z) lev κ st.index n nk
  obtain_dep ⟨D, dx, sd⟩ := ja_finite_space_l Z hw ob lev st.index mw
  obtain_dep ⟨H, J, hx, th, fh, jx, fj, tab⟩ := ja_app_table_l Z ob lev st.index nx hm px dx sp sd fx ff
  have fn := h.arrow_function_l oj so sj
  obtain_dep ⟨H', _, hh⟩ := fn.2.2 H hx
  obtain_dep ⟨J', _, jj⟩ := fn.2.2 J jx
  obtain_dep ⟨P', _, pp⟩ := fn.2.2 P px
  obtain_dep ⟨D', _, dd⟩ := fn.2.2 D dx
  have row := h.app_image_l Z so sj oj nk pp dd hh ff' jj tab
  have th' := h.trans_image_l Z so sj oj hh th
  have gh := (rd_entry_transitive_l th' ((h.mem_iff_l oj ff' hh).mp fh) sg).2
  have fg' := fg.retarget_l fun _ _ ax => (rd_entry_transitive_l th' gh ax).2
  have ps := (h.tuple_space_l Z oj so sj hw hn sp pp s).mpr (fn0_function_l k seeds.1)
  have on := hw.members_areOrdinals k n hn
  obtain_dep ⟨r, br⟩ := KP.exists_successor k b
  have fs := seeds.1.mono_target_l (fun i hi => (br i).mpr (.inl hi))
  obtain_dep ⟨v, app, _⟩ := nm_append_full_l Z on hm fs br.predecessor_mem
  obtain_dep ⟨t, tag⟩ := I.total J v
  refine ⟨t, g, n, m, D, J, J', s, v, gb, hn, mw, hm, dx, sd, fj, jj, seeds,
    ra_fs_append_of_l k (fn0_function_l k fs).1.1 app.1.1 app.2, tag, ?_⟩
  intro a ab x u ax add
  have fu := add.fn_l Z on hm seeds.1 ab
  have ud := (h.tuple_space_l Z oj so sj hw mw sd dd u).mpr (fn0_function_l k fu)
  balance [row s, (fg'.bound_l ax).2]

end Names

variable (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k

theorem Dj_history_d.sample_successor_wf_l
    {ω κ X U α L Q G K V o c R j b Y W d S f R' c' G' p A T : M.Domain}
    (h : Dj_history_d k κ X U α L Q G K V)
    (hw : M.IsOmega ω) (sample : Nm_sample_d I ω κ U) (zero : ∀ x, ¬ M.mem x o)
    (so : Dj_at_d Q K V o κ X U c R) (sj : Dj_at_d Q K V j b Y W d S) (oj : It_map_d G o j f)
    (raw : Dj_raw_d b Y W R' c' G' p A T) : Wf_rel_d A T := by
  have st := (h.stages j b Y W d S sj).1
  have rp := (rp_model0_iff_l k).mp raw.2.2.2
  obtain_dep ⟨ℓ, ol, bl⟩ := KP.ordinal_successor_l k st.ordinal
  have sub := ol.transitive b bl.predecessor_mem
  let ρ : Env M 8 := ⟨fun i => [ω,κ,X,K,j,b,f,p].get i, fun _ => κ⟩
  let φ : BinarySchema 8 := ⟨closedₛ dj_next_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest⟩
  have sat B t : φ.denote ρ B t ↔ Dj_next_label_d z ω κ X K j b f p B t := readₛ dj_next_label_sat_l z ..
  refine nm_labeled_wf_l Z (X := X) hw ol sample φ ρ ?_ ?_ ?_
  · intro B ba
    obtain_dep ⟨g, gb⟩ := (rp.map.range B).mp ba
    obtain ⟨gy, fg⟩ := (raw.2.2.1 g).mp (rp.map.projection.input_mem_of_pairMember gb)
    exact (h.next_label_l z hw zero so sj oj gb gy fg).imp (fun t => (sat B t).mpr)
  · intro B t bt
    obtain_dep ⟨_, n, m, P, F, _, s, v, _, hn, hm, nm, _, sp, ff, _, seeds, app, tag, _⟩ := (sat B t).mp bt
    have fv := app.fn_l z (hw.members_areOrdinals k n hn) nm (seeds.1.mono_target_l sub) bl.predecessor_mem
    exact ⟨F, v, m, tag, hm, fv, fun w fw => ff.2.1 w ((sp w).mpr (fn0_function_l k fw))⟩
  · intro B D t u bd bt du
    obtain_dep ⟨g, n, n', P, F, F', s, s', gb, hn, hn', nn, px, sp, ff, ff', ss, addS, ts, evalS⟩ := (sat B t).mp bt
    obtain_dep ⟨h', m, m', E, J, J', v, v', hd, hm, hm', mm, ex, se, fj, jj', vv, addV, uv, evalV⟩ := (sat D u).mp du
    obtain_dep ⟨H, hw', edge⟩ := (rp.relation g h' B D gb hd).mp bd
    obtain_dep ⟨l, e, q, r, hl, seeds, fq, fr, cs, cv, cover⟩ := ss.merge_l z hw st.ordinal hn hm vv
    obtain_dep ⟨l', ll, hl'⟩ := hw.1.2 l hl
    have on := hw.members_areOrdinals k n hn
    have om := hw.members_areOrdinals k m hm
    have oe := hw.members_areOrdinals k l hl
    have lift : M.MemberSubset l l' := fun i hi => (ll i).mpr (.inl hi)
    obtain_dep ⟨q', aq, fq'⟩ := nm_append_full_l z on nn (fq.mono_target_l lift) ll.predecessor_mem
    obtain_dep ⟨r', ar, fr'⟩ := nm_append_full_l z om mm (fr.mono_target_l lift) ll.predecessor_mem
    have addQ := ra_fs_append_of_l k (fn0_function_l k fq).1.1 aq.1.1 aq.2
    have addR := ra_fs_append_of_l k (fn0_function_l k fr).1.1 ar.1.1 ar.2
    obtain_dep ⟨e', ae, fe', ie'⟩ := nm_append_l z oe ll (seeds.1.mono_target_l sub) seeds.2.1
      bl.predecessor_mem st.ordinal (fun _ _ ia => (seeds.1.bound_l ia).2)
    have addE := ra_fs_append_of_l k (fn0_function_l k seeds.1).1.1 ae.1.1 ae.2
    have cs' := (cp0_mono_l sub cs).append_l z on nn ll bl.predecessor_mem addQ addE addS
    have cv' := (cp0_mono_l sub cv).append_l z om mm ll bl.predecessor_mem addR addE addV
    refine h.measure_edge_l Z hw sample zero so sj oj hl' hn' hm' sp se px ex ff fj ff' jj'
      ts uv fe' ie' fq' fr' cs' cv' ?_ (.inr ⟨l, e, H, ll, seeds, hw', ?_⟩)
    · intro i a ia
      rcases (ae.2 i a).mp ia with old | ⟨_, rfl⟩
      · exact (cover i a old).imp
          (fun ⟨w, wa⟩ => ⟨w, (addS.entry_l z.1).mpr (.inl wa)⟩)
          (fun ⟨w, wa⟩ => ⟨w, (addV.entry_l z.1).mpr (.inl wa)⟩)
      · exact .inl ⟨n, (addS.entry_l z.1).mpr (.inr ⟨rfl, rfl⟩)⟩
    · intro a ha w add _
      have ab := st.ultra.base.bounds H hw' a ha
      obtain_dep ⟨x, _, y, _, ax, ay, xy⟩ := edge a ha
      obtain_dep ⟨s₁, as₁, _⟩ := nm_append_full_l z on nn ss.1 ab
      obtain_dep ⟨v₁, av₁, _⟩ := nm_append_full_l z om mm vv.1 ab
      have sa := ra_fs_append_of_l k (fn0_function_l k ss.1).1.1 as₁.1.1 as₁.2
      have va := ra_fs_append_of_l k (fn0_function_l k vv.1).1.1 av₁.1.1 av₁.2
      exact ⟨s₁, v₁, x, y, cs.append_l z on nn ll ab addQ add sa, cv.append_l z om mm ll ab addR add va,
        evalS a ab x s₁ ax sa, evalV a ab y v₁ ay va, ((raw.2.1 x y).mp xy).2.2⟩

end YesMetaZFC.SetTheory.InnerModel
