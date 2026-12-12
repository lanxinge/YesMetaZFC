import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubMeasure

/-! # 最大 club 层之后的第一个平稳分裂

若一层中每个平稳子集都包含 club，滤子迹就决定该层中的全部子集。
Fodor 引理给出平稳常值纤维，故这条迹也满足前鼠模型的正规性要求。
因此最大层的紧邻后继必定首次出现平稳且余平稳的集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal FilterZF
universe u
variable {M : Structure.{u}}

private theorem dj_stationary_complement_l {κ F A B : M.Domain} (club : Oc_club_filter_d κ F)
    (ak : M.MemberSubset A κ) (diff : ∀ x, M.mem x B ↔ M.mem x κ ∧ ¬ M.mem x A) :
    Oc_stationary_d κ A ↔ ¬ M.mem B F := by
  classical
  constructor
  · intro stat bf
    obtain_dep ⟨_, C, hc, cb⟩ := (club B).mp bf
    obtain_dep ⟨x, xa, xc⟩ := stat.2 C hc
    exact ((diff x).mp (cb x xc)).2 xa
  · intro no
    refine ⟨ak, fun C hc => Classical.byContradiction fun miss => no ((club B).mpr
      ⟨fun x hx => ((diff x).mp hx).1, C, hc, fun x xc => ?_⟩)⟩
    exact (diff x).mpr ⟨hc.1.1 x xc, fun xa => miss ⟨x, xa, xc⟩⟩

theorem Dj_stage_d.stationary_l (Z : M.Models ZF) {κ F X U A : M.Domain}
    (club : Oc_club_filter_d κ F) (cut : Ra_cut_d F X U) (st : Dj_stage_d κ X U)
    (ax : M.mem A X) (stat : Oc_stationary_d κ A) : M.mem A F := by
  obtain_dep ⟨a, oa, lev⟩ := st.level
  obtain_dep ⟨B, bx, diff⟩ := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1.exists_l
    (ZF.modelsKP Z) .diff st.index ax st.index
  rcases st.ultra.decides A B ax stat.1 bx diff with au | bu
  · exact (cut.1 A au).2
  · exact ((dj_stationary_complement_l club stat.1 diff).mp stat (cut.1 B bu).2).elim

variable (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k

/-- 只要该层还没有平稳分裂，原 club 迹就给出任意长度的迭代。 -/
theorem dj_club_of_stationary_l {ω κ F a X U : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ) (club : Oc_club_filter_d κ F)
    (oa : M.IsOrdinal a) (lev : Ja_value_d F a X) (kx : M.mem κ X) (cut : Ra_cut_d F X U)
    (dec : ∀ A, M.mem A X → Oc_stationary_d κ A → M.mem A F) : Dj_iterable_d k κ X U := by
  classical
  let K := ZF.models_kpi_l z
  have cl := (ja_value_closed_l K oa lev).1
  have tr := ja_value_trans_l K lev
  have fact {A} (au : M.mem A U) := (club A).mp (cut.1 A au).2
  have meet {A B} (au : M.mem A U) (hb : Oc_club_d κ B) : ∃ x, M.mem x A ∧ M.mem x B := by
    obtain_dep ⟨_, C, hc, ca⟩ := fact au
    obtain_dep ⟨E, he, inter⟩ := oc_inter_club_l I z hw wk reg hc hb
    obtain_dep ⟨x, xe, _⟩ := he.2 ω wk
    exact ⟨x, ca x ((inter x).mp xe).1, ((inter x).mp xe).2⟩
  have ultra : Sf_ultra_d X κ U := by
    refine ⟨⟨fun _ h => (fact h).1, cut.2 κ kx ((club κ).mpr
      ⟨fun _ h => h, κ, oc_self_club_l reg.isLimitOrdinal, fun _ h => h⟩), ?_⟩, ?_, ?_, ?_⟩
    · intro A B au bu
      obtain_dep ⟨ak, C, hc, ca⟩ := fact au
      obtain_dep ⟨_, D, hd, db⟩ := fact bu
      obtain_dep ⟨T, ht, both⟩ := oc_inter_club_l I z hw wk reg hc hd
      let φ : Delta0UnarySchema 1 := {code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem ..}
      obtain_dep ⟨E, ex, inter⟩ := ja_separation_l z oa lev (cut.1 A au).1 φ
        ⟨fun _ => B, fun _ => B⟩ (fun _ => (cut.1 B bu).1)
      have read x : M.mem x E ↔ M.mem x A ∧ M.mem x B := inter x
      exact ⟨E, cut.2 E ex ((club E).mpr ⟨fun x hx => ak x ((read x).mp hx).1, T, ht, fun x hx =>
        (read x).mpr ⟨ca x ((both x).mp hx).1, db x ((both x).mp hx).2⟩⟩),
        fun x hx => ((read x).mp hx).1, fun x hx => ((read x).mp hx).2⟩
    · exact fun _ au => (meet au (oc_self_club_l reg.isLimitOrdinal)).imp fun _ h => h.1
    · intro A B au bx bk ab
      obtain_dep ⟨_, C, hc, ca⟩ := fact au
      exact cut.2 B bx ((club B).mpr ⟨bk, C, hc, fun x hx => ab x (ca x hx)⟩)
    · intro A B ax ak bx diff
      by_cases bf : M.mem B F
      · exact .inr (cut.2 B bx bf)
      · exact .inl (cut.2 A ax (dec A ax ((dj_stationary_complement_l club ak diff).mpr bf)))
  refine_balance [dj_club_iterable_l]
  refine ⟨⟨a, oa, ja_value_trace_l K oa lev cut⟩, reg.isCardinal.1, kx, ultra, ?_, ?_⟩
  · intro A f au fx fn down
    have ak := (fact au).1
    obtain_dep ⟨J, ns⟩ := ns_ideal_exists_l z κ
    have pos := (ns_pos_iff_stationary_l ns A).mpr ⟨ak, fun _ hc => meet au hc⟩
    obtain_dep ⟨g, res⟩ := ZF.exists_restriction z I f A
    have fg := fn0_of_function_l k (res.isSetFunctionFromTo (fn0_function_l k fn) ak)
    have fg' := fg.retarget_l (C := κ) fun i y iy =>
      reg.isCardinal.1.transitive i (ak i (fg.bound_l iy).1) y (down i y (fg.bound_l iy).1 ((res.2 i y).mp iy).2)
    obtain_dep ⟨y, T, yk, tp, row⟩ := ns_normal_l I Z hw wk reg ns A g pos fg'
      (fun i v hi iv => down i v hi ((res.2 i v).mp iv).2)
    obtain_dep ⟨B, bx, fiber⟩ := cl.exists_l k .fiber fx (tr κ kx y yk) fx
    have stat : Oc_stationary_d κ B := by
      refine ⟨fun i hi => (fn.bound_l ((fiber i).mp hi)).1, fun C hc => ?_⟩
      obtain_dep ⟨i, it, ic⟩ := ((ns_pos_iff_stationary_l ns T).mp tp).2 C hc
      exact ⟨i, (fiber i).mpr ((res.2 i y).mp ((row i).mp it).2).2, ic⟩
    exact ⟨y, B, yk, cut.2 B bx (dec B bx stat), fun i => (fiber i).mp⟩
  · intro x xk
    let φ : Delta0UnarySchema 1 := {code := closedₛ .mem (.bound 1) .newest, delta0 := deltaₛ .mem ..}
    obtain_dep ⟨B, bx, read⟩ := ja_separation_l z oa lev kx φ
      ⟨fun _ => x, fun _ => x⟩ (fun _ => tr κ kx x xk)
    obtain_dep ⟨C, hc, tail⟩ := oc_tail_club_l k reg.isLimitOrdinal xk
    have eq := z.1.eq_of_same_members C B fun i => (tail i).trans (read i).symm
    subst C
    exact ⟨B, cut.2 B bx ((club B).mpr ⟨hc.1.1, B, hc, fun _ h => h⟩), fun i hi => ((tail i).mp hi).2⟩

/-- 最大层的相对 rudimentary 后继第一次分裂 κ 上的闭无界滤子。 -/
theorem Dj_club_top_d.split_l {ω κ F b B W : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (club : Oc_club_filter_d κ F) (top : Dj_club_top_d k κ F b B W) :
    ∃ Y A D, Ja_step_d F B Y ∧ M.mem A Y ∧ ¬ M.mem A B ∧ M.mem D Y ∧ ¬ M.mem D B ∧
      (∀ x, M.mem x D ↔ M.mem x κ ∧ ¬ M.mem x A) ∧ Oc_stationary_d κ A ∧ Oc_stationary_d κ D := by
  classical
  let K := ZF.models_kpi_l z
  obtain_dep ⟨ob, lb, cb, ib, all⟩ := top
  have st := ib.stage_l z
  obtain_dep ⟨s, os, bs⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨Y, lev⟩ := ja_value_exists_l K F s
  have step := ja_successor_l K ob bs lb lev
  have ky := (ja_step_spec_l K step).2.1 κ st.index
  obtain_dep ⟨A, ay, stat, no⟩ : ∃ A, M.mem A Y ∧ Oc_stationary_d κ A ∧ ¬ M.mem A F := by
    apply Classical.byContradiction
    intro fail
    obtain_dep ⟨U, cut⟩ := ra_cut_exists_l k F Y
    have it := dj_club_of_stationary_l Z hw wk reg club os lev ky cut
      (fun A ay ha => Classical.byContradiction fun nf => fail ⟨A, ay, ha, nf⟩)
    exact KP.mem_irrefl_d k b (all s ⟨os, Y, U, it, cut, lev, ky⟩ b bs.predecessor_mem)
  obtain_dep ⟨D, dy, diff⟩ := (ja_value_closed_l K os lev).1.exists_l k .diff ky ay ky
  have dk : M.MemberSubset D κ := fun x hx => ((diff x).mp hx).1
  have rev x : M.mem x A ↔ M.mem x κ ∧ ¬ M.mem x D := by
    refine ⟨fun xa => ⟨stat.1 x xa, fun xd => ((diff x).mp xd).2 xa⟩, fun h => ?_⟩
    exact Classical.byContradiction fun na => h.2 ((diff x).mpr ⟨h.1, na⟩)
  have sd := (dj_stationary_complement_l club dk rev).mpr no
  have nd := (dj_stationary_complement_l club stat.1 diff).mp stat
  exact ⟨Y, A, D, step, ay, fun ab => no (st.stationary_l z club cb ab stat),
    dy, fun db => nd (st.stationary_l z club cb db sd), diff, stat, sd⟩

end YesMetaZFC.SetTheory.InnerModel
