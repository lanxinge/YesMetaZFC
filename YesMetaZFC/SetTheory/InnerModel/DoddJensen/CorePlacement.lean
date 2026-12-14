import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ClubMissing
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinality
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreComplement
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ClubRecovery
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSmallCover
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIterates

/-! # 可枚举层的迭代测度与内模型可测基数的二分
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ D X U κ Y V : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "N" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

/-- 若某个低部子集尚未出现，取保留它的生成鼠模型作比较。
原迭代必须严格较短，比较阶段的测度也是 K 中测度的一个截面。 -/
theoremₛ Dj_iterate_d.missing_l {x} (it : Dj_iterable_d k D X U)
    (move : Dj_iterate_d k D X U κ κ Y V) (low : Dj_lower_d k x)
    (xk : M.MemberSubset x κ) (miss : ¬ M.mem x Y) :
    ∃ θ T B, M.mem κ θ ∧ M.IsLimitOrdinal θ ∧ Dj_iterate_d k D X U θ θ T B ∧ Dj_core_d k ω B := by
  have ok := move.stage_l.ordinal
  obtain_dep ⟨d, A, P, H, src, rk, xa, xh⟩ := (dj_lower_iff_l Z it).mp low
  obtain_dep ⟨_, _, _, _, _, ku, _, p, _⟩ := dj_compare_l Z ok src src
  obtain_dep ⟨b, S, F, mouse, kb, xs, _⟩ := (p.iterable_l Z src).ordinal_subset_mouse_l Z hw ku
    ((p.low_rank_l Z (.inr rfl) rk x xh).mp xa) xk
  obtain_dep ⟨θ, T, B, R, A', kt, lim, first, second, cmp⟩ := dj_compare_l Z ok it mouse.2.1
  have xr := (second.subsets_l Z (fun i hi =>
    (mouse.2.1.stage_l Z).ordinal.transitive κ kb i (xk i hi))).mp xs
  have notT : ¬ M.mem x T := fun xt => miss ((move.later_subsets_l Z kt first xk).mpr xt)
  obtain_dep ⟨_, _, oa, _, _, lt, _, cut⟩ := cmp.resolve_right (by
    rintro ⟨_, _, _, _, le, lr, lt, _⟩
    exact notT (ja_value_mono_l K le lr lt x xr))
  have ca := (mouse.iterate_core_l Z hw lim.1 second).2
  exact ⟨θ, T, B, kt, lim, first, ca.cut_l Z hw (ca.jensen_l Z hw oa lt) cut⟩

/-- 正则点上的迭代若不能把测度迹送入 K，低部幂集就不能是 K 小集。
最早容纳整条迹的层因此给出可测内模型，而且正好是 K 的遗传后继层。 -/
theoremₛ Dj_iterable_d.diagonal_l {d t F}
    (size : M.CardinalLessOrEqual I X μ) (mk : M.mem μ d.val) (wk : M.mem ω d.val)
    (reg : M.IsRegularCardinal I d.val) (next : N.IsHartogsNumber J t d)
    (club : Oc_club_filter_d d.val F) (it) (en : Ra_enumerable_d D X) :
    (∃ θ T B, (d.val = θ ∨ M.mem d.val θ) ∧ M.IsLimitOrdinal θ ∧ Dj_iterate_d k D X U θ θ T B ∧
      Dj_core_d k ω T ∧ Dj_core_d k ω B) ∨
    (Im_measurable_d Z ∧ ¬ Fc_high_d I μ t.val ∧
      ∃ Y V, Dj_iterate_d k D X U d.val d.val Y V ∧ Dj_cutoff_d k ω d.val F V t.val Y ∧
        ¬ Dj_core_d k ω V) := by
  have im := dj_core_inner_l Z ω
  have card := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) reg.isCardinal
  obtain_dep ⟨Y,V,move,dest,cut,a,oa,ly⟩ := it.regular_iterate_l C hw reg wk mk size club
  apply Classical.or_iff_not_imp_left.mpr
  intro out
  have miss {θ T B} (le : d.val = θ ∨ M.mem d.val θ) (lim : M.IsLimitOrdinal θ)
      (p : Dj_iterate_d k D X U θ θ T B) (cb : Dj_core_d k ω B) : False := by
    obtain_dep ⟨_,ob,lt⟩ := p.stage_l.level
    exact out ⟨θ,T,B,le,lim,p,cb.jensen_l Z hw ob lt,cb⟩
  have nv := miss (.inl rfl) reg.isLimitOrdinal move
  obtain_dep ⟨P,power⟩ := dj_lower_power_l W d
  have abs := dj_lower_power_core_l Z hw card.1 power
  have all : M.MemberSubset P.val Y := by
    intro x xp
    apply Classical.byContradiction
    intro ny
    obtain ⟨xk,low⟩ := (abs x).mp xp
    obtain_dep ⟨θ,T,B,kt,lim,p,cb⟩ := move.missing_l C hw it low xk ny
    exact miss (.inr kt) lim p cb
  have read x : M.mem x P.val ↔ M.MemberSubset x d.val ∧ M.mem x Y := by
    refine ⟨fun hx => ⟨((abs x).mp hx).1, all x hx⟩, ?_⟩
    rintro ⟨xk, xy⟩
    obtain_dep ⟨_, _, _, _, _, kd, _, p, _⟩ := dj_compare_l Z reg.isCardinal.1 dest dest
    obtain_dep ⟨a, B, E, m, ka, xb, _⟩ := (p.iterable_l Z dest).ordinal_subset_mouse_l Z hw kd
      ((p.subsets_l Z xk).mp xy) xk
    exact (abs x).mpr ⟨xk, (dj_lower_ordinal_subset_iff_l Z hw reg.isCardinal.1 xk).mpr
      (.inr ⟨a, B, E, m, ka, xb⟩)⟩
  obtain_dep ⟨enum,j,fn,cof⟩ := move.enumerable_l Z hw en
  have big : ¬ Dj_small_d k ω d.val P.val := fun sm =>
    nv (dj_club_recover_l C hw wk reg club cut dest read mk size fn cof enum sm)
  have esc B (small : Dj_small_d k ω d.val B) : ∃ x, M.mem x V ∧ ¬ M.mem x B := by
    apply Classical.byContradiction
    intro none
    exact big (move.stage_l.power_small_l C hw wk card P.property (fun x => (read x).mp) small
      (fun x xv => Classical.byContradiction fun nx => none ⟨x,xv,nx⟩))
  obtainₛ Q, sq := ⟪d.val ×ₖ d.val⟫
  obtain_dep ⟨b,T,ba,whole,_⟩ := dest.cutoff_l C hw wk sq oa ly cut esc
  have eq : b = a := by
    rcases KP.ordinal_trichotomy_l k whole.limit.1 oa with eq | lt | gt
    · exact eq
    · obtain_dep ⟨x,xv,nx⟩ := esc T (dest.small_member_l C hw wk enum (ja_value_mem_l K lt whole.layer ly))
      exact (nx (whole.trace.1 x xv).1).elim
    · exact (KP.mem_irrefl_d k a (ba a gt)).elim
  subst b
  obtain rfl := ja_value_unique_l K ly whole.layer
  have ht := whole.height_l C hw wk card next
  exact ⟨whole.club_measurable_l C hw wk reg club, fun high => big (dj_core_cover_small_l C hw card wk
    next (reg.isCardinal.1.mem mk) high size fn cof (fun _ => dest.small_member_l C hw wk enum) all),
    Y,V,move,ht ▸ whole,nv⟩

end YesMetaZFC.SetTheory.InnerModel
