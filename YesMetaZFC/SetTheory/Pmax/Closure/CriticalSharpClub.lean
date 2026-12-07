import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpCollapse
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalRelativeLevel
import YesMetaZFC.SetTheory.Pmax.Closure.LimitHereditary

/-! # 原根的实数 sharp 俱乐部控制每条实际迭代 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative LargeCardinal Ideal Stationary Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 该实际可数相对层既识别临界像，也统一界定全部较早行的序数高度。 -/
noncomputable def Cl_root_point_d (ω z c κ J S γ : M.Domain) : Prop :=
  M.IsLimitOrdinal γ ∧
    (∃ Y, Ja_value_d S γ Y ∧ M.CardinalLessOrEqual I Y ω ∧
      (∀ a, M.mem a γ ↔ M.mem a Y ∧ M.IsOrdinal a) ∧
      ∃ ny : Nonempty {y // M.mem y Y}, (rt_model_l Y ny).Models ZFC) ∧
    (∀ {α T Q G H}, Co_trans_history_d Z ω z c κ J α T Q G H → M.mem γ α →
      ∃ f, It_map_d G z γ f ∧ Rd_entry_d κ γ f) ∧
    ∀ {α T Q G H i a Y R₁}, Co_trans_history_d Z ω z c κ J α T Q G H → M.mem i α → M.mem i γ →
      Rd_entry_d i a Q → Smem_d I a Y R₁ → M.TransitiveSet Y →
      ∃ β, M.IsOrdinal β ∧ M.mem β γ ∧ ∀ y, M.mem y β ↔ M.mem y Y ∧ M.IsOrdinal y

/-- 原实码在此层解出同一根，统一比较任意真实历史。 -/
theorem cl_root_point_l {ω Ω z c X R κ J P x S γ Y : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (code : Rc_read_d I ω x c) (trS : M.TransitiveSet S) (xS : M.mem x S) (smallS : M.CardinalLessOrEqual I S ω)
    (γΩ : M.mem γ Ω) (lev : Ja_value_d S γ Y) (cut : ∀ a, M.mem a γ ↔ M.mem a Y ∧ M.IsOrdinal a)
    {ny : Nonempty {y // M.mem y Y}} (native : (rt_model_l Y ny).Models ZFC) :
    Cl_root_point_d CM ω z c κ J S γ := by
  let kp := ZF.modelsKP Z
  let k := ZF.models_kpi_l Z
  have oγ := hΩ.1.mem γΩ
  have smallγ := (hΩ.2 γ oγ).mp γΩ
  have tr := ja_transitive_l S k trS lev
  let N := rt_model_l Y ny
  let nZ := ZFC.models_zf_l native
  let nK := ZF.modelsKP nZ
  have lim : M.IsLimitOrdinal γ := by
    refine ⟨oγ,?_,?_⟩
    · obtain_dep ⟨q,emp⟩ := KP.exists_empty nK
      have oq : N.IsOrdinal q := Structure.IsOrdinal.of_no_members emp
      exact ⟨q.val,(cut q.val).mpr ⟨q.property,(rt_ordinal_iff_l tr ny kp q).mp oq⟩⟩
    · intro a ha
      let b : N.Domain := ⟨a,((cut a).mp ha).1⟩
      obtain_dep ⟨u,ou,succ⟩ := KP.ordinal_successor_l nK ((rt_ordinal_iff_l tr ny kp b).mpr (oγ.mem ha))
      exact ⟨u.val,(cut u.val).mpr ⟨u.property,(rt_ordinal_iff_l tr ny kp u).mp ou⟩,succ.predecessor_mem⟩
  have height a (oa : M.IsOrdinal a) : M.mem a Y ↔ M.mem a γ :=
    ⟨fun h => (cut a).mpr ⟨h,oa⟩,fun h => ((cut a).mp h).1⟩
  have sub := hΩ.1.transitive γ γΩ
  refine ⟨lim,⟨Y,lev,ja_countable_l CM hw trS oγ smallS smallγ lev,cut,ny,native⟩,?_,?_⟩
  · intro α T Q G H hist h
    exact cl_relative_critical_l CM wf hw zero root iter code xS trS smallS oγ smallγ lev native height hist h lim sub
  · intro α T Q G H i a D R₁ hist hi ig edge dst trD
    exact cl_relative_stage_below_l CM wf hw zero root iter code xS trS smallS oγ smallγ lev native height hist hi lim ig sub edge dst trD

/-- 同一个原根确定一份全长度蓝图及实际连续枚举。每个枚举点固定临界像，
    每个更高枚举点严格界定低行的整体序数高度。 -/
theorem cl_root_critical_club_l {ω Ω z c X R κ J P m : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (meas : Measurable_d I m)
    (root : Co_row_d Z ω c X R κ J P) (size : M.CardinalLessOrEqual I X ω)
    (iter : Co_iterable_d Z ω Ω z c κ J) :
    ∃ x B S Δ C j, Rc_read_d I ω x c ∧ (∀ y, M.mem y B ↔ y = x) ∧ Tc_d B S ∧
      Cr_long_d CM ω B (fun a => M.mem a Δ) ∧
      Cr_sharp_at_d Z ω B Ω Δ C j ∧
      M.IsSetBijectionFromTo I j Ω C ∧ M.IsNormalOrdinalSequence I j Ω ∧ Oc_club_d Ω C ∧
      ∀ γ, M.mem γ C → Cl_root_point_d CM ω z c κ J S γ := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨x,B,S,code,single,tc,smallS⟩ := cl_root_real_seed_l CM hw root.transitive root.model.1 size
  obtain_dep ⟨f,id⟩ := ZF.exists_identityBijection Z I ω
  have inf : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I Z hw,⟨f,id.1⟩⟩
  have reg := ZFC.hartogs_regular_l I CM hw inf hΩ
  have ωΩ := cl_omega_below_hartogs_l kp hw hΩ
  obtain_dep ⟨w,_,hw₀,wm,_⟩ := meas.2
  have eq := Z.1.eq_of_same_members w ω (fun a => ⟨hw₀.2 ω hw.1 a,hw.2 w hw₀.1 a⟩)
  have ωm : M.mem ω m := eq ▸ wm
  have Ωm : M.MemberSubset Ω m := by
    rcases hΩ.1.trichotomy Z.1 meas.1.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp Ω m) with h | h | h
    · exact fun a ha => (h a).mp ha
    · exact meas.1.1.transitive Ω h
    · exact (ZF.cardinal_not_le_member_l I Z (meas.regular_l I Z).isCardinal ωm ((hΩ.2 m meas.1.1).mp h)).elim
  obtain_dep ⟨Δ,_,C,j,_,_,long,sharp,_,_,jb,norm,club,_,_,_,_,_,_,_,_,_,_,_,levels⟩ :=
    cl_real_collapse_l CM hw (wf.apply ω) (rc_read_binary_l Z code) single tc meas reg ωΩ Ωm
  have xS := tc.1 B tc.2.1 x ((single x).mpr rfl)
  refine_pack ⟨x,B,S,Δ,C,j,code,single,tc,long,sharp,jb,norm,club,?_⟩
  intro γ hγ
  obtain_dep ⟨Y,lev,cut,ny,native⟩ := levels γ hγ
  exact cl_root_point_l CM wf hw hΩ zero root iter code tc.1 xS smallS (club.1.1 γ hγ) lev cut native

end YesMetaZFC.SetTheory.Pmax
