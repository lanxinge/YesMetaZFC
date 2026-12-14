import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasurePowerBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffHereditary
import YesMetaZFC.SetTheory.HereditaryFunction

/-! # 截断层的临界点在 K 中正则且为强极限
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

namespace Dj_cutoff_d
variable {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (cut : Dj_cutoff_d k ω d.val U V b Y)
include hw wk card cut

/-- 定义域在 κ 中、各值都是 κ 子集时，整个 K 函数图都属于该层。 -/
theoremₛ graph_l {a f P} (ad : D.MemberSubset a d)
    (pd : ∀ x, D.mem x P → D.MemberSubset x d) (fn : D.IsSetFunctionFromTo J f a P) : M.mem f.val Y := by
  have im := dj_core_inner_l Z ω
  have cm := dj_core_zfc_l C hw
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun x => M.mem x d.val) eq) wk
  have inf : D.IsInfiniteCardinal J w d := ⟨card, ZF.exists_inclusionInjection W J (card.1.transitive w wd)⟩
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber W J d
  have dt := (next.2 d card.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have reg := ZFC.hartogs_regular_l J cm wo inf next
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W reg.isCardinal
  have yh := cut.hereditary_l C hw wk card next hh
  have dh := ZF.h_ordinal_l J W reg.isLimitOrdinal hh dt
  have incl := ZF.h_subsets_l J W reg.isLimitOrdinal hh dh
  have ph : D.MemberSubset P H := fun x xp => incl x (pd x xp)
  have fh := ZFC.h_function_l cm wo reg (next.1.transitive d dt w wd) hh (incl a ad) (fn.mono_target_l J ph)
  exact yh.symm ▸ (show M.mem f.val H.val from fh)

/-- κ 到某个小幂集的单射图遗传大小至多为 κ，故会出现在完整迹所在层。
在那里临界点的有界幂集估计已经排除了这种单射。 -/
theoremₛ strong_limit_l : D.IsStrongLimitCardinal J d := by
  have im := dj_core_inner_l Z ω
  have cm := dj_core_zfc_l C hw
  refine ⟨card, ?_⟩
  intro a ad P pow
  have no : ¬ D.CardinalLessOrEqual J d P := by
    rintro ⟨f, inj⟩
    have fy := cut.graph_l C hw wk card (fun _ h => h)
      (fun x xp i ix => card.1.transitive a ad i ((pow x).mp xp i ix)) inj.1
    have small x (xp : M.mem x P.val) : M.MemberSubset x a.val := fun i ix =>
      (pow ⟨x, P.property.transitive_l Z xp⟩).mp xp ⟨i, (P.property.transitive_l Z xp).transitive_l Z ix⟩ ix
    exact cut.iterable.no_power_l Z (fun x xv => (cut.trace.1 x xv).1) ad fy small
      (KP.kp_injection_image_l l k Subtype.val im.inj im.full inj)
  obtain_dep ⟨a, ca, _, bij⟩ := ZFC.cardinal_rep_l J cm P
  have lt : D.mem a d := by
    rcases KP.ordinal_trichotomy_l l ca.1 card.1 with eq | lt | gt
    · exact (no ⟨_, eq ▸ bij.1⟩).elim
    · exact lt
    · obtainₛ _, inc := ⟪d ↪ a⟫ using J via W, (ca.1.transitive _ gt)
      exact (no (ZF.exists_compositionInjection W J inc bij.1)).elim
  obtain_dep ⟨_, rev⟩ := ZF.exists_inverseBijection W J bij
  obtainₛ _, inc := ⟪a ↪ d⟫ using J via W, (card.1.transitive a lt)
  exact ⟨ZF.exists_compositionInjection W J rev.1 inc, fun eq =>
    (eq.symm W J).elim fun f h => no ⟨f, h.1⟩⟩

/-- 同一遗传小集合层也收进任何声称削低共尾度的短序列。 -/
theoremₛ regular_l : D.IsRegularCardinal J d := by
  have im := dj_core_inner_l Z ω
  have st := cut.iterable.stage_l Z
  have lim := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := d)).mpr st.limit_l
  refine ⟨card, lim.hasCofinalOrdinalSequence_self W J, ?_⟩
  rintro a ⟨f, seq⟩
  rcases KP.ordinal_trichotomy_l l card.1 seq.isIncreasing.1.1.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  exfalso
  have fn := seq.isSetFunctionFromTo
  have fy := cut.graph_l C hw wk card (card.1.transitive a gt) card.1.transitive fn
  have g := KP.kp_function_from_to_image_l l k Subtype.val im.inj im.full fn
  obtain_dep ⟨z, zd, small⟩ := st.bounded_l Z gt fy (fn0_of_function_l k g)
  let u : D.Domain := ⟨z, d.property.transitive_l Z zd⟩
  obtain_dep ⟨R, ran, un⟩ := seq.isLimit.2.2
  obtain_dep ⟨y, yr, zy⟩ := (un u).mp zd
  obtain_dep ⟨i, iy⟩ := (ran y).mp yr
  have yz := small i.val y.val (KP.kp_edge_image_l l k Subtype.val im.inj im.full iy)
  exact KP.mem_irrefl_d k z ((st.ordinal.mem zd).transitive _ yz z zy)

end Dj_cutoff_d

end YesMetaZFC.SetTheory.InnerModel
