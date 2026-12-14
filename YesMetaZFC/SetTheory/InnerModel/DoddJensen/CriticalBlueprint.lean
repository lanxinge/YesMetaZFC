import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalStationary
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalIndiscernibles

/-! # 同一张内部蓝图在 K 与背景中的解释

由齐化得到的平稳集属于 K 且含有背景闭无界集。在它与自复制图的
共同闭无界集上，所有有限公式都读取 K 中原先的那一张蓝图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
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


open Ideal

/-- 同一组任务和同一张蓝图既在 K 内由平稳集读出，也适用于背景中全部内部有限列。 -/
def Dj_shared_bp_d (z : M.Models ZF) (w : M.IsOmega ω) (v R o r A : (dj_core_model_l z ω).Domain) : Prop :=
  let J' := kp_pair_l (ZF.modelsKP (dj_core_zf_l z w))
  let I' := kp_pair_l (ZF.modelsKP z)
  ∃ c S H T N : (dj_core_model_l z ω).Domain, Smem_d J' c R S ∧ Oc_stationary_d v H ∧
      Mc_indiscernible_d J' o c R A A H ∧ Bp_set_d J' o c R A A H T N ∧
      (∃ C₀ Q₀ L P G α F, Mc_family_d (ZF.modelsKP (dj_core_zf_l z w)) o v c R A A C₀ Q₀ L P G T α F) ∧
      Mc_indiscernible_d I' ω c.val R.val A.val A.val H.val ∧
      Bp_set_d I' ω c.val R.val A.val A.val H.val T.val N.val ∧
      ∃ E, Oc_club_d v.val E ∧ M.MemberSubset E H.val ∧ (∀ i, M.mem i E → M.mem r.val i) ∧
        Mc_shift_d I' ω c.val R.val A.val A.val E

namespace Dj_break_d
variable {Q a X : M.Domain} {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (sq : M.IsCartesianProduct I Q d.val d.val) (bound : ∀ z, M.mem z U → M.MemberSubset z d.val)
  (cut : Dj_cutoff_d k ω d.val U V b Y) (br : Dj_break_d k ω d.val Q U a X V)
  (cc : Dj_cc_d ω d.val V)
include hw wk card sq bound cut br cc

variable {μ : M.Domain} {v R o r A : D.Domain} (wm : M.mem ω μ) (size : M.CardinalLessOrEqual I Y μ)
  (reg : M.IsRegularCardinal I v.val) (ho : D.IsOmega o) (vr : V_d J v R)
  (mr : μ = r.val ∨ M.mem μ r.val) (rv : M.mem r.val v.val) (lr : M.IsLimitOrdinal r.val)
  (ar : V_d J r A)
include wm size reg ho vr mr rv lr ar

theoremₛ blueprint_l :
    Dj_shared_bp_d Z hw v R o r A := by
  have im := dj_core_inner_l Z ω
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have wo : M.IsOmega o.val := eq.symm ▸ hw
  have mv := mr.elim (fun e => e.symm ▸ rv) (reg.isCardinal.1.transitive r.val rv _)
  have wv := reg.isCardinal.1.transitive μ mv ω wm
  have ov : D.mem o v := Eq.mpr (congrArg (fun w => M.mem w v.val) eq) wv
  have av := ZF.v_mem_l J W ar vr rv
  obtain_dep ⟨c, S, model⟩ := smdl_membership_l J W ⟨A, av⟩
  have m : Smem_d J c R S := model
  obtain_dep ⟨H, stat, ind, E₀, c₀, sub⟩ :=
    br.stationary_l C hw wk card sq bound cut cc mv wv size reg ho vr av c A
  obtain_dep ⟨C₀, Q₀, L, P, G, T, α, F, fam⟩ := mc_family_exists_l W ho v c R A A
  obtain_dep ⟨N, bp⟩ := bp_exists_l J W o c R A A H T
  have rg := (br.cardinal_l C hw wk card sq bound cut cc (reg.isCardinal.1.mem mv) size mv wv reg.isCardinal).1
  have big : ¬ D.CardinalLessOrEqual J H o := by
    intro sm
    obtain_dep ⟨a, av', bd⟩ := (ZF.small_subset_bounded_l J W rg stat.1 ov sm).exists_bound
    obtain_dep ⟨B, cb, tail⟩ := oc_tail_club_l l rg.isLimitOrdinal av'
    obtain_dep ⟨x, xh, xb⟩ := stat.2 B cb
    have ax := ((tail x).mp xb).2
    exact KP.mem_irrefl_d l x ((bd x xh).elim (fun eq => eq.symm ▸ ax)
      ((rg.isCardinal.1.mem (stat.1 x xh)).transitive a ax x))
  obtain_dep ⟨δ, g, card', od, fn, inc⟩ := dj_uncountable_seq_l W ho rg.isCardinal.1 stat.1 big
  obtain ⟨outer, fixed⟩ := bp_full_image_l W Z Subtype.val im.inj im.full ho wo m.1
    (v_transitive_l J vr A av) av rg.isCardinal.1 stat.1
    (fun x hx => ZF.v_ordinal_mem_l J W vr (stat.1 x hx)) fam bp ind fn inc (card'.1.transitive o od)
  rw [eq] at outer fixed
  obtain_dep ⟨E₁, c₁, high, shifts⟩ := br.shifts_l C hw wk card sq bound cut cc wm size reg vr mr rv lr ar
    (image_smem_l Subtype.val im.inj im.full l k m)
  obtain_dep ⟨E, ce, both⟩ := oc_inter_club_l I Z hw wv reg c₀ c₁
  have keep x xe := ((both x).mp xe).2
  refine ⟨c, S, H, T, N, m, stat, ind, bp, ⟨C₀, Q₀, L, P, G, α, F, fam⟩, fixed, outer,
    E, ce, fun x xe => sub x ((both x).mp xe).1, fun i ie => high i (keep i ie), ?_⟩
  intro x y xe ye xy
  obtain_dep ⟨f, map, move, aa, fix, outside⟩ := shifts x y (keep x xe) (keep y ye) xy
  exact ⟨f, map, move, aa, fix, fun z ze => outside z (keep z ze)⟩

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
