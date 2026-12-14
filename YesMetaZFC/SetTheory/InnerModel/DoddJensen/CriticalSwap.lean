import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalReflection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCopyTail

/-! # 搬动一个背景基数而固定两侧参数

在共同的大正则阶段上取两尾段的复制图。其共尾性保持整个终端秩段，
其种子方程则固定后方所有以背景基数编号的临界点。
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
namespace Dj_break_d
variable {Q a X : M.Domain} {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (sq : M.IsCartesianProduct I Q d.val d.val) (bound : ∀ z, M.mem z U → M.MemberSubset z d.val)
  (cut : Dj_cutoff_d k ω d.val U V b Y) (br : Dj_break_d k ω d.val Q U a X V)
  (cc : Dj_cc_d ω d.val V)
include hw wk card sq bound cut br cc

variable {μ : M.Domain} {v R : D.Domain} (wm : M.mem ω μ) (size : M.CardinalLessOrEqual I Y μ)
include wm size

/-- 选一条公共闭无界集。它的成员以及高于 μ 的全部背景基数
都能作为复制图的移动点，较晚的这些点同时不动。 -/
theoremₛ swap_l (mv : M.mem μ v.val) (reg : M.IsRegularCardinal I v.val) (vr : V_d J v R) :
    ∃ T P E, Dj_iterate_d k d.val Y V v.val v.val T P ∧ Oc_club_d v.val E ∧
      ∀ i j A : D.Domain, M.mem μ i.val → M.mem i.val j.val → M.mem j.val v.val →
      (M.mem i.val E ∨ M.IsCardinal I i.val) → (M.mem j.val E ∨ M.IsCardinal I j.val) → V_d J i A →
      ∃ f, Dj_base_d k v.val T P v.val T P f ∧ Rd_entry_d R.val R.val f ∧ Rd_entry_d i.val j.val f ∧
        (∀ x, D.mem x A → Rd_entry_d x.val x.val f) ∧
        ∀ m, M.mem j.val m → M.mem m v.val → (M.mem m E ∨ M.IsCardinal I m) → Rd_entry_d m m f := by
  have ov := reg.isCardinal.1
  have wv := ov.transitive μ mv _ wm
  obtain_dep ⟨α, L, Q', G, H, B, s, rec, vv⟩ := cut.iterable.cardinal_fixed_l C hw wv reg.isCardinal mv size
  have h := (dj_history0_iff_l k).mp rec
  obtain_dep ⟨T, P, e, N, sv⟩ := h.at_index_l vv
  have atv : Dj_iterate_d k d.val Y V v.val v.val T P := ⟨α, L, Q', G, H, B, e, N, s, rec, sv⟩
  obtain_dep ⟨E₀, ce, fixed⟩ := h.fixed_club_l Z hw wv reg vv
  obtain_dep ⟨E₁, cf, re⟩ := oc_reindex_club_l C hw wv reg s
  obtain_dep ⟨E, club, both⟩ := oc_inter_club_l I Z hw wv reg ce cf
  have row m (mm : M.mem μ m) (mt : M.mem m v.val) (mc : M.mem m E ∨ M.IsCardinal I m) :
      Rd_entry_d m m H := by
    rcases mc with me | card'
    · exact fixed m ((both m).mp me).1
    exact (h.index_value_iff_l Z ((s m).mpr (.inl mt))).mp
      (cut.iterable.cardinal_fixed_l C hw (card'.1.transitive μ mm ω wm) card' mm size)
  refine ⟨T, P, E, atv, club, ?_⟩
  intro i j A mi ij jv ci cj ai
  have iv := ov.transitive j.val jv _ ij
  have mj := (ov.mem jv).transitive i.val ij _ mi
  obtain_dep ⟨_, _, _, _, si⟩ := h.at_index_l (row _ mi iv ci)
  obtain_dep ⟨_, _, _, _, sj⟩ := h.at_index_l (row _ mj jv cj)
  have ati := h.iterate_l Z si
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨S, rank⟩ := ZF.v_exists_l I Z (ov.mem iv)
  obtain_dep ⟨u, left, vu, lo⟩ := re _ iv
  obtain_dep ⟨w, right, vw, hi⟩ := re _ jv
  obtain_dep ⟨f, base, cof, move, fix, above⟩ :=
    h.tail_action_l Z (fun x xv => (cut.trace.1 x xv).1) si sj sv ij jv hw rank left right vu vw
  obtain ⟨rt, inside, outside⟩ := br.rank_data_l C hw wk card sq bound cut cc atv vr
  have rs := base.rank_l Z atv.stage_l.level cof rt rt inside inside outside outside
  refine ⟨f, base, rs, move, ?_, ?_⟩
  · intro x xa
    have ar := (br.rank_data_l C hw wk card sq bound cut cc ati ai).1
    obtain_dep ⟨_, _, lx⟩ := ati.stage_l.level
    exact fix x.val (ja_value_trans_l K lx A.val ar x.val xa)
      ((rk_image_mem_l W Z Subtype.val im.inj im.full ai rank x).mp xa)
  · intro m jm mn cm
    have om := ov.mem mn
    have mm := om.transitive j.val jm _ mj
    have im' := om.transitive j.val jm _ ij
    refine above m m mn ?_ ?_ (row m mm mn cm)
    · exact cm.elim (fun me => lo m im' ((both m).mp me).2)
        (fun card' => left.fixed_cardinal_l I C h.diagram.order.ordinal ((s m).mpr (.inl mn))
          hw (om.transitive μ mm ω wm) card' im')
    · exact cm.elim (fun me => hi m jm ((both m).mp me).2)
        (fun card' => right.fixed_cardinal_l I C h.diagram.order.ordinal ((s m).mpr (.inl mn))
          hw (om.transitive μ mm ω wm) card' jm)

variable {i j A : D.Domain} (mi : M.mem μ i.val) (ci : M.IsCardinal I i.val)
  (cj : M.IsCardinal I j.val) (ij : M.mem i.val j.val) (ai : V_d J i A)
include mi ci cj ij ai

/-- 固定较小的集合参数及较大的背景基数参数，可把 i 一致地替换为 j。 -/
theoremₛ exchange_l {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (ρ σ : Env D n)
    (args : ∀ h, (ρ.bound h = i ∧ σ.bound h = j) ∨
      (ρ.bound h = σ.bound h ∧
        (D.mem (ρ.bound h) A ∨ M.mem j.val (ρ.bound h).val ∧ M.IsCardinal I (ρ.bound h).val))) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨L, all⟩ := kp_finite_cover_l l (j :: (List.ofFn ρ.bound ++ List.ofFn σ.bound))
  obtain_dep ⟨a, E, lev, le⟩ := ZF.v_cover_l J W L
  have oa := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp (v_ordinal_l J lev)
  obtain_dep ⟨ν, _, _, high, _, reg, _⟩ := dj_club_above_l C hw oa Y
  let u : D.Domain := ⟨ν, dj_core_ordinal_l Z ν reg.isCardinal.1⟩
  have ou := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := u)).mpr reg.isCardinal.1
  obtain_dep ⟨B, rank⟩ := ZF.v_exists_l J W ou
  have eb := ZF.v_mem_l J W lev rank high
  have tr := v_transitive_l J rank
  have sub := tr L (tr E eb L le)
  have jn := ZF.v_ordinal_height_l W rank ((KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := j)).mpr cj.1)
    (sub _ (all _ (List.mem_cons_self ..)).2)
  have old h := sub (ρ.bound h) (all _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨h, rfl⟩)))).2
  have new h := sub (σ.bound h) (all _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨h, rfl⟩)))).2
  have mu := reg.isCardinal.1.transitive j.val jn μ (cj.1.transitive i.val ij μ mi)
  obtain_dep ⟨_, _, _, p, _, swap⟩ := br.swap_l C hw wk card sq bound cut cc wm size (v := u) mu reg rank
  obtain_dep ⟨f, base, bb, move, fix, late⟩ := swap i j A mi ij jn (.inr ci) (.inr cj) ai
  have read h : Rd_entry_d (ρ.bound h).val (σ.bound h).val f := by
    rcases args h with ⟨x, y⟩ | ⟨eq, cond⟩
    · rw [x, y]
      exact move
    rw [← eq]
    rcases cond with small | ⟨gt, card'⟩
    · exact fix _ small
    have org := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := ρ.bound h)).mpr card'.1
    exact late _ gt (ZF.v_ordinal_height_l W rank org (old h)) (.inr card')
  let ψ := lr_rel_m φ (.newest : Term (n+1)) (fun i => .bound i.succ)
  have delta : ψ.IsDelta0 := lr_rel_delta_l ..
  have closed : ψ.FreeClosed := lr_rel_closed_l φ cl .newest _ rfl (fun _ => rfl)
  let env (η : Env D n) := image_env_l (M := D) (N := M) Subtype.val (η.push B)
  have trans η : Formula.satisfies (η.push B) ψ ↔ Formula.satisfies (env η) ψ :=
    delta0_image_l Subtype.val im.inj im.full delta (η.push B)
  have same := base.delta_l Z delta closed (env ρ) (env σ) (Fin.cases bb read)
  have reflect := br.reflect_l C hw wk card sq bound cut cc (r := u) p rank φ cl
  exact (reflect ρ old).trans ((trans ρ).trans
    (same.trans ((trans σ).symm.trans (reflect σ new).symm)))

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
