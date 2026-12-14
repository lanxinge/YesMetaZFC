import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalRankMap

/-! # 任意两个迭代临界点所截取的 K 秩层之间初等

在临界点以下箭头逐点恒等，整个秩层则被映到下一个秩层。
将公式的量词限制到该集合后，只需过渡箭头的有界初等性。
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

theoremₛ rank_data_l {i T P} {r R}
    (p : Dj_iterate_d k d.val Y V i r.val T P) (rank : V_d J r R) :
    M.mem R.val T ∧ Dj_rank_inside_d r.val R.val ∧
      ∀ B, M.mem B T → Dj_rank_outside_d r.val R.val B := by
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber W J r
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W (next.isCardinal W J)
  obtain ⟨reg, strong, eq, _⟩ := br.stage_l C hw wk card sq bound cut cc p next hh
  have wr := (br.stage_cut_l C hw wk card sq bound cut cc p next).1
  obtain ⟨inside, collect⟩ := dj_rank_test_l C hw wr reg strong rank
  have rh := dj_inaccessible_mem_l C hw wr reg strong next hh rank
  subst T
  exact ⟨rh, inside, fun B bh => collect B (H.property.transitive_l Z bh)⟩

theoremₛ rank_arrow_l {i j T P B N} {r u R S} (ij : M.mem i j)
    (p) (q : Dj_iterate_d k d.val Y V j u.val B N)
    (lr : V_d J r R) (ls : V_d J u S) :
    ∃ f, Dj_base_d k r.val T P u.val B N f ∧ Rd_entry_d R.val S.val f ∧
      ∀ x, D.mem x R → Rd_entry_d x.val x.val f := by
  obtain ⟨rt, ri, ro⟩ := br.rank_data_l C hw wk card sq bound cut cc p lr
  obtain ⟨sb, si, so⟩ := br.rank_data_l C hw wk card sq bound cut cc q ls
  obtain_dep ⟨_, _, _, _, _, _, c, L, e, F, f, h, s, t, leg⟩ := p.arrow_l Z ij q
  have vy : M.MemberSubset V Y := fun x xv => (cut.trace.1 x xv).1
  have src := (h.trace_model_l Z vy s).2
  have dst := (h.trace_model_l Z vy t).2
  have m := (h.elementary_l Z).arrows i j f c T P L e B N F leg s.2.2.1 t.2.2.1 src dst
  obtain_dep ⟨_, _, lt⟩ := p.stage_l.level
  obtain_dep ⟨_, _, lb⟩ := q.stage_l.level
  have base : Dj_base_d k r.val T P u.val B N f :=
    ⟨p.stage_l.level, ja_value_trans_l K lb, ⟨c, L, e, F, src, dst, m.s0_l I⟩, h.critical i j f _ _ leg s.1 t.1⟩
  have rs := base.rank_l Z q.stage_l.level (h.cofinal_l Z hw leg s t) rt sb ri si ro so
  refine ⟨f, base, rs, ?_⟩
  intro x xr
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨W', rank⟩ := ZF.v_exists_l I Z p.stage_l.ordinal
  have xw := (rk_image_mem_l W Z Subtype.val im.inj im.full lr rank x).mp xr
  exact (h.low_rank_l Z leg s t (.inr rfl) rank x.val xw).2 (ja_value_trans_l K lt R.val rt x.val xr)

theoremₛ rank_agree_l {i j T P B N} {r u R S} (ij p q lr ls)
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (ρ : Env D n) (par : ∀ i, D.mem (ρ.bound i) R) :
    Lr_env_d R ρ.free φ ρ.bound ↔ Lr_env_d S ρ.free φ ρ.bound := by
  obtain_dep ⟨f, base, rs, fix⟩ := br.rank_arrow_l C hw wk card sq bound cut cc ij p q lr ls
  let e := fun i : Fin n => (Definitional.Term.bound i.succ : Term (n+1))
  let ψ := lr_rel_m φ .newest e
  have delta : ψ.IsDelta0 := lr_rel_delta_l ..
  have closed : ψ.FreeClosed := lr_rel_closed_l φ cl .newest e rfl (fun _ => rfl)
  let v : D.Domain → M.Domain := Subtype.val
  let env (A : D.Domain) := image_env_l (M := D) (N := M) v (ρ.push A)
  have im := dj_core_inner_l Z ω
  have sat (A : D.Domain) : Formula.satisfies (env A) ψ ↔ Lr_env_d A ρ.free φ ρ.bound :=
    (delta0_image_l v im.inj im.full delta (ρ.push A)).symm.trans
      (lr_rel_open_sat_l φ (ρ.push A) e .newest)
  have same := base.delta_l Z delta closed (env R) (env S)
    (Fin.cases rs (fun i => fix (ρ.bound i) (par i)))
  exact (sat R).symm.trans (same.trans (sat S))

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
