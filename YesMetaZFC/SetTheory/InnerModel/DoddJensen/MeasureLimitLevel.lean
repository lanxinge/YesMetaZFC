import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitSigma
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation

/-! # 良基直极限的 Jensen 层识别

有限基运算和谓词截断在同一个原阶段取得见证。每个极限元素由某阶段进入，
其有限生成证书随投影传递；于是可用标准的宏层覆盖判据识别整个极限。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {I : kpair_convention_l.Interpretation M}
variable {Q G P Y V d W : M.Domain} (dst : Spred_d I d Y V W)
    (h : Dj_lim_access_d I Q G P Y V) (move : Dj_lim_s1transport_d I Q G P) (root : Dj_lim_node_m I Q P)
include dst h move root

theorem dj_lim_closed_l (k : M.Models KP) (ty : M.TransitiveSet Y)
    (tx : ∀ s : Dj_lim_node_m I Q P, M.TransitiveSet s.carrier)
    (closed : ∀ s : Dj_lim_node_m I Q P, Ra_closed_d s.pred s.carrier) : Ra_closed_d V Y := by
  refine ⟨?_, ?_⟩
  · intro op a b c ha hb hc t rt
    let v : Fin 3 → {z // M.mem z Y} := Fin.cases ⟨a, ha⟩ (Fin.cases ⟨b, hb⟩ (fun _ => ⟨c, hc⟩))
    obtain ⟨s, x, eq⟩ := dj_lim_params_l h root v
    let ρ : s.env_m 3 := ⟨x, fun _ => x 0⟩
    let η : Env (smdl_structure_l I (R := W) dst.1.2.1) 3 := ⟨v, fun _ => v 0⟩
    let φ := jc_rud_s op
    have body (r : Env M 3) t : φ.toUnarySchema.denote r t ↔ Rd_fun_d op (r.bound 0) (r.bound 1) (r.bound 2) t := by
      simp only [schema_read, φ, jc_rud_s, rd_graph_sat_l k]; rfl
    obtain_dep ⟨u, hu, ru⟩ := (closed s).1.exists_l k op (x 0).property (x 1).property (x 2).property
    have sat := (pr_exists_base_l I k s.stage (tx s) ρ φ).mpr ⟨u, hu, (body _ u).mpr ru⟩
    have tr := dj_lim_sigma_l (dst := dst) k h move (.existsE (.bounded (.pure φ.delta0)))
      (pr_base_closed_l _ φ.code.closed) s ρ η eq
    obtain_dep ⟨w, hw, rw'⟩ := (pr_exists_base_l I k dst ty η φ).mp (tr.mp sat)
    exact rd_fun_unique_l k.1 ((body _ w).mp rw') rt ▸ hw
  · intro a ha t ht
    obtain ⟨s, x, eq⟩ := dj_lim_params_l h root (fun _ : Fin 1 => ⟨a, ha⟩)
    let ρ : s.env_m 1 := ⟨x, fun _ => x 0⟩
    let η : Env (smdl_structure_l I (R := W) dst.1.2.1) 1 := ⟨fun _ => ⟨a, ha⟩, fun _ => ⟨a, ha⟩⟩
    obtain_dep ⟨u, hu⟩ := ra_cut_exists_l k s.pred (x 0).val
    have sat := (pr_exists_cut_l I k s.stage (tx s) ρ).mpr ⟨u, (closed s).2 _ (x 0).property u hu, hu⟩
    let p : Formula 1 1 := .existsE (pr_cut_m (.bound 1) .newest)
    have dp : Pr_sigma1_d p := .existsE (.bounded (.cut _ _))
    have cp : p.FreeClosed := pr_cut_closed_l _ _ rfl rfl
    have tr := dj_lim_sigma_l (dst := dst) k h move dp cp s ρ η eq
    obtain_dep ⟨w, hw, hw'⟩ := (pr_exists_cut_l I k dst ty η).mp (tr.mp sat)
    exact ra_cut_unique_l k.1 hw' ht ▸ hw

theorem dj_lim_level_l (Z : M.Models ZF) (ty : M.TransitiveSet Y)
    (levels : ∀ s : Dj_lim_node_m I Q P, Ra_level_d s.pred s.carrier) : Ra_level_d V Y := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨ω, hw, _⟩ := KPi.exists_omega_l K
  have tx (s : Dj_lim_node_m I Q P) : M.TransitiveSet s.carrier := by
    obtain_dep ⟨a, oa, hx⟩ := levels s
    exact ja_value_trans_l K hx
  have closed (s : Dj_lim_node_m I Q P) : Ra_closed_d s.pred s.carrier := by
    obtain_dep ⟨a, oa, hx⟩ := levels s
    exact ja_value_closed_l K oa hx
  refine_balance [ra_covered_level_l, dj_lim_closed_l]
  intro y hy
  obtain ⟨s, x, read⟩ := dj_lim_params_l h root (fun _ : Fin 1 => ⟨y, hy⟩)
  obtain_dep ⟨a, oa, hx⟩ := levels s
  let ρ : s.env_m 1 := ⟨x, fun _ => x 0⟩
  let η : Env (smdl_structure_l I (R := W) dst.1.2.1) 1 := ⟨fun _ => ⟨y, hy⟩, fun _ => ⟨y, hy⟩⟩
  have sat := pr_generation_total_l I Z hw s.stage oa hx ρ
  have tr := dj_lim_sigma_l (dst := dst) k h move pr_generation_sigma1_l pr_generation_closed_l s ρ η read
  balance [pr_generation_sound_l, tr.mp]

end YesMetaZFC.SetTheory.InnerModel
