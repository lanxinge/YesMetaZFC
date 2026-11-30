import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory

/-! # 沿整条原迭代收集根标记的成员截面 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
private set_predicate Il_cut_row_d / il_cut_row_m (Q G z H i d) in M using (kp_pair_l kp), kp.1 :=
  ⟪∃ c N R p m D S, rd_entry0_sat_l(i,c,Q) ∧ It_map_d(G,z,i,p) ∧ rd_entry0_sat_l(H,m,p) ∧
    ssub_sat_l(c,d,N,R,D,S) ∧ ∀ x, x ∈ D ↔ rd_entry0_sat_l(x,m,R)⟫

/-- 模型表沿原根箭头固定标记。读取任意行时恢复其完整诱导关系及全部成员。 -/
structure Il_cut_rows_d (I : kpair_convention_l.Interpretation M) (α Q G z H C : M.Domain) : Prop where
  models : M.IsSetFunction I C
  domain : M.IsDomainOf I α C
  read : ∀ i c N R f m d, Rd_entry_d i c Q → Smdl_d I c N R → It_map_d G z i f → Rd_entry_d H m f →
    Rd_entry_d i d C → ∃ D S, Ssub_d I c d N R D S ∧ ∀ x, M.mem x D ↔ Rd_entry_d x m R

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 原史的每个根箭头给出实际的标记像。一次替换收集全长小行表，即使原史末端不良基。 -/
theorem il_cut_rows_l {ω α T Q G z c N R H : M.Domain} (hw : M.IsOmega ω)
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (hz : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (src : Smdl_d I c N R)
    (nonempty : ∃ x, Rd_entry_d x H R) : ∃ C, Il_cut_rows_d I α Q G z H C := by
  let ρ : Env M 4 := ⟨fun i => [Q,G,z,H].get i,fun _ => H⟩
  let φ : BinarySchema 4 := {code := closedₛ il_cut_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  have sat i d : φ.denote ρ i d ↔ Il_cut_row_d kp Q G z H i d := readₛ il_cut_row_sat_l kp ..
  have zα := (diag.model_domain z).mpr ⟨c,root⟩
  have total i (hi : M.mem i α) : ∃ d, φ.denote ρ i d := by
    obtain ⟨b,B,W,ib,dst⟩ := diag.model_l Z hi
    obtain ⟨f,zf⟩ := il_root_map_l Z diag linear hz zα hi
    have ef := diag.elementary z i f c N R b B W zf root ib src dst
    obtain ⟨x,xH⟩ := nonempty
    have factors := src.2.2.2 x H xH
    obtain ⟨m,_,hm⟩ := ef.1.1.2.2 H factors.2
    obtain ⟨y,_,xy⟩ := ef.1.1.2.2 x factors.1
    have ym := (ef.relation_l I Z hw src dst xy hm).mp xH
    obtain ⟨D,d,S,sub,cut⟩ := il_cut_exists_l Z dst ⟨y,ym⟩
    exact ⟨d,(sat i d).mpr ⟨b,B,W,f,m,D,S,ib,zf,hm,sub,cut⟩⟩
  obtain ⟨W,bound⟩ := ZF.collection_exists_d Z φ ρ α total
  obtain ⟨C,fn,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := α) (Y := W) bound
  refine ⟨C,fn.1,fn.2.1,fun i b B V f m d ib dst zf hm id => ?_⟩
  obtain ⟨b',B',V',p,m',D,S,ib',zp,hm',sub,cut⟩ := (sat i d).mp (read i d id)
  have eb := diag.model_function.2 i b' b ib' ib
  subst b'
  obtain ⟨eB,eV⟩ := smdl_unique_l I sub.source dst
  subst B' V'
  rw [diag.map_unique_l Z zp zf] at hm'
  have em := (diag.elementary z i f c N R b B V zf root ib src dst).1.1.1.2 H m' m hm' hm
  exact ⟨D,S,sub,em ▸ cut⟩

/-- 过渡箭头送标记像到下一标记像；这是原迭代图的复合律。 -/
theorem il_cut_marker_comm_l (Z₀ : M.Models ZF) {ω α T Q G z H i j f g h x y w : M.Domain}
    (diag : It_diagram_d (kp_pair_l (ZF.modelsKP Z₀)) ω α T Q G)
    (zi : It_map_d G z i f) (zj : It_map_d G z j g) (ij : It_map_d G i j h)
    (hx : Rd_entry_d H x f) (hy : Rd_entry_d H y g) (xw : Rd_entry_d x w h) : w = y := by
  obtain ⟨c,N,R,zc,src⟩ := diag.model_l Z₀ (diag.order.bound z j (diag.map_bound_l Z₀ zj)).1
  obtain ⟨d,D,S,jd,dst⟩ := diag.model_l Z₀ (diag.order.bound z j (diag.map_bound_l Z₀ zj)).2
  exact (diag.elementary z j g c N R d D S zj zc jd src dst).1.1.1.2 H w y
    (diag.comp z i j f h g zi ij zj H x w hx xw) hy

end YesMetaZFC.SetTheory.Pmax
