import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 代表函数的逐点真值搬运

先在源层分离有界式的实际指标集。图同时搬运全体代表的共同值域界和这个
指标集，因而在目标层仍得到精确的逐点真值。大集判定随测度谓词一同搬运。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

/-- 有界初等图在实际代表函数族上保持几乎处处的有界真值。 -/
theorem dj_holds_copy_l (Z : M.Models ZF)
    {d Y B a e P V D X U c A R j : M.Domain}
    (oa : M.IsOrdinal a) (hy : Ja_value_d B a Y) (tx : M.TransitiveSet X)
    (hB : Sf_ultra_d Y d B) (hU : Sf_ultra_d X D U)
    (sy : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y B e P V)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e V c R j sy.2.1 sx.2.1)
    (dd : Rd_entry_d d D j) {n} {F F' : Fin n → M.Domain} (ff : ∀ i, Rd_entry_d (F i) (F' i) j)
    (φ : Formula 1 n) (hφ : φ.IsDelta0) (cφ : φ.FreeClosed) :
    Dj_holds_d B F φ ↔ Dj_holds_d U F' φ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have ty := ja_value_trans_l K hy
  have dY := g.inject.1.input_mem_of_pairMember dd
  have fY i := g.inject.1.input_mem_of_pairMember (ff i)
  obtain_dep ⟨W,wY,tw,_,fW,inside⟩ := dj_coord_enclosure_l Z oa hy dY F fY
  obtain_dep ⟨W',w'X,ww⟩ := g.inject.1.2.2 W wY
  have tw' := (g.transitive_l I k sy.2 sx.2 ty tx ww).mp tw
  have inW i x y (xy : Rd_entry_d x y (F' i)) :=
    (rd_entry_transitive_l tw' ((g.mem_l k sy.2 sx.2 (ff i) ww).mp (fW i)) xy).2
  let ρ : Env M (n+1) := ⟨Fin.cases W F,fun _ => d⟩
  let η : Env M (n+1) := ⟨Fin.cases W' F',fun _ => D⟩
  obtain_dep ⟨ψ,read⟩ := dj_point_schema_l k φ hφ cφ
  obtain_dep ⟨T,tY,hT⟩ := ja_separation_l Z oa hy dY ψ ρ (Fin.cases wY fY)
  obtain_dep ⟨T',t'X,tt⟩ := g.inject.1.2.2 T tY
  have sep := (g.separates_l I k sy.2 sx.2 ty tx ψ ρ η (Fin.cases ww ff) tt dd).mp hT
  have s x := (hT x).trans (and_congr_right fun _ => read ρ x (fun i y => inside x y i))
  have t x := (sep x).trans (and_congr_right fun _ => read η x (fun i y => inW i x y))
  have mark : M.mem T B ↔ M.mem T' U := (((ra_cut_iff_l.mp sy.1 T).trans (and_iff_right tY)).symm.trans
    ((g.pred_l k sy.2 sx.2 tt).trans ((ra_cut_iff_l.mp sx.1 T').trans (and_iff_right t'X))))
  exact (dj_large_trace_l hB tY s).symm.trans (mark.trans (dj_large_trace_l hU t'X t))

end YesMetaZFC.SetTheory.InnerModel
