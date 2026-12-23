import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumEquality

/-! # 纯理论第零行的投射识别
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i y A n h D p v α E B T ρ τ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

/-- 在界 i 上能对每个参数取完整一级理论时，第一投射严格高于 i。 -/
theoremₛ Ra_pr1_d.above_tables_l (pr : Ra_pr1_d k ω c X ρ)
    (oi : M.IsOrdinal i) (ix : M.mem i X)
    (tables : ∀ p, M.mem p X → ∃ T, M.mem T X ∧ Ra_mc_d k ω c X i p T) : M.mem i ρ := by
  haveₛ⟨D,base⟩ := rth_base_l Z ω c X X
  have full : Rth_full_d X D i := by
    intro p px
    haveₛ⟨T,tx,tab⟩ := tables _ px
    exact ⟨T,tx,base.read_l.mpr ⟨ix,px,tx,tab⟩⟩
  haveₛ⟨E,miss,def'⟩ := pr.2.1
  rcases KP.ordinal_trichotomy_l k oi pr.1 with eq | lt | gt
  · subst ρ
    exact (miss (base.separate_l Z hw oa lx hs cl oi ix full ix (fun _ h => h) def')).elim
  · exact lt
  exact (miss (base.separate_l Z hw oa lx hs cl oi ix full (ja_value_trans_l K lx _ ix _ gt)
    (oi.transitive _ gt) def')).elim

/-- 一张投射超过 ω 的第零行，投射就是原生一级存在投射。 -/
theoremₛ Rth_level_d.first_l (ht : Ra_height_d θ X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (lev : Rth_level_d k ω c X θ n D ρ) (zero : Num_d 0 n) (wr : M.mem ω ρ) :
    Ra_pr1_d k ω c X ρ := by
  haveₛ⟨τ,pr,_⟩ := ra_pr1_exists_l Z hw hs (ja_value_trans_l K lx)
  have full := lev.unfold_l.2.1.2 _ wr
  have base := lev.zero_l zero
  haveₛ⟨p,px⟩ := hs.1.2.1
  haveₛ⟨_,_,hit⟩ := full _ px
  have wx := ((ht ω).mp (base.read_l.mp hit).1).1
  have wt := pr.above_tables_l Z hw oa lx hs cl (hw.isOrdinal k) wx (fun y yx => by
    haveₛ⟨T,tx,ty⟩ := full _ yx
    exact ⟨T,tx,(base.read_l.mp ty).2.2.2⟩)
  exact (lev.first_eq_l Z hw oa lx hs cl old pr wt ht zero).symm ▸ pr

end YesMetaZFC.SetTheory.InnerModel
