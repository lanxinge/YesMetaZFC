import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyStation

/-! # 复制记录的内部真表判据 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f P i a b r A V h D p α : M.Domain}
variable {β m E B L s T U W G N ρ σ θ O q l : M.Domain}
variable {G' N' O' P' T' i' α' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
    (one : Ili_tree_d k ω α T O G P) (two : Ili_tree_d k ω α' T' O' G' P')
    (src : Ilc_path_d k ω m T N O G P i) (dst : Ilc_path_d k ω m T' N' O' G' P' i')
    (raw : Ilc_raw_d k N O G N' O' G' L)
    (small : Ilc_small_d k O P O' P' N L)
include Z hw one two src dst raw small

/-- 逐站的内部检验足以恢复实际递推条件。参数从源树取，不在复制记录中选参数。 -/
theoremₛ Ilc_raw_d.stage_l (rn : M.mem r N) (link : Ilc_link_d L r s j)
    (a : Ili_view_d k O P r X A c R θ) (b : Ili_view_d k O' P' s Y B e S β)
    (mw : M.mem m ω) (ok : Ilc_good_d k ω O P O' P' L m r) :
    ∃ p, Ilc_stage_d k ω m θ β p j a.2.2.1 b.2.2.1 := by
  have sn := raw.index rn link
  have ot := (one.data_l Z (src.inside_l Z one rn) a).2.2.2
  have ob := (two.data_l Z (dst.inside_l Z two sn) b).2.2.2
  haveₛ⟨D,ρ,lev⟩ := rth_level_exists_l Z hw ot c X m mw
  haveₛ⟨E,σ,out⟩ := rth_level_exists_l Z hw ob e Y m mw
  haveₛ⟨basis,p,px,gen⟩ := src.names rn a
  exact ⟨p,a.2.2.2,b.2.2.2,small rn link a b,basis,(dst.names sn b).1,px,D,ρ,E,σ,lev,out,
    ok _ _ link _ _ _ _ _ a _ _ _ _ _ b _ _ _ _ lev out,gen _ _ lev⟩

omit hw one two src dst raw small in
/-- 严格低于投射的界已有完整表，故沿枝的正向真表传递在这里自动双向。 -/
theoremₛ Ild_move_d.low_iff_l (lev : Rth_level_d k ω c X θ m D ρ)
    (out : Rth_level_d k ω e Y β m E σ)
    (inj : M.IsSetInjectionFromTo I f X Y) (move : Ild_move_d f D ρ E σ)
    (ab : Rd_entry_d a b f) (pq : Rd_entry_d p q f) (tv : Rd_entry_d T V f) :
    M.mem a ρ ∧ Rth_at_d D a p T ↔ M.mem b σ ∧ Rth_at_d E b q V := by
  haveₛ⟨low,send⟩ := move _ _ ab
  refine ⟨fun h => ⟨low.mp h.1,send _ _ _ _ pq tv h.2⟩,fun h => ⟨low.mpr h.1,?_⟩⟩
  haveₛ⟨W,wx,hit⟩ := lev.unfold_l.2.1.2 _ (low.mpr h.1) _ (inj.1.input_mem_of_pairMember pq)
  chaseₛ [inj] at W as ⟨U,_,wu⟩
  obtain rfl := out.single_l (send _ _ _ _ pq wu hit) h.2
  exact inj.2 _ _ _ wu tv ▸ hit

end YesMetaZFC.SetTheory.LargeCardinal
