import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportReduction
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 良基低层与下降列的逐项逃逸
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e j d f g P i x y r z t h H D F q p u β m : M.Domain}
variable {L Q s T G G₀ K C Q₀ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 若低层商良基，任何下降列的任一项都不能在正条件上被低层集合界住。
否则在所有与列中某项等价的低层名字中取极小元，用下一项再向下降一步。 -/
theoremₛ Ew_raw_d.avoid_l (hw : M.IsOmega ω)
    (lv : InnerModel.Ja_value_d D β H) (src : Eg_source_d ω d H)
    (sections : ∀ f, M.mem f P → Ra_closed_d f H)
    (base : Ew_source_d k ω d L H F)
    (low : Ew_raw_d ω d L H H F G₀ Q₀) (wf : Wf_rel_d G₀ Q₀)
    (raw : Ew_raw_d ω d L P X F G Q) (fn : Fn0_d ω G g) (desc : Wf_desc_d Q g)
    (ip : Rd_entry_d i p g) (ch : M.mem C H) :
    ¬ Ew_big_d ω d L F (fun e => ∀ x, Ew_value_d d L p e x → M.mem x C) := by
  intro bound
  obtainₛ T,read := ⟪r ∈ G₀ | ∃ j ∈ ω, ∃ s ∈ G, rd_entry0_sat_l(j,s,g) ∧
    ew_cmp_sat_l[true] (ω,d,L,F,s,r)⟫
  obtain ⟨iw,pg⟩ := fn.bound_l ip
  haveₛ⟨q,nq,pq⟩ := ((raw.node p).mp pg).reduce_l Z src sections base ch bound
  haveₛ⟨r,rt,least⟩ := wf T (fun _ h => ((read _).mp h).1)
    ⟨q,(read _).mpr ⟨(low.node _).mpr nq,i,iw,p,pg,ip,pq⟩⟩
  haveₛ⟨rg,j,jw,s,sg,js,sr⟩ := (read _).mp rt
  haveₛ⟨m,next,mw⟩ := hw.1.2 _ jw
  haveₛ⟨t,tg,mt⟩ := fn.2.1 _ mw
  have ts := ((raw.edge _ _).mp (desc _ _ _ _ next js mt)).2.2
  have tr : Ew_cmp_d false ω d L F t r := by
    have both := ((ew_cmp_iff_l false).mp ts).and_l Z base hw ((ew_cmp_iff_l true).mp sr)
    apply (ew_cmp_iff_l false).mpr
    refine both.mono_l fun e fe h x y tx ry => ?_
    haveₛ⟨z,_,sz,_⟩ := ((raw.node _).mp sg).value_l k fe
    have eq : z = y := h.2 _ _ sz ry
    exact eq ▸ h.1 _ _ tx sz
  have nt := (raw.node _).mp tg
  haveₛ⟨u,nu,tu⟩ := nt.below_l Z src sections base lv ((low.node _).mp rg) tr
  have ug := (low.node _).mpr nu
  exact least u ((read _).mpr ⟨ug,m,mw,t,tg,mt,tu⟩)
    ((low.edge _ _).mpr ⟨ug,rg,nt.left_l Z tu base hw tr⟩)

end YesMetaZFC.SetTheory.LargeCardinal
