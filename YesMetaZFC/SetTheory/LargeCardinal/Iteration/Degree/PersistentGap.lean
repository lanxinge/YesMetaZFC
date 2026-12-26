import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ProjectionJump

/-! # 反向定位补回原缺表的实际箭头
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R j γ f g P i y a b A V n t H D q p u : M.Domain}
variable {E B Q T U W G ρ σ θ K C l : M.Domain}

variable (l : M.Models KP) in
/-- i 站的界 ρ 在后站准确取像，但 p 的像在该界已经有表。 -/
set_predicate Ild_gained_d / ild_gained_m (ω G H P n i ρ p) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ t U C g c R θ D σ j q T, Ild_row_d(ω,H,P,n,t,U,C,g,c,R,θ,D,σ) ∧
    It_map_d(G,i,t,j) ∧ rd_entry0_sat_l(ρ,σ,j) ∧ rd_entry0_sat_l(p,q,j) ∧ Rth_at_d(D,σ,q,T)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

/-- 若极限投射越界，某站在本行投射处的任意缺表都会被后站补回。
结论同时给出一份真实缺失的参数，投射为全高度的站不会被误选。 -/
theoremₛ Ild_jump_d.gain_l (hw : M.IsOmega ω) (jump : Ild_jump_d k ω G H P n) :
    ∃ i X A f c R θ D ρ, Ild_row_d k ω H P n i X A f c R θ D ρ ∧ M.mem ρ θ ∧
      Ild_aligned_d k ω G H P n i ρ ∧ (∃ p, M.mem p X ∧ ∀ T, ¬ Rth_at_d D ρ p T) ∧
      ∀ p, M.mem p X → Ild_gained_d k ω G H P n i ρ p := by
  haveₛ⟨i,X,A,f,c,R,θ,D,ρ,y,row,rt,ry,aligned,all⟩ := jump
  haveₛ⟨_,oa,lx⟩ := (sys.leg row.1).1
  have ot := (row.2.2.1.nonempty_limit_l Z oa lx ((row.2.2.1 _).mp rt).1).1
  haveₛ⟨p,px,T,tab,miss⟩ := row.2.2.2.missing_l Z hw ot rt
  refine ⟨i,X,A,f,c,R,θ,D,ρ,row,rt,aligned,⟨p,px,fun V hit => ?_⟩,?_⟩
  · haveₛ⟨_,_,vx,read⟩ := (row.2.2.2.entry_l Z hw ot).mp hit
    exact miss (read.unique_l Z hw ot tab ▸ vx)
  intro a ax
  haveₛ⟨t,U,C,g,u,Q,γ,E,σ,j,b,q,W,later,edge,rb,aq,hit⟩ :=
    all _ _ _ _ _ _ _ _ _ _ row ry a ax
  have rs := aligned _ _ _ _ _ _ _ _ _ _ later edge
  have fn := (sys.arrow_l Z row later edge).inject.1
  have eq : b = σ := by chaseₛ
  exact ⟨t,U,C,g,u,Q,γ,E,σ,j,q,W,later,edge,rs,aq,eq ▸ hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
