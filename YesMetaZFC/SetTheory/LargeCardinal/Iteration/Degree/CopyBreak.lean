import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyMismatch

/-! # 模型内部的首个复制失败点 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d f P i x a b r A V t H D F p : M.Domain}
variable {u α β m E B L Q s T U W G N ρ σ π O C : M.Domain}
variable {τ v q y l κ : M.Domain}
variable {D' G' H' N' O' P' R' T' i' u' α' β' : M.Domain}

/-- 若复制失败，指出首个失败站 t、具体的表及其像。起点以后的失败还给出
实际操作和所有可选前驱被拒绝的原因。 -/
def Ilc_failure_d (l : M.Models KP) (ω m T N O G R P i T' O' G' R' P' L : M.Domain) : Prop :=
  ∃ t v τ, M.mem t N ∧ Ilc_link_d L t v τ ∧ Ilc_miss_d l ω O P O' P' m t v τ ∧
    (∀ r, M.mem r N → M.mem r t → Ilc_good_d l ω O P O' P' L m r) ∧
    (t = i ∨ ∃ r X A U C f d κ F, M.mem r N ∧
      Itp_edge_d l ω T O G R P r t X A U C f d κ F ∧ ¬ Itp_covered_d T N O G t ∧
      ∀ s π, Ilc_link_d L r s π → Ilc_obstacle_d l ω T' O' G' R' P' d κ s v π τ)

private theoremₛ ilc_miss_l {l : M.Models KP} (bad : ¬ Ilc_good_d l ω O P O' P' L m t) :
    ∃ v τ, Ilc_link_d L t v τ ∧ Ilc_miss_d l ω O P O' P' m t v τ := by
  refine Classical.byContradiction fun no => bad ?_
  intro v τ link U C u H β a V E u' H' β' b D ρ D' σ lev row x y p q Q W xy pq qw hit
  exact Classical.byContradiction fun fail => no
    ⟨v,τ,link,U,C,u,H,β,V,E,u',H',β',D,ρ,D',σ,a,b,lev,row,x,y,p,q,Q,W,xy,pq,qw,hit.1,hit.2,fail⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ r e, Rd_entry_d r e O → It_mem_d I e)
variable (hw : M.IsOmega ω)
    (one : Ili_tree_d k ω α T O G P) (two : Ili_tree_d k ω α' T' O' G' P')
    (src : Ilc_path_d k ω m T N O G P i) (dst : Ilc_path_d k ω m T' N' O' G' P' i')
    (raw : Ilc_raw_d k N O G N' O' G' L)
    (small : Ilc_small_d k O P O' P' N L)
    (old : ¬ Ili_mismatch_d k ω T N O G R P m)
    (new : ¬ Ili_mismatch_d k ω T' N' O' G' R' P' m)
include CM tree models hw one two src dst raw small old new

/-- 不对模型内部的站号作外部归纳。分离出所有失效站，再取隶属极小元。
极限和填充均由旧代表覆盖，故首个新失败只能发生在真正的后继操作。 -/
theoremₛ Ilc_raw_d.induct_l :
    (∀ r, M.mem r N → Ilc_good_d k ω O P O' P' L m r) ∨ Ilc_failure_d k ω m T N O G R P i T' O' G' R' P' L := by
  letₛ B := ⟪t ∈ N | ¬ Ilc_good_d(ω,O,P,O',P',L,m,t)⟫
  by_cases bad : ∃ t, M.mem t B
  case neg =>
    exact .inl (fun t tn =>
      Classical.byContradiction fun fail => bad ⟨t,(hB t).mpr ⟨tn,fail⟩⟩)
  haveₛ⟨t,tb,least⟩ := KP.mem_minimal_exists_d k bad
  haveₛ⟨tn,fail⟩ := (hB t).mp tb
  haveₛ⟨v,τ,link,miss⟩ := ilc_miss_l fail
  have before r (rn : M.mem r N) (rt : M.mem r t) : Ilc_good_d k ω O P O' P' L m r :=
    Classical.byContradiction fun no => least r ((hB _).mpr ⟨rn,no⟩) rt
  refine .inr ⟨t,v,τ,tn,link,miss,before,?_⟩
  have it := src.below t tn
  rcases tree.diagram.order.forward _ _ it with eq | lt
  · exact .inl eq.symm
  have uncovered : ¬ Itp_covered_d T N O G t := fun cov =>
    fail (raw.covered_l Z hw one two src dst small tn lt cov before)
  have grow := tree.growth_l CM models P src.start src.between tn it lt
  haveₛ⟨r,X,A,U,C,f,d,κ,F,rn,_,edge⟩ := grow.resolve_left uncovered
  exact .inr ⟨r,X,A,U,C,f,d,κ,F,rn,edge,uncovered,fun _ _ left =>
    miss.obstacle_l Z hw one two src dst raw small old new rn tn left link edge (before _ rn edge.pred.1)⟩

end YesMetaZFC.SetTheory.LargeCardinal
