import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyTable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyBreak

/-! # 实际区间上的正次数复制与首个失败判据 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j γ f P i a b r V t H D p α : M.Domain}
variable {β m E B J L Q s T W G N ρ σ π O τ v y : M.Domain}
variable {l : M.Domain}
variable {G' H' J' N' O' P' R' T' b' i' p' t' α' : M.Domain}

theoremₛ Ilc_miss_d.not_good_l {l : M.Models KP}
    (link : Ilc_link_d L t v τ) (miss : Ilc_miss_d l ω O P O' P' m t v τ) :
    ¬ Ilc_good_d l ω O P O' P' L m t := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,lev,row,_,_,_,_,_,_,xy,pq,qw,ar,hit,fail⟩ := miss
  exact fun ok => fail (ok _ _ link _ _ _ _ _ a _ _ _ _ _ b _ _ _ _ lev row
    _ _ _ _ _ _ xy pq qw ⟨ar,hit⟩)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ r e, Rd_entry_d r e O → It_mem_d I e)
    {a : Ili_view_d k O P t Y B e S β} {b : Ili_view_d k O' P' t' W E b' Q γ}
    (one : Ilc_run_d k ω α T J N O G R P i t m p Y B e S β a)
    (two : Ilc_run_d k ω α' T' J' N' O' G' R' P' i' t' m p' W E b' Q γ b)
    (raw : Ilc_raw_d k N O G N' O' G' L) (small : Ilc_small_d k O P O' P' N L)
include CM tree models one two raw small

/-- 已登记的两个实际区间只需从原始的有界交换方块开始。
极限图总存在且唯一。若它不保持末行，则在源中有第一处具体失败。
否则保留常值参数的像和下次复制所需的同一组条件。 -/
theoremₛ Ilc_run_d.decide_l :
    ∃ H H' f y π D ρ V σ, Ili_prefix_d J G t H ∧ Ili_prefix_d J' G' t' H' ∧
      It_map_d G i t f ∧ Rd_entry_d p y f ∧ Ilc_map_d k H P H' P' L Y W π ∧
      (∀ j, Ilc_map_d k H P H' P' L Y W j → π = j) ∧ Ra_delta_map_d k Y W π ∧
      Rth_level_d k ω e Y β m D ρ ∧ Rth_level_d k ω b' W γ m V σ ∧
      (Rth_lift_d π D ρ V σ ↔ ∀ r, M.mem r N → Ilc_good_d k ω O P O' P' L m r) ∧
      (Rth_lift_d π D ρ V σ ↔ ¬ Ilc_failure_d k ω m T N O G R P i T' O' G' R' P' L) ∧
      ((Rth_lift_d π D ρ V σ ∧ Spred_s1map_d I e S b' Q π a.2.2.1.1 b.2.2.1.1 ∧
        Ra_cards_d Y W π ∧ Ilc_stage_d k ω m β γ y π a.2.2.1 b.2.2.1) ∨
        Ilc_failure_d k ω m T N O G R P i T' O' G' R' P' L) := by
  have hw := tree.omega
  haveₛ⟨H,H',f,y,π,D,ρ,V,σ,pre,post,first,py,map,unique,delta,lev,row,test,done⟩ :=
    one.tail.limit_l Z hw one.tree two.tree two.tail one.old two.old raw small
  have split := raw.induct_l CM tree models hw one.tree two.tree one.path two.path small one.direct two.direct
  refine ⟨H,H',f,y,π,D,ρ,V,σ,pre,post,first,py,map,unique,delta,lev,row,test,test.trans ⟨?_,?_⟩,?_⟩
  · rintro good ⟨r,s,τ,rn,link,miss,_⟩
    exact miss.not_good_l link (good r rn)
  · exact split.resolve_right
  exact split.imp_left fun good => ⟨test.mpr good,done (test.mpr good)⟩

end YesMetaZFC.SetTheory.LargeCardinal
