import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyTerminal
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyMatching

/-! # 极限复制与起点的单站判据 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S j γ f P i a b r A V H D F p : M.Domain}
variable {α β m E B J L Q T U W G N ρ σ π O τ y : M.Domain}
variable {l δ : M.Domain}
variable {D' F' G' H' N' O' P' R' T' U' V' b' c' p' δ' : M.Domain}

/-- 两侧极限之间的实际复制图。只用起点的一次检验判定它是否搬运末行。
成功则给出可续做后继或极限的条件，失败则在起点给出未能搬运的表。 -/
def Ilc_comparison_d (l : M.Models KP) (ω m α J V F P V' F' P' L i p π : M.Domain)
    (a : Ili_view_d l V P α Y A e S β) (b : Ili_view_d l V' P' α W E b' Q γ) : Prop :=
  ∃ H H' f y D ρ D' σ, Ili_prefix_d J F α H ∧ Ili_prefix_d J F' α H' ∧
    It_map_d F i α f ∧ Rd_entry_d p y f ∧ Ilc_map_d l H P H' P' L Y W π ∧
    (∀ j, Ilc_map_d l H P H' P' L Y W j → π = j) ∧ Ra_delta_map_d l Y W π ∧
    Rth_level_d l ω e Y β m D ρ ∧ Rth_level_d l ω b' W γ m D' σ ∧
    (Rth_lift_d π D ρ D' σ ↔ Ilc_good_d l ω V P V' P' L m i) ∧
    ((Rth_lift_d π D ρ D' σ ∧ Spred_s1map_d (kp_pair_l l) e S b' Q π a.2.2.1.1 b.2.2.1.1 ∧
      Ra_cards_d Y W π ∧ Ilc_stage_d l ω m β γ y π a.2.2.1 b.2.2.1) ∨
      ∃ τ, Ilc_link_d L i i τ ∧ Ilc_miss_d l ω V P V' P' m i i τ)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : It_tree_d Z ω c α T O G R)
    (dst : It_tree_d Z ω c' α T' O' G' R')
    (sync : Ilc_parallel_d k ω α T O G R T' O' G' R' L)
    (left : It_limit_extension_d Z ω c α T O G R B δ U V F)
    (right : It_limit_extension_d Z ω c' α T' O' G' R' B δ' U' V' F')
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (targets : ∀ i e, Rd_entry_d i e O' → It_mem_d I e)
include CM src sync left right models targets

/-- 从一对成功区间消去所有中间复制检验。两站加入极限后，
仅起点的真表搬运与极限图的真表搬运等价。 -/
theoremₛ Ilc_parallel_d.compare_l
    (take : ∀ N, M.MemberSubset N α → Ilc_raw_d k N V F N V' F' L ∧
        ∀ P P', Ilc_small_d k V P V' P' N L)
    (whole : Ilc_whole_d k ω α B O O' V F V' F' L τ)
    {a : Ili_view_d k V P α Y A e S β} {b : Ili_view_d k V' P' α W E b' Q γ}
    (one : Ilc_run_d k ω δ U J N V F R P i α m p Y A e S β a)
    (two : Ilc_run_d k ω δ' U' J N' V' F' R' P' i α m p' W E b' Q γ b) :
    Ilc_comparison_d k ω m α J V F P V' F' P' L i p τ a b := by
  obtain rfl := Z.1.eq_of_same_members N N' fun r => (one.old r).trans (two.old r).symm
  have sub : M.MemberSubset N α := fun r rn => ((one.old r).mp rn).2
  haveₛ⟨raw,maps⟩ := take _ sub
  have small := maps P P'
  have target := right.models_l Z targets
  have first := sync.first_l (i := i) (m := m) (P := P) (P' := P') CM src left right target sub
  haveₛ⟨_,_,_,_,π,_,_,_,_,pre,post,edge,py,map,unique,delta,lev,row,all,test,done⟩ :=
    one.decide_l CM left.tree (left.models_l Z models) two raw small
  obtain rfl := unique τ (whole.restrict a b pre post map.total)
  refine ⟨_,_,_,_,_,_,_,_,pre,post,edge,py,map,unique,delta,lev,row,⟨?_,?_⟩,done.imp_right first⟩
  · exact fun lift => all.mp lift i one.path.start
  intro good
  apply test.mpr
  intro failure
  haveₛ⟨_,link,miss⟩ := first failure
  exact miss.not_good_l link good

end YesMetaZFC.SetTheory.LargeCardinal
