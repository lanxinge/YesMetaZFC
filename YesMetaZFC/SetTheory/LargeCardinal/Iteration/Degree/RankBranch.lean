import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RankLimit

/-! # 可复制普通树上的良基枝与整层因子 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S i x a b V h H D F α E B Q : M.Domain}
variable {T U W G π θ O z τ δ η : M.Domain}
variable {F' G' K' L' O' R' U' V' c' δ' : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include CM

/-- 普通树的秩段复制。适用于确有不可达支撑历史的场合，
不要求任何一边带有 Jensen 层或被动行编号。 -/
theoremₛ It_tree_d.rank_branch_l (src : It_tree_d Z ω c ω T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (root : Smem_d I c X Q) (zero : ∀ x, ¬ M.mem x z)
    (copy : It_copyable_d Z ω c T O G R)
    (cut : Smem_d I a D S) (map : Smap_d I ω c a X D π)
    (rank : V_d I θ D) (lim : M.IsLimitOrdinal θ) (b : M.Domain) :
    ∃ η W c' K' H O' G' R' L', M.mem b W ∧ M.mem θ η ∧ M.IsRegularCardinal I η ∧ V_d I η W ∧
      Ic_history_d Z ω T O G R K' ω H T O' G' ∧ Ic_at_d H z X D π c' W θ ∧
      It_pnice_d Z ω c' ω T O' G' R' L' ∧
      (∀ i Y E τ e U α, Ic_at_d H i Y E τ e U α → Ra_delta_map_d k Y U τ ∧ Ra_cards_d Y U τ) ∧
      (∃ B, It_wf_branch_d Z ω ω T O' G' B) ∧
      ∀ B, It_wf_branch_d Z ω ω T O' G' B →
        It_wf_branch_d Z ω ω T O G B ∧
        ∃ δ U V F δ' U' V' F', It_limit_extension_d Z ω c ω T O G R B δ U V F ∧
          It_limit_extension_d Z ω c' ω T O' G' R' B δ' U' V' F' ∧
          ∃ Y, Ilc_rank_d k ω z D θ H V F V' F' Y := by
  haveₛ⟨η,W,c',K',H,O',G',bw,_,lt,reg,rw,hist,initial,R',L',work,_,_,_,exists',all⟩ :=
    copy.rank_copy_l CM (D := b) src root.1 cut map rank lim zero
  refine ⟨η,W,c',K',H,O',G',R',L',bw,lt,reg,rw,hist,initial,work,
    fun _ _ _ _ _ _ _ row => hist.vertical_l Z models src.omega row,exists',fun B wf => ?_⟩
  have info := all _ wf
  have hw := src.omega
  have bound : M.IsLimitOrdinal ω := ⟨hw.isOrdinal k,hw.1.1.imp fun _ h => h.2,
    fun i iw => (hw.1.2 i iw).imp fun _ h => ⟨h.2,h.1.predecessor_mem⟩⟩
  haveₛ⟨δ,U,V,F,left⟩ := it_wf_branch_extend_l Z src bound info.1
  haveₛ⟨δ',U',V',F',right⟩ := it_wf_branch_extend_l Z work.tree bound wf
  exact ⟨info.1,δ,U,V,F,δ',U',V',F',left,right,hist.limit_factor_l Z src left right zero initial info⟩

end YesMetaZFC.SetTheory.LargeCardinal
