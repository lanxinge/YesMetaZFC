import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonWindow

/-! # 共同载体中的位置串、二元关系与测试列
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f P i x a δ A V n t H p α β B : M.Domain}
variable {C J Q T W G O K : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d P β X) (acc : Ra_acceptable_d k P β)
include root lim lx acc
variable (ord : M.IsOrdinal δ) (cof : Itv_unbounded_d ω T O G R δ)
    (common : Itv_common_d ω T O G R δ C)
include cof common
variable (sv : Itv_stable_d ω T O G R δ d V)
include ord sv

/-- 作用段和共同载体对 d 上的二元关系有同样的收录判据。 -/
theoremₛ Itv_stable_d.relation_l
    (bound : ∀ p, M.mem p A → ∃ i, M.mem i d ∧ ∃ x, M.mem x d ∧ KPair_d M p i x) :
    M.mem A V ↔ M.mem A C := by
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  constructor
  · intro av
    haveₛ⟨W,J,K,S,cut⟩ := sv.window_l CM tree models root lim lx acc cof common
    apply cut.small A (cut.same.subset_l.relation_l Z src cut.source av bound)
    intro p pa
    haveₛ⟨i,id',x,xd,key⟩ := bound p pa
    have low := cut.transitive d cut.index
    exact cut.closed .opair i x i (low _ id') (low _ xd) (low _ id') p (rd_opair_value_l Z.1 key)
  intro ac
  haveₛ⟨_,_,_,aw,dst,back⟩ := sv.later_l CM tree models root lim lx acc ord cof common ac
  exact back.relation_l Z dst src aw bound

theoremₛ Itv_stable_d.positions_l :
    Ek_positions_d ω V H ↔ Ek_positions_d ω C H := by
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  have convert {Y K} (pos : Ek_positions_d ω Y H) (space : Fseq_space_d I ω d K)
      p (ph : M.mem p H) : ∃ i, M.mem i d ∧ ∃ t, M.mem t K ∧ KPair_d M p i t := by
    haveₛ⟨i,iw,t,_,key⟩ := pos.2.1.1 p ph
    haveₛ⟨n,nw,ft⟩ := pos.2.2 _ _ ⟨p,key,ph⟩
    exact ⟨i,src.below _ iw,t,(space _).mpr ⟨n,nw,fn0_function_l k (ft.mono_target_l src.below)⟩,key⟩
  have od := sv.2.2.2.1.2.1
  constructor
  · intro pos
    haveₛ⟨W,J,K,S,cut⟩ := sv.window_l CM tree models root lim lx acc cof common
    have hw := cut.same.subset_l.word_relation_l Z src cut.source od pos.1 (convert pos (src.finite_l k))
    have hc := cut.small H hw (by
      intro p ph
      haveₛ⟨i,id',t,tk,key⟩ := convert pos (cut.source.finite_l k) _ ph
      have ij := cut.transitive _ cut.index _ id'
      exact cut.closed .opair i t i ij (cut.transitive _ cut.words _ tk) ij p (rd_opair_value_l Z.1 key))
    exact ⟨hc,pos.2.1.retarget_l fun _ _ it => (rd_entry_transitive_l common.transitive_l hc it).2,pos.2.2⟩
  intro pos
  haveₛ⟨_,_,_,hw,dst,back⟩ := sv.later_l CM tree models root lim lx acc ord cof common pos.1
  have hv := back.word_relation_l Z dst src od hw (convert pos (dst.finite_l k))
  exact ⟨hv,pos.2.1.retarget_l fun _ _ it => (rd_entry_transitive_l src.transitive hv it).2,pos.2.2⟩

theoremₛ Itv_stable_d.list_l :
    Ek_list_d ω d V B ↔ Ek_list_d ω d C B := by
  haveₛ⟨_,_,src⟩ := sv.source_l CM tree models
  have od := sv.2.2.2.1.2.1
  have low {K Y} (list : Ek_list_d ω d Y B) (space : Fseq_space_d I ω d K)
      i a (ia : Rd_entry_d i a B) : M.MemberSubset a K := by
    intro t ta
    haveₛ⟨n,nw,fn⟩ := list.2.2 _ _ ia _ ta
    exact (space _).mpr ⟨n,nw,fn0_function_l k fn⟩
  constructor
  · intro list
    haveₛ⟨W,J,K,S,cut⟩ := sv.window_l CM tree models root lim lx acc cof common
    have bw := cut.same.subset_l.rows_l Z src cut.source od src.below list.1 list.2.1
      (low list (src.finite_l k))
    have bc := cut.small B bw (by
      intro p pb
      haveₛ⟨i,iw,a,_,key⟩ := list.2.1.1 p pb
      have ia : Rd_entry_d i a B := ⟨p,key,pb⟩
      have ij := cut.transitive _ cut.index _ (src.below _ iw)
      have aw := (rd_entry_transitive_l cut.source.transitive bw ia).2
      have aj := cut.power _ aw (low list (cut.source.finite_l k) _ _ ia)
      exact cut.closed .opair i a i ij aj ij p (rd_opair_value_l Z.1 key))
    exact ⟨bc,list.2.1.retarget_l fun _ _ ia => (rd_entry_transitive_l common.transitive_l bc ia).2,list.2.2⟩
  intro list
  haveₛ⟨_,_,_,bw,dst,back⟩ := sv.later_l CM tree models root lim lx acc ord cof common list.1
  have bv := back.rows_l Z dst src od src.below bw list.2.1 (low list (dst.finite_l k))
  exact ⟨bv,list.2.1.retarget_l fun _ _ ia => (rd_entry_transitive_l src.transitive bv ia).2,list.2.2⟩

theoremₛ Itv_stable_d.line_l (fn : Fn0_d ω d f) : M.mem f V ↔ M.mem f C := by
  apply sv.relation_l CM tree models root lim lx acc ord cof common
  intro p pf
  haveₛ⟨i,iw,x,xd,key⟩ := fn.1 _ pf
  exact ⟨i,(ord.mem sv.1).transitive _ sv.2.2.1 _ iw,x,xd,key⟩

end YesMetaZFC.SetTheory.LargeCardinal
