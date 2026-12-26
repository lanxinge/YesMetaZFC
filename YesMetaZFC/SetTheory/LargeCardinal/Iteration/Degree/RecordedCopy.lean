import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyTower

/-! # 逐站复制表上双侧极限的构造 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j P i x r A V F α m B L Q T U : M.Domain}
variable {G O z τ δ : M.Domain}
variable {A' F' G' O' P' Q' R' T' U' V' X' c' δ' : M.Domain}

/-- 同一张逐站复制表和同一条目标枝，供应两端的极限以及所有起点和行号的判据。
两侧的根谓词可以不同。 -/
def Ilc_branch_d (Z : M.Models ZF) (ω c c' z A A' α T O G R T' O' G' R' B L : M.Domain) : Prop :=
  It_wf_branch_d Z ω α T O G B ∧
    ∃ δ U V F P δ' U' V' F' P' τ,
      It_limit_extension_d Z ω c α T O G R B δ U V F ∧
      It_limit_extension_d Z ω c' α T' O' G' R' B δ' U' V' F' ∧
      Itp_predicate_d δ z V F A P ∧ Itp_predicate_d δ' z V' F' A' P' ∧
      Ilc_whole_d (ZF.modelsKP Z) ω α B O O' V F V' F' L τ ∧
      ∀ i, M.mem i B → ∀ m, M.mem m ω →
        Ilc_pair_d (ZF.modelsKP Z) ω α δ δ' U V F R P U' V' F' R' P' L τ i m

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include CM

/-- 对任意极限长度，只输入逐站复制表和目标良基枝。构造两端的实际极限，
并用同一张图核对所有共尾区间的每个内部行号。 -/
theoremₛ Ilc_parallel_d.limit_copy_l
    (src : It_tree_d Z ω c α T O G R) (dst : It_tree_d Z ω c' α T' O' G' R')
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (targets : ∀ i e, Rd_entry_d i e O' → It_mem_d I e)
    (sync : Ilc_parallel_d k ω α T O G R T' O' G' R' L)
    (root : Smem_d I c X Q) (base : Ra_level_d A X) (zero : ∀ x, ¬ M.mem x z)
    (root' : Smem_d I c' X' Q') (base' : Ra_level_d A' X')
    (lim : M.IsLimitOrdinal α) (wf : It_wf_branch_d Z ω α T' O' G' B) :
    Ilc_branch_d Z ω c c' z A A' α T O G R T' O' G' R' B L := by
  have seg : It_branch_d α T B :=
    ⟨wf.1.subset,fun i j ib jb => (wf.1.chain i j ib jb).imp (sync.order _ _).mpr (sync.order _ _).mpr,
      fun i j ij jb => wf.1.down _ _ ((sync.order _ _).mp ij) jb,wf.1.cofinal⟩
  haveₛ⟨x,xa⟩ := lim.2.1
  haveₛ⟨r,rb,_⟩ := seg.cofinal x xa
  have branch := (sync.raw_on_l seg.subset).well_founded_l Z src.diagram dst.diagram
    src.omega seg ⟨r,rb⟩ wf
  haveₛ⟨δ,U,V,F,left⟩ := it_wf_branch_extend_l Z src lim branch
  haveₛ⟨δ',U',V',F',right⟩ := it_wf_branch_extend_l Z dst lim wf
  haveₛ⟨P,labels⟩ := itq_predicate_l Z δ z V F A
  haveₛ⟨P',labels'⟩ := itq_predicate_l Z δ' z V' F' A'
  have take := sync.copy_data_l Z src dst left right
  haveₛ⟨τ,whole⟩ := sync.whole_l Z src dst left right models targets seg
  refine ⟨branch,δ,U,V,F,P,δ',U',V',F',P',τ,left,right,labels,labels',whole,fun i ib m mw => ?_⟩
  exact sync.pair_l CM src left right models targets root base zero root' base'
    labels labels' take whole lim ib (seg.subset _ ib) mw

end YesMetaZFC.SetTheory.LargeCardinal
