import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchFixed
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchStation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FixedTests

/-! # 稳定点的低测试进入任意良基分支终点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R S d g i b r δ V H α μ B B' Q T W G O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (ne : B ≠ B')
    (all : Itp_delta_d R δ) (cone : It_cone_d I ω B O G e Y S H)
    (my : Smem_d I e Y S) (ty : M.TransitiveSet Y)
include branch other ne all cone my ty

/-- 稳定点的全部低测试到达指定枝的传递极限。另枝只用于找到晚站。
反向由可见部分的代表回收给出。 -/
theoremₛ Itv_stable_d.to_cone_l (sv : Itv_stable_d ω T O G R δ d V) :
    M.mem d Y ∧ Ea_subset_d ω d V Y := by
  haveₛ⟨r,_,_,first,_⟩ := sv.2.1
  haveₛ⟨i,μ,W,b,Q,ib,_,ri,dm,md,origin,bi,mw,tw⟩ :=
    branch.late_station_l CM tree models sel other ne all first.1 (first.1.index_l Z tree)
  have next : Itv_station_d ω T O G R μ W := ⟨i,b,Q,origin,bi,mw.1.1⟩
  have same := sv.2.2.2.2 _ md dm W next
  haveₛ⟨g,ig⟩ := (cone.domain _).mp ib
  haveₛ⟨dd,fix⟩ := first.1.cone_l CM tree models sel ordered branch cone my ty sv.2.2.2.1.2.1 ri ib ig
  have step := cone.elementary _ _ _ _ _ ig bi mw.1
  have map : Ra_delta_map_d k W Y g := ⟨step.1,fun {_ φ} hd hc =>
    smap_delta_l I Z tree.omega tw ty mw my step φ hc hd⟩
  haveₛ⟨_,_,_,mv,src⟩ := (tree.sources _ _ bi).mem_l Z ⟨W,Q,mw,tw⟩
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mv.1 mw.1
  refine ⟨step.1.1.output_mem_of_pairMember dd,?_⟩
  exact same.subset_l.trans_l (Ea_subset_d.of_fixed_l Z tree.omega tw
    (src.theory.rud_l Z tree.omega tw mw) map dd fix)

end YesMetaZFC.SetTheory.LargeCardinal
