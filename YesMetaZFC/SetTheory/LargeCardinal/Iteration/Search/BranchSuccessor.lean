import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchTests
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CommonSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleRelation

/-! # 实际枝极限中的稳定后继层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d γ f g P i x a δ A V H D q α β : M.Domain}
variable {μ B B' Q T U W G θ O m : M.Domain}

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
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (src : It_source_d Z ω e) (view : Itv_branch_d T O G B Y q f)
    (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
include src view og ly
local_alias "kp" => ZF.models_kpi_l Z

/-- 同一稳定点在最早命中站和末模型中圈出相同的小传递集。
向前由枝上更晚的实际作用段送出，向后由可见极限的名字送回。 -/
theoremₛ Itv_stable_d.terminal_l (sv : Itv_stable_d ω T O G R δ d V) :
    Ra_card_d d Y ∧ ∀ x, Ra_hered_d d V x ↔ Ra_hered_d d Y x := by
  haveₛ⟨dy,fwd⟩ := sv.to_cone_l CM tree models sel ordered branch other ne all cone my ty
  have back := sv.2.1.visible_l CM tree models sel ordered branch view
  haveₛ⟨_,_,first⟩ := sv.source_l CM tree models
  have card := sv.2.2.2.1
  haveₛ⟨_,_,_,m,last⟩ := src.mem_l Z ⟨Y,S,my,ty⟩
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I m.1 my.1
  haveₛ⟨_,final⟩ := last.rebase_l dy first.below
    (sc_ordinal_small_l Z tree.omega ty my last.theory dy card.2.1)
  haveₛ⟨D,a,oa,lv,_⟩ := sv.2.1.level_l CM tree models root lim lx acc
  exact ⟨sv.2.1.card_l CM tree models sel ordered branch view first card dy,
    fun _ => ⟨fwd.hered_l Z first final oa lv og ly,back.hered_l Z final first og ly oa lv⟩⟩

variable (ord : M.IsOrdinal δ) (cof : Itv_unbounded_d ω T O G R δ)
    (accept : Ra_acceptable_d k P γ)
include ord cof accept

/-- 在末模型中计算 d 的内部后继。下一稳定基数给出严格低于 δ 的界，
因此末模型不必以 δ 为元素。 -/
theoremₛ Itv_stable_d.terminal_level_l (sv : Itv_stable_d ω T O G R δ d V) :
    ∃ θ U, M.mem d θ ∧ M.mem θ δ ∧ M.mem θ γ ∧ InnerModel.Ja_value_d P θ U ∧
      Ra_height_d θ U ∧ ∀ x, M.mem x U ↔ Ra_hered_d d V x := by
  haveₛ⟨μ,W,dm,sw⟩ := cof d sv.1
  haveₛ⟨cd,same⟩ := sv.terminal_l CM tree models sel ordered branch other ne all cone my ty
    root lim lx acc src view og ly
  have cm := (sw.terminal_l CM tree models sel ordered branch other ne all cone my ty
    root lim lx acc src view og ly).1
  have ld := cd.limit_l Z tree.omega og ly sv.2.2.1
  haveₛ⟨θ,dt,tm,ct,num⟩ := ja_internal_next_l Z og ly ld.1 cd.1 cm.2.1 cm.1 (cm.2.2 _ dm)
  have td := KP.ordinal_mem_transitive_of_subset_l k ct.2.1 cm.2.1 tm ord.transitive sw.1
  haveₛ⟨tg,lt,U,lu,ht,small,cut⟩ := ct.successor_level_l Z tree.omega ld og ly dt num accept
  refine ⟨θ,U,dt,td,tg,lu,ht,fun x => ?_⟩
  refine (cut.hereditary_l Z tree.omega ld lt lu ht dt small (x := x)).trans ?_
  refine Iff.trans ?_ (same x).symm
  exact ⟨fun ⟨T,tu,tr,xt,g,gu,inj⟩ => ⟨T,tu,tr,xt,g,gu,(co_inj0_iff_l k).mpr inj⟩,
    fun ⟨T,tu,tr,xt,g,gu,inj⟩ => ⟨T,tu,tr,xt,g,gu,(co_inj0_iff_l k).mp inj⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
