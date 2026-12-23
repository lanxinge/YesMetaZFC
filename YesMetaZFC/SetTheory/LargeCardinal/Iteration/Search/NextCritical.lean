import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleRepresentative
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.VisibleSection

/-! # 将临界点截面送至另一条枝的下一临界点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R j d d' f i a r A V t h D F F' q p v α : M.Domain}
variable {b E B B' L T W G ξ ζ ν L' O : M.Domain}

/-- 两个相邻临界点之间的实际作用。参数 A 只在截面判据中出现。 -/
defₛ Itv_link_d (k : M.Models KP) (ω T O G R P A d d' : M.Domain) : Prop :=
  ∃ i j ξ p V D W E h L F, M.SuccessorOf j ξ ∧ Rd_entry_d ξ p R ∧ It_payload_d p d L F ∧
    Itp_edge_d k ω T O G R P i j V D W E h d L F ∧
    M.mem d d' ∧ M.mem d' L ∧
    (∃ t v ζ L' F', M.mem t j ∧ M.mem j v ∧ Itp_use_d T R v t ζ d' L' F') ∧
    Itv_agrees_d ω A V h d'

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R) (sel : Itp_selected_parent_d ω α T O G R)
    (branch : It_branch_d α T B) (other : It_branch_d α T B')
include tree sel branch other

/-- 下一条边的临界点命中当前站以前的某一行。
无须要求单行的生成元界单调。 -/
theoremₛ Itp_turn_d.hit_l (lone : Itp_lone_d B B' j) (turn : Itp_turn_d B B' j v)
    (next : Itp_use_d T R v t ζ d' L' F') (hist : Itp_history_d ω T O G R j ν) : M.mem t j ∧ M.mem d' ν := by
  haveₛ⟨_,_,_,_,_,use,tj⟩ := turn.active_l Z tree branch other lone
  obtain rfl := (next.unique_l Z tree use).1
  have ov := tree.diagram.order.ordinal.mem (next.index_l Z tree)
  have tz : M.mem t ζ := by
    rcases (next.1 j).mp turn.lt_l with jz | eq
    · exact (ov.mem next.1.predecessor_mem).transitive _ jz _ tj
    · exact Z.1.eq_of_same_members _ _ eq ▸ tj
  have hit := ((next.parent_l Z tree sel).1.resolve_left fun eq => KP.mem_irrefl_d k _ (eq ▸ tz)).2
  exact ⟨tj,(hist _).mpr ⟨t,tj,hit⟩⟩
end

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

theoremₛ Itp_use_d.section_l (P : M.Domain) (branch : It_branch_d α T B)
    (view : Itv_branch_d T O G B Y q f) (ready : Itv_ready_d B T q f A r)
    (use : Itp_use_d T R j i ξ d L F) (jb : M.mem j B) (rj : M.mem r j)
    (hist : Itp_history_d ω T O G R j ν) (ord : M.IsOrdinal ν)
    (lt : M.mem d d') (dn : M.mem d' ν) (tj : M.mem t j) (jv : M.mem j v)
    (next : Itp_use_d T R v t ζ d' L' F') : Itv_link_d k ω T O G R P A d d' := by
  haveₛ⟨V,D,W,E,h,step⟩ := use.edge_l CM tree models P
  have section' : Itv_agrees_d ω A V h ν := by
    rcases ready jb rj step.pred with empty | ⟨a,val⟩
    · haveₛ⟨b,crit,_⟩ := step.action.critical
      have ad := tree.omega.subset_limitOrdinal k (crit.limit_l Z step.action.map) A
        (tree.omega.empty_mem_l Z.1 empty)
      have aa : Rd_entry_d A A h := crit.fixed _ ad
      exact ⟨A,step.action.map.inject.1.input_mem_of_pairMember aa,A,aa,
        fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
    exact step.section_l CM tree models sel ordered branch view jb val hist ord
  haveₛ⟨p,xp,pay⟩ := use.2.2
  exact ⟨i,j,ξ,p,V,D,W,E,h,L,F,use.1,xp,pay,step,lt,
    use.cover_l CM tree models (ordered.strict_l Z tree) hist _ dn,⟨t,v,ζ,L',F',tj,jv,next⟩,
    section'.restrict_l (ord.transitive _ dn)⟩

end YesMetaZFC.SetTheory.LargeCardinal
