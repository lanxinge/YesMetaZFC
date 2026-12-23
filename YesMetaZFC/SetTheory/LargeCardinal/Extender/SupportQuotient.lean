import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportDiagram
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportCountable

/-! # 有限支撑直极限是名字关系的满射商
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e R S j d f a A V n z h H D F q p u v w E : M.Domain}
variable {B J L T W G O C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (base : Ew_source_d k ω d L X F) (model : Smem_d I z X R)
    (sys : Ep_system_d I ω d L X R F J O B A p T S) (lim : Di_limit_d A p T S q C W)
    (raw : Ew_raw_d ω d L X X F G V)
include Z hw base model sys lim raw

/-- 原始名字到有限支撑直极限的满射。等价核与隶属都由名字的点态比较计算，
整个投影在良基性之前已存在。 -/
theoremₛ Ep_system_d.project_l :
    ∃ j, Fn0_d G C j ∧ (∀ E, M.mem E C → ∃ u, Rd_entry_d u E j) ∧
      (∀ u E, Rd_entry_d u E j ↔ Ew_class_d ω L q u E) ∧
      ∀ u v E H, Rd_entry_d u E j → Rd_entry_d v H j →
        (E = H ↔ Ew_cmp_d true ω d L F u v) ∧ (Rd_entry_d E H W ↔ Rd_entry_d u v V) := by
  have family := base.measures
  have valid u E (eu : Ew_class_d ω L q u E) : M.mem u G ∧ M.mem E C := by
    haveₛ⟨n,a,f,tag,_,fa,rep⟩ := eu
    refine ⟨(raw.node _).mpr (rep.name_l Z sys lim family tag fa),?_⟩
    haveₛ⟨_,_,_,_,ue⟩ := rep
    exact (lim.projection.bound_l ue).2
  obtainₛ j,fn,read := ⟪u ∈ G ↦ E ∈ C | Ew_class_d(ω,L,q,u,E)⟫ using I
  case total =>
    intro u ug
    haveₛ⟨n,a,f,tag,nw,inj,fx,D,sp,ff⟩ := (raw.node u).mp ug
    have aj := (sys.indices a).mpr ⟨n,nw,inj.1,((co_inj0_iff_l k).mp inj).2⟩
    haveₛ⟨E,_,rep⟩ := ep_repr_exists_l Z family sys lim aj inj.1 sp fx ff
    exact ⟨E,n,a,f,tag,nw,inj.1,rep⟩
  case unique =>
    intro u _ E H e h
    exact (e.compare_l Z sys lim base model hw h true).mpr
      ((e.compare_l Z sys lim base model hw e true).mp rfl)
  have spec u E : Rd_entry_d u E j ↔ Ew_class_d ω L q u E :=
    (read u E).trans (and_iff_right_of_imp fun eu => (valid _ _ eu).1)
  refine ⟨j,fn0_of_function_l k fn,?_,spec,?_⟩
  · intro E ec
    haveₛ⟨n,a,D,f,nw,_,fa,_,_,_,rep⟩ := ep_repr_surjective_l Z family sys lim ec
    haveₛ⟨w,af⟩ := I.total a f
    haveₛ⟨u,nw'⟩ := I.total n w
    exact ⟨u,(spec u E).mpr ⟨n,a,f,⟨w,af,nw'⟩,nw,fa,rep⟩⟩
  · intro u v E H ue vh
    have cmp := ((spec u E).mp ue).compare_l Z sys lim base model hw ((spec v H).mp vh)
    refine ⟨cmp true,?_⟩
    rw [raw.edge]
    exact (cmp false).trans ⟨fun h => ⟨fn.input_mem_of_pairMember ue,fn.input_mem_of_pairMember vh,h⟩,
      fun h => h.2.2⟩

/-- 直极限的良基性与支撑商的良基性完全等价。 -/
theoremₛ Ep_system_d.wf_iff_l : Wf_rel_d C W ↔ Wf_rel_d G V := by
  haveₛ⟨j,fn,onto,_,cmp⟩ := sys.project_l Z hw base model lim raw
  exact wf_quotient_l Z fn onto fun u v E H ue vh => (cmp u v E H ue vh).2

end YesMetaZFC.SetTheory.LargeCardinal
