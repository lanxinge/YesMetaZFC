import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelationApproachability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUnion

/-! # 在不可数基数处截断小关系谓词

若 A 的坐标有界于 θ，则任何较晚出现的旧集合的子集都已属于 J_θ[A]。
特别地，对 γ, κ < θ，在整个 J[A] 中有编号 γ ↪ κ 即可直接用于闭点定理。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (wt : M.mem ω θ) (ct : M.IsCardinal I θ) (ly : Ja_value_d A θ Y)
include hw wt ct ly

theoremₛ ja_uncountable_height_l : Ra_height_d θ Y := by
  have inf : M.IsInfiniteCardinal I ω θ := ⟨ct,ZF.exists_inclusionInjection Z I (ct.1.transitive ω wt)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  intro x
  refine ⟨fun xt => ⟨ja_value_ordinals_l K ct.1 ly x xt,ct.1.mem xt⟩,?_⟩
  rintro ⟨xy,ox⟩
  obtain_dep ⟨b,bt,V,lv,xv⟩ := (ja_limit_l K lim ly x).mp xy
  obtain_dep ⟨μ,mt,small,bm,_⟩ := ZF.common_cardinal_l I Z ct.1 wt bt bt
  obtain_dep ⟨_,num⟩ := ja_cardinal_bound_l Z hw small (ct.1.mem bt) lv bm
  have no (sub : M.MemberSubset θ x) : False := by
    obtainₛ _,inc := ⟪θ ↪ V⟫ using I via fun y h => ja_value_trans_l K lv x xv y (sub y h)
    exact ZF.cardinal_not_le_member_l I Z ct mt (ZF.exists_compositionInjection Z I inc num)
  rcases KP.ordinal_trichotomy_l k ox ct.1 with eq | lt | gt
  · exact (no (eq ▸ fun _ h => h)).elim
  · exact lt
  · exact (no (ox.transitive θ gt)).elim

variable (it : M.mem i θ) (rel : M.IsSetRelationOn I A i)
include it rel

theoremₛ Ja_member_d.bounded_subset_l (dy : M.mem D Y) (h : Ja_member_d A E)
    (ed : M.MemberSubset E D) : M.mem E Y := by
  obtain_dep ⟨β,V,ob,lv,ev⟩ := h
  rcases KP.ordinal_trichotomy_l k ob ct.1 with eq | lt | gt
  · exact ja_value_unique_l K (eq ▸ lv) ly ▸ ev
  · exact ja_value_trans_l K ly _ (ja_value_mem_l K lt lv ly) _ ev
  have ht := ja_uncountable_height_l Z hw wt ct ly
  have lim := ht.nonempty_limit_l Z ct.1 ly ((ht ω).mp wt).1
  have card := ra_card_l Z ct (ja_value_ordinals_l K ob lv θ gt)
  obtain_dep ⟨T,r,g,_,tr,dt,rt,gy,inj⟩ := ja_earlier_number_l Z hw lim ly ht dy
  have cut : Ra_power_cut_d A θ Y r β V :=
    ⟨ob,ob.transitive θ gt,lv,fun _ => card.relation_power_l Z hw ob lv ct.1 ly ht it rel rt⟩
  exact cut.subset_l Z ct.1 ly ((ht r).mp rt).1 gy inj ev (fun z h => tr D dt _ (ed _ h))

/-- 并类中任何一层给出的满射都够用。反方向给出顶层中的满射。 -/
theoremₛ ja_relation_number_l (kt : M.mem κ θ) (gt : M.mem γ θ) (ne : ∃ x, M.mem x γ) :
    Ra_number_d κ Y γ ↔ ∃ f, Ja_member_d A f ∧ M.IsSetFunctionFromTo I f κ γ ∧
      M.IsSetSurjectiveOnto I f κ γ := by
  have ky := ja_value_ordinals_l K ct.1 ly κ kt
  have gy := ja_value_ordinals_l K ct.1 ly γ gt
  constructor
  · rintro ⟨g,gy',code⟩
    obtain_dep ⟨f,fy,fn,onto,_⟩ := ja_retract_l Z ct.1 ly ky gy ne gy' ((co_inj0_iff_l k).mp code)
    exact ⟨f,⟨θ,Y,ct.1,ly,fy⟩,fn,onto⟩
  · rintro ⟨f,h,fn,onto⟩
    obtain_dep ⟨P,py,prod⟩ := ja_prod_l k (ja_value_closed_l K ct.1 ly).1 ky gy
    have fy := h.bounded_subset_l Z hw wt ct ly it rel py (by
      intro w wf
      obtain_dep ⟨a,ak,b,bg,tag⟩ := (fn0_of_function_l k fn).1 w wf
      exact (prod w).mpr ⟨a,ak,b,bg,tag⟩)
    obtain_dep ⟨g,gy',inj,_⟩ := ja_section_l Z ct.1 ly ky gy fy fn onto
    exact ⟨g,gy',(co_inj0_iff_l k).mpr inj⟩

end YesMetaZFC.SetTheory.InnerModel
