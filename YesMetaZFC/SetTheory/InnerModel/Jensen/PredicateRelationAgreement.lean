import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumEquality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedAcceptance

/-! # 有界关系谓词下内部基数处的小子集一致性

关系的两个坐标低于 i。若一个 a 的子集较晚才出现，
取在 max(i,a) 处首次增加子集的后继。局部可接受性会在原层压小内部基数。
因此只要求关系在该基数以下有界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {Y : M.Domain}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y) (ht : Ra_height_d σ Y)
include hw oa lx ob ly ht

theoremₛ Ra_card_d.relation_power_l (card : Ra_card_d σ X)
    (is' : M.mem i σ) (rel : M.IsSetRelationOn I A i) (as' : M.mem a σ)
    (wx : M.mem W X) (wa : M.MemberSubset W a) : M.mem W Y := by
  have os := card.2.1
  have bound : ∃ d, M.mem d σ ∧ M.MemberSubset i d ∧ M.MemberSubset a d := by
    rcases os.compare_eq_l Z.1 is' as' with rfl | lt | gt
    · exact ⟨i,is',fun _ h => h,fun _ h => h⟩
    · exact ⟨a,as',(os.mem as').transitive _ lt,fun _ h => h⟩
    · exact ⟨i,is',fun _ h => h,(os.mem is').transitive _ gt⟩
  obtain_dep ⟨d,ds,id',ad⟩ := bound
  have rd : M.IsSetRelationOn I A d := ⟨rel.1,fun x y e =>
    ⟨id' _ (rel.2 x y e).1,id' _ (rel.2 x y e).2⟩⟩
  apply Classical.byContradiction
  intro out
  obtain_dep ⟨γ,U,V,ga,first⟩ := ra_first_power_l Z ob ly oa lx wx (fun y h => ad _ (wa y h)) out
  obtain_dep ⟨D,dv,dd,miss⟩ := first.fresh
  have yu := ja_value_mono_l K first.above ly first.level
  have du := yu _ ((ht d).mp ds).1
  obtain_dep ⟨f,fv,inj⟩ := ja_bounded_accept_l Z hw first.ordinal first.level first.step rd
    ((ja_step_spec_l K first.step).2.1 d du) (os.mem ds) dv dd miss
  have fx := (ja_value_equation_l K lx f).mpr ⟨γ,ga,U,first.level,V,first.step,fv⟩
  have dx := ja_value_trans_l K lx _ card.1 d ds
  obtain_dep ⟨g,gx,small⟩ := ja_restrict_injection_l Z oa lx fx card.1 dx inj
    (fun x h => yu x ((ht x).mp h).1)
  exact card.2.2 d ds ⟨g,gx,(co_inj0_iff_l k).mpr small⟩

theoremₛ Ra_pr1_d.relation_power_l (hs : Spred_d I c X A R)
    (proj : Ra_pr1_d k ω c X σ) (ba : M.MemberSubset β α)
    (is' : M.mem i σ) (rel : M.IsSetRelationOn I A i) (as' : M.mem a σ)
    (wx : M.mem W X) (wa : M.MemberSubset W a) : M.mem W Y := by
  rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
  · obtain rfl := ja_value_unique_l K ly (eq.symm ▸ lx)
    exact wx
  · obtain_dep ⟨r,rx,part⟩ := ja_ordinal_part_l Z oa lx (ja_value_mem_l K lt ly lx)
    have sx : M.mem σ X := Z.1.eq_of_same_members r σ (fun j => (part j).trans (ht j).symm) ▸ rx
    have card := proj.card_l Z hw oa lx hs (ja_value_closed_l K oa lx) sx
    exact card.relation_power_l Z hw oa lx ob ly ht is' rel as' wx wa
  · exact (KP.mem_irrefl_d k α (ba _ gt)).elim

end YesMetaZFC.SetTheory.InnerModel
