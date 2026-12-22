import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorGeneration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal

/-! # 不可数的第一投射所对应的层是极限宏层

若投射在原层中，使用其内部基数性。若它就是原层的全部高度，
后继宏层的单值生成式会把投射压回前驱高度。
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

include hw oa lx in
theoremₛ Ra_pr1_d.card_l (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (proj : Ra_pr1_d k ω c X σ) (sx : M.mem σ X) : Ra_card_d σ X := by
  refine ⟨sx,proj.1,?_⟩
  rintro i h ⟨f,fx,inj⟩
  exact proj.no_small_injection_l Z hw oa lx hs cl h fx ((co_inj0_iff_l k).mp inj)

variable (hs : Spred_d I c X A R) (proj : Ra_pr1_d k ω c X σ) (ws : M.mem ω σ)
include hw oa lx hs proj ws

theoremₛ Ra_pr1_d.top_limit_l (ht : Ra_height_d σ X) : M.IsLimitOrdinal α := by
  rcases oa.classify Z.1 with empty | ⟨β,ob,next⟩ | lim
  · exact (ja_zero_l K empty lx ω ((ht ω).mp ws).1).elim
  · obtain_dep ⟨d,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
    have eq := Z.1.eq_of_same_members d σ (fun z => (ja_height_l Z hw oa mul lx z).trans (ht z).symm)
    subst d
    obtain_dep ⟨r,prod,add⟩ := (ZF.ordinalMultiplication_successor_iff Z I (hw.isOrdinal k) ob next).mp mul
    by_cases ne : ∃ i, M.mem i β
    · obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K A β
      obtain_dep ⟨i,ib⟩ := ne
      have height := ja_height_l Z hw ob prod ly
      have lr := height.nonempty_limit_l Z ob ly (ja_value_ordinals_l K ob ly i ib)
      have sr := proj.step_l Z hw oa lx hs ob ly lr height (ja_successor_l K ob next ly lx)
      obtain_dep ⟨e,zero,ew⟩ := hw.1.1
      have rs : M.mem r σ := (ZF.ordinalAddition_mem_iff Z I (hw.isOrdinal k) add).mpr
        (.inr ⟨e,ew,(ZF.ordinalAddition_zero_iff Z I zero).mpr rfl⟩)
      exact (KP.mem_irrefl_d k r (sr r rs)).elim
    · have zero := (ZF.ordinalMultiplication_zero_iff Z I (hw.isOrdinal k)
        (fun i ib => ne ⟨i,ib⟩)).mp prod
      have eq := ZF.ordinalAddition_empty_left Z I zero _ (hw.isOrdinal k) _ add
      exact (KP.mem_irrefl_d k ω (eq ▸ ws)).elim
  · exact lim

theoremₛ Ra_pr1_d.limit_index_l (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (height : Ra_height_d σ Y) (ba : M.MemberSubset β α) : M.IsLimitOrdinal β := by
  rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
  · subst β
    obtain rfl := ja_value_unique_l K ly lx
    exact proj.top_limit_l Z hw oa ly hs ws height
  · obtain_dep ⟨r,rx,part⟩ := ja_ordinal_part_l Z oa lx (ja_value_mem_l K lt ly lx)
    have sx : M.mem σ X := Z.1.eq_of_same_members r σ (fun i => (part i).trans (height i).symm) ▸ rx
    have card := proj.card_l Z hw oa lx hs (ja_value_closed_l K oa lx) sx
    obtain_dep ⟨δ,V,_,lim,lv,ht⟩ := card.level_l Z hw oa lx ws
    have a := ja_index_le_of_ordinals_l Z hw ob lim.1 ly lv
      (fun i iy oi => ((ht i).mp ((height i).mpr ⟨iy,oi⟩)).1)
    have b := ja_index_le_of_ordinals_l Z hw lim.1 ob lv ly
      (fun i iv oi => ((height i).mp ((ht i).mpr ⟨iv,oi⟩)).1)
    exact Z.1.eq_of_same_members δ β (fun i => ⟨b i,a i⟩) ▸ lim
  · exact (KP.mem_irrefl_d k α (ba _ gt)).elim

end YesMetaZFC.SetTheory.InnerModel
