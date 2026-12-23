import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRelativize
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCut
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

section
variable (hs : Spred_d I c X A R) (proj : Ra_pr1_d k ω c X σ) (ws : M.mem ω σ)
include hw oa lx hs proj ws

theoremₛ Ra_pr1_d.top_limit_l (ht : Ra_height_d σ X) : M.IsLimitOrdinal α := by
  rcases oa.classify Z.1 with empty | ⟨β,ob,next⟩ | lim
  · exact (ja_zero_l K empty lx ω ((ht ω).mp ws).1).elim
  · haveₛ⟨d,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
    have eq := Z.1.eq_of_same_members d σ (fun z => (ja_height_l Z hw oa mul lx z).trans (ht z).symm)
    subst d
    haveₛ⟨r,prod,add⟩ := (ZF.ordinalMultiplication_successor_iff Z I (hw.isOrdinal k) ob next).mp mul
    by_cases ne : ∃ i, M.mem i β
    · haveₛ⟨Y,ly⟩ := ja_value_exists_l K A β
      haveₛ⟨i,ib⟩ := ne
      haveₛ height := ja_height_l via [ob]
      haveₛ lr := height.nonempty_limit_l via [ja_value_ordinals_l K ob ly i ib]
      haveₛ sr := proj.step_l via [ja_successor_l K ob next ly lx]
      haveₛ⟨e,zero,ew⟩ := hw.1.1
      have rs : M.mem r σ := (ZF.ordinalAddition_mem_iff Z I (hw.isOrdinal k) add).mpr
        (.inr ⟨e,ew,(ZF.ordinalAddition_zero_iff Z I zero).mpr rfl⟩)
      exact (KP.mem_irrefl_d k r (sr r rs)).elim
    · have zero := (ZF.ordinalMultiplication_zero_iff Z I (hw.isOrdinal k)
        (fun i ib => ne ⟨i,ib⟩)).mp prod
      haveₛ eq := ZF.ordinalAddition_empty_left via [hw.isOrdinal k]
      exact (KP.mem_irrefl_d k ω (eq ▸ ws)).elim
  · exact lim

end

variable (hs : Spred_d I c X B R) (amen : Ra_closed_d B X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (proj : Ra_pr1_d k ω c X σ) (ws : M.mem ω σ)
include hw oa lx hs amen old proj ws

/-- 构造谓词与计算投射的谓词可以不同。在投射达到整个高度时，
原语言的投射也达到同一高度，故仍可用后继层的生成定理。 -/
theoremₛ Ra_pr1_d.limit_index_l (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (height : Ra_height_d σ Y) (ba : M.MemberSubset β α) : M.IsLimitOrdinal β := by
  rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
  · subst β
    obtain rfl := ja_value_unique_l K lx ly
    have tr := ja_value_trans_l K lx
    haveₛ⟨P,cut⟩ := ra_cut_exists_l k A X
    have lp := ja_value_trace_l K oa lx cut
    haveₛ⟨e,S,src⟩ := spred_exists_l I Z hs.1.2.1 (fun _ h => (cut.1 _ h).1)
    haveₛ⟨τ,p,sub⟩ := ra_pr1_exists_l Z hw src tr
    have cap : Rs_def_d hs (n := 2) (fun v => Ra_cut_d P (v 0) (v 1)) := by
      apply old.congr_l
      intro v inside
      rw [ra_cut_iff_l,ra_cut_iff_l]
      exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun xv =>
        ((ra_cut_iff_l.mp cut x).trans (and_iff_right (tr _ (inside 0) _ xv))).symm)
    have st := p.translate_l Z hw oa lx src (ja_value_closed_l K oa lp) hs cap proj
    have eq : τ = σ := Z.1.eq_of_same_members _ _ fun i =>
      ⟨fun h => (height i).mpr ⟨sub _ h,p.1.mem h⟩,st i⟩
    subst τ
    exact p.top_limit_l Z hw oa lp src ws height
  · haveₛ⟨r,rx,part⟩ := ja_ordinal_part_l Z oa lx (ja_value_mem_l K lt ly lx)
    have sx : M.mem σ X := Z.1.eq_of_same_members r σ (fun i => (part i).trans (height i).symm) ▸ rx
    have card := proj.card_l Z hw oa lx hs amen sx
    haveₛ⟨δ,V,_,lim,lv,ht⟩ := card.level_l Z hw oa lx ws
    have a := ja_index_le_of_ordinals_l Z hw ob lim.1 ly lv
      (fun i iy oi => ((ht i).mp ((height i).mpr ⟨iy,oi⟩)).1)
    have b := ja_index_le_of_ordinals_l Z hw lim.1 ob lv ly
      (fun i iv oi => ((height i).mp ((ht i).mpr ⟨iv,oi⟩)).1)
    exact Z.1.eq_of_same_members δ β (fun i => ⟨b i,a i⟩) ▸ lim
  · exact (KP.mem_irrefl_d k α (ba _ gt)).elim

end YesMetaZFC.SetTheory.InnerModel
