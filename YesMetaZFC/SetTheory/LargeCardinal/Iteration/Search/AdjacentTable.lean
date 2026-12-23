import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.AdjacentSources
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableComposition

/-! # 由交错的实际作用边构造一张有限元反射表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω S d d' x a b A V t h D F q p u E L U W K K₁ K₂ : M.Domain}
variable {z S₁ S₂ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 第一次超幂中的表值经有限幂子集的回收，直接落进下一次的作用段。
同一张表既读 A 中的序数，也读任意元数的关系。 -/
theoremₛ Itv_agrees_d.table_l (lt : M.mem d d') (dl : M.mem d' L)
    (edge : Eg_edge_d k ω V W h d L F) (agree : Itv_agrees_d ω A V h d')
    (src : Ep_source_d I ω d K V S) (next : Ep_source_d I ω d' K₁ W S₁)
    (dst : Ep_source_d I ω d' K₂ U S₂) (both : Ea_agree_d ω d' W U)
    (emb : Spred_s1_emb_d I V z W z h) :
    ∃ E, Ek_reflect_d ω A d d' V U E ∧ ∀ K, Fseq_space_d I ω d' K → Ex_derived_d h K E := by
  haveₛ⟨b,crit,lb⟩ := edge.critical
  have od := edge.length.mem dl
  have inc := od.transitive _ lt
  have low : M.MemberSubset d' b := fun x xd => lb _ (edge.length.transitive _ dl _ xd)
  have map := edge.map
  have gen := edge.src
  have hw := src.omega
  have space := next.finite_l k
  haveₛ⟨E,table,image⟩ := ek_derived_l Z next dst od both.subset_l (fn0_of_function_l k map.inject.1)
  haveₛ⟨a,av,u,au,coord,words⟩ := agree
  haveₛ⟨p,cap⟩ := ra_cut_exists_l k a d
  have pv := (gen.closed.with_pred_l k av).2 _ crit.source _ cap
  haveₛ⟨q,_,pq⟩ := map.inject.1.2.2 _ pv
  have high : Ra_cut_d u b q := by
    transferₛ from cap via map.delta using [au,crit.image,pq,ra_cut_delta_l] reading ra_cut_sat_l
  have first : Ra_cut_d A d p := by
    apply ra_cut_iff_l.mpr
    intro x
    refine (ra_cut_iff_l.mp cap _).trans (and_congr_right fun xd => ?_)
    have fix : Rd_entry_d x x h := crit.fixed _ xd
    have read : M.mem x a ↔ M.mem x u := by
      transferₛ via map.delta using [fix,au] reading Formula.satisfies_mem_iff
    exact read.trans (coord _ (inc _ xd))
  have second x (xd : M.mem x d') : M.mem x q ↔ M.mem x A :=
    (ra_cut_iff_l.mp high x).trans ((and_iff_right (low _ xd)).trans (coord _ xd))
  refine ⟨E,⟨lt,od,table,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact image.typed_l Z hw gen map crit.image space
  · exact image.boolean_l Z hw gen map crit.image space low
  · exact image.subst_l Z hw gen map crit space low
  · exact image.projects_l Z hw gen map crit.image space od.transitive low
  · exact image.atom_l Z hw gen map crit space low false
  · exact image.atom_l Z hw gen map crit space low true
  · exact image.constant_l Z hw gen map crit space low
  · exact image.section_l Z src space map crit.image low pv first pq second table
  · exact image.relation_l Z src space map crit low inc au words table
  · exact image.countable_l Z src next dst od both emb crit.image low table
  intro D sp
  exact Z.1.eq_of_same_members K₁ D (fun t => (space t).trans (sp t).symm) ▸ image

end YesMetaZFC.SetTheory.LargeCardinal
