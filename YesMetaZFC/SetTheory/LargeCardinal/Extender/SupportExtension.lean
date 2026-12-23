import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportRecovery
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportGeneration
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge

/-! # 低层作用的延伸与测度迹
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R j d f P x y a b δ A V n z t h H D F : M.Domain}
variable {q p α B J L T U W G H' π R' G₀ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 把低层的作用嵌入任一可在低层截取代表图的商中。
所有有限幂上的测试也都可截，因而高层的测度迹由同一张低图决定。 -/
theoremₛ Ew_raw_d.lift_l (hw : M.IsOmega ω)
    (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V)
    (vx : M.MemberSubset V X) (xa : M.MemberSubset X A)
    (sec : ∀ f, M.mem f A → Ra_closed_d f V)
    (edge : Eg_edge_d k ω V W π d L F) (low : Ew_source_d k ω d L V F)
    (sep : Ew_separates_d ω d L A X F)
    (raw : Ew_raw_d ω d L A X F G R) (col : Wc_map_d G R Y J)
    (diag : Ew_diag_d d L J j) (fn : M.IsSetFunctionFromTo I j X Y) :
    Ew_seeds_d ω d L J ∧ M.IsRestrictionOf I π j V ∧ M.MemberSubset W Y ∧
    (∃ δ, Wd_crit_d I X j d δ ∧ M.MemberSubset L δ) ∧ Eg_trace_d ω d L X j F ∧
    ∀ p x, Eg_denote_d ω V π d L V p x → Rd_entry_d p x J := by
  haveₛ⟨δ,crit,sub⟩ := edge.critical
  haveₛ⟨G₀,R',small⟩ := ew_raw_l Z hw d L V V F
  haveₛ⟨H,old,diag₀,read⟩ := small.recover_l Z hw ob lv edge.map edge.target edge.hull
    crit.image sub low edge.trace
  haveₛ⟨U,H',cut,part⟩ := raw.restriction_l Z hw ob lv crit.source vx
    (fun _ h => xa _ (vx _ h)) sec low sep col small
  obtain rfl := cut.graph_unique_l Z old
  have lift {p x} (h : Rd_entry_d p x H') := ((part p x).mp h).2
  have seed : Ew_seeds_d ω d L J := ew_seeds_l Z hw ob lv edge.map crit.image sub
    (J := J) fun p x val => lift ((read p x).mpr val)
  have same {x y} (xy : Rd_entry_d x y π) : Rd_entry_d x y j := by
    haveₛ⟨p,py,cp⟩ := diag₀ xy
    haveₛ⟨z,_,xz⟩ := fn.2.2 _ (vx _ (edge.map.inject.1.input_mem_of_pairMember xy))
    haveₛ⟨q,qz,cq⟩ := diag xz
    have node {p y} (py : Rd_entry_d p y J) := (raw.node p).mp (col.function.bound_l py).1
    have eq : y = z := (raw.equal_l Z hw low sep col (lift py) qz).mpr ((ew_cmp_iff_l true).mpr
      (low.all_l Z hw fun e fe _ _ a b => ((node (lift py)).unique_l k fe a (cp e fe)).trans
        ((node qz).unique_l k fe (cq e fe) b)))
    exact eq.symm ▸ xz
  have res : M.IsRestrictionOf I π j V := by
    refine ⟨edge.map.inject.1.1.1,fun x y => ⟨fun xy =>
      ⟨edge.map.inject.1.input_mem_of_pairMember xy,same xy⟩,?_⟩⟩
    rintro ⟨xv,xy⟩
    haveₛ⟨z,_,xz⟩ := edge.map.inject.1.2.2 _ xv
    exact fn.1.2 _ _ _ (same xz) xy ▸ xz
  have point : Wd_crit_d I X j d δ := ⟨crit.ordinal,vx _ crit.source,crit.ordinal_image,
    same crit.image,crit.moved,fun x h => same (crit.fixed x h)⟩
  refine ⟨seed,res,?_,⟨δ,point,sub⟩,?_,fun p x val => lift ((read p x).mpr val)⟩
  · intro x xw
    haveₛ⟨p,_,px⟩ := old.onto _ xw
    exact (col.function.bound_l (lift px)).2
  intro n nw a inj T tx
  constructor
  · rintro ⟨B,ab,tb⟩
    haveₛ⟨ar,y,ty,ay⟩ := (edge.trace n nw a inj T (low.inside ab tb)).mp ⟨B,ab,tb⟩
    exact ⟨ar,y,same ty,ay⟩
  rintro ⟨ar,y,ty,ay⟩
  haveₛ⟨D,dv,sp⟩ := edge.src.space n nw
  have tv := (sec T (xa _ tx)).2 D dv T
    ⟨fun t h => ⟨(sp t).mpr (ar t h),h⟩,fun _ _ h => h⟩
  exact (edge.trace n nw a inj T tv).mpr ⟨ar,y,(res.2 _ _).mpr ⟨tv,ty⟩,ay⟩

/-- 零次代表还有内部值域，故可进一步得到整层的共尾性和生成性。 -/
theoremₛ Ew_raw_d.extend_edge_l (hw : M.IsOmega ω)
    (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V) (agree : Ra_agree_d d V X)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (edge : Eg_edge_d k ω V W π d L F) (low : Ew_source_d k ω d L V F)
    (raw : Ew_raw_d ω d L X X F G R) (col : Wc_map_d G R Y J) :
    ∃ j, Ew_diag_d d L J j ∧ Ra_cofinal_d Y j ∧ Eg_edge_d k ω X Y j d L F ∧
      M.IsRestrictionOf I π j V ∧ M.MemberSubset W Y ∧
      ∀ p x, Eg_denote_d ω V π d L V p x → Rd_entry_d p x J := by
  have dx := agree.sub _ agree.index
  have src := ja_generated_source_l Z hw oa lx dx
  have base := low.transfer_l Z (agree.powers_l Z hw ob lv src.closed)
  have sec := agree.sections_l Z (ja_value_closed_l K ob lv).1 src.closed
  have sep := ew_zero_separates_l Z hw oa lx dx base
  haveₛ⟨j,diag,emb,co⟩ := raw.embedding_l Z hw oa lx dx base col
  haveₛ⟨seed,res,wy,point,trace,read⟩ := raw.lift_l Z hw ob lv agree.sub
    (fun _ h => h) sec edge low sep col diag emb.inject.1
  have hull := raw.generate_l Z hw oa lx dx base col diag emb seed co
  exact ⟨j,diag,co,⟨src,col.transitive,emb,edge.length,edge.above,point,hull,trace⟩,res,wy,read⟩

end YesMetaZFC.SetTheory.LargeCardinal
