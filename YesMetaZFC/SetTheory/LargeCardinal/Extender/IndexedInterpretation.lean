import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveFullFragment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveInterpretation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveAmenability
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OrdinalNames

/-! # 后继索引处从低片段恢复活动结构

在源和目标相干的层级上，低片段的参数都落在实际高度 χ 以下。
以片段为外部谓词，解释原始结构的被动序列、活动行和成员关系。
取参不需选取所有等价类的代表。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {W U θ ξ : M.Domain}

/-- 对给定实参范围，原结构的参数二元关系可在低结构中直接定义。 -/
def Eg_transfer_d {𝒞 : OrderedPairConvention} (I₀ : 𝒞.Interpretation M)
    {c X H S e W R U} (χ : M.Domain) (hs : Spred_d I₀ e W R U) (full : Spred_d I₀ c X H S) : Prop :=
  ∃ low : M.MemberSubset χ W, ∃ raw : M.MemberSubset χ X,
    ∀ {n} (φ : BinarySchema n) (η : Env (smdl_structure_l I₀ (R := S) full.1.2.1) n),
      ∃ m, ∃ (ψ : BinarySchema m) (ρ : Env (smdl_structure_l I₀ (R := U) hs.1.2.1) m),
        ∀ x y (xc : M.mem x χ) (yc : M.mem y χ),
          ψ.denote ρ ⟨x,low _ xc⟩ ⟨y,low _ yc⟩ ↔ φ.denote η ⟨x,raw _ xc⟩ ⟨y,raw _ yc⟩

include Z in
/-- 片段的每个有序对都在压扁载体内，片段本身仅作为谓词。 -/
theoremₛ Eg_piece_d.inside_l (hw : M.IsOmega ω) (lc : M.IsLimitOrdinal χ)
    (ht : Ra_height_d χ W) (cw : Rd_closed_d W) (vw : M.MemberSubset V W)
    (piece : Eg_piece_d ω χ F V R) : M.MemberSubset R W := by
  intro p pr
  obtain_dep ⟨n,nw,a,inj,x,xv,tag,_⟩ := (piece p).mp pr
  have aw := eg_support_mem_l Z hw ht cw nw inj (hw.subset_limitOrdinal k lc)
  exact cw .opair a x a aw (vw _ xv) aw p (rd_opair_value_l Z.1 tag)

variable (hw : M.IsOmega ω) (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d A α Y)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (cb : M.mem χ β) (card : Ra_card_d β Y) (small : Ra_local_size_d χ β Y)
    (emb : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y A j)
    (crit : Wd_crit_d I X j d d') (span : Eg_hull_d ω X j d β Y)
    (dc : M.mem d χ) (high : Eg_cofinal_d ω X j d χ) (bound : Eg_bound_d ω X j d β χ)
include hw oy ly lx acc cb card small emb fin crit span dc high bound

/-- 已知行号是目标中的内部后继时，按遗传大小截得的正是原载体。 -/
theoremₛ Eg_hull_d.raw_cut_l (ld : InnerModel.Ja_value_d A d C) (ce : Rd_entry_d C E j) :
    Ra_acceptable_d k A α ∧ M.mem χ d' ∧ InnerModel.Ja_value_d A d' E ∧
      M.MemberSubset β d' ∧ M.IsLimitOrdinal β ∧ Ra_height_d β X ∧
      ∀ x, M.mem x X ↔ Ra_hered_d χ E x := by
  have ob := card.2.1
  have oc := ob.mem cb
  have wc := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z emb)) oc.transitive dc
  have lb := card.limit_l Z hw oy ly (ob.transitive χ cb ω wc)
  have base := ja_generated_source_l Z hw ob lx crit.source
  have co := span.cofinal_l Z hw base emb crit.image
  have ay := emb.acceptable_l Z fin co lb lx oy ly acc
  have cd := bound.below_l Z hw base emb crit cb
  have big := emb.card_l Z base.transitive co crit.image
    (crit.card_l Z emb ob lx (fun _ h => h) crit.source)
  have le := (emb.initial_acceptable_l Z fin ob lx acc crit.ordinal ld crit.image ce).2.1
  obtain_dep ⟨θ,U,ct,td,card',size,_,lu,ht,_,_,read⟩ := big.hereditary_cut_l Z hw
    (high.limit_l oc dc) oy ly ay cd le (ja_value_trans_l K ly E (emb.inject.1.output_mem_of_pairMember ce))
  have eq : θ = β := by
    rcases KP.ordinal_trichotomy_l k card'.2.1 ob with eq | tb | bt
    · exact eq
    · exact (card'.2.2 χ ct (small θ tb)).elim
    · exact (card.2.2 χ cb (size β bt)).elim
  subst θ
  obtain rfl := ja_value_unique_l K lx lu
  exact ⟨ay,cd,le,td,lb,ht,read⟩

/-- 原活动结构在高度 χ 的压扁层及其低片段上有一个九参数一阶解释。 -/
theoremₛ Eg_hull_d.squash_l (trace : Eg_trace_d ω d β X j F) :
    Ra_height_d β X ∧ ∃ b V C W R e U, M.mem d b ∧ M.mem b χ ∧ Ra_card_d b X ∧ Ra_local_size_d d b X ∧
      InnerModel.Ja_value_d A b V ∧ InnerModel.Ja_value_d A d C ∧ Ra_layer_d A χ W ∧
      Eg_piece_d ω χ F V R ∧ ∃ hs : Spred_d I e W R U,
      ∃ H c S, Eg_active_d ω A X d b χ β F H ∧ Ra_closed_d H X ∧
        (∀ P T, Ra_append_d X H β P → Ja_step_d P X T →
          ∀ ζ, M.mem ζ β → ∃ J, M.mem J T ∧ Eg_piece_d ω ζ F V J) ∧
        ∃ full : Spred_d I c X H S,
        Eg_transfer_d I χ hs full ∧
        (∀ D B, M.MemberSubset D χ → Ra_def_subset_d I ω c X D B → Ra_def_subset_d I ω e W D B) ∧
        ∃ τ : Env (smdl_structure_l I (R := U) hs.1.2.1) 9, ∃ D G,
        Iq_read_d (N := smdl_structure_l I (R := S) full.1.2.1) D G τ
          (fun p y => Eg_denote_d ω V j d χ C p.val y.val) := by
  have ob := card.2.1
  have oc := ob.mem cb
  have lc := high.limit_l oc dc
  have wc := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z emb)) oc.transitive dc
  obtain_dep ⟨C,ld⟩ := ja_value_exists_l K A d
  have cx := ja_value_mem_l K (ob.transitive χ cb d dc) ld lx
  obtain_dep ⟨E,_,ce⟩ := emb.inject.1.2.2 C cx
  obtain_dep ⟨ay,cd,le,bd,lim,hx,sel⟩ := span.raw_cut_l Z hw oy ly lx acc cb card small emb fin crit dc high bound ld ce
  obtain_dep ⟨cc,same,_,b,V,db,bc,bcard,size,lb,lv,hv,agree,_,stars⟩ :=
    span.indexed_fragments_l Z hw oy ly ay lx cb card small emb crit dc high bound trace
  obtain_dep ⟨r,W,_,lr,lw,ht⟩ := cc.level_l Z hw ob lx wc
  have layer : Ra_layer_d A χ W := ⟨r,lr.1,lw,ht⟩
  have vw := Ra_layer_d.mem_l Z (show Ra_layer_d A b V from ⟨b,lb.1,lv,hv⟩) layer bc
  have tw := ja_value_trans_l K lw
  have cw := (ja_value_closed_l K lr.1 lw).1
  have cv := ja_value_mem_l K db ld lv
  obtain_dep ⟨R,piece⟩ := eg_piece_exists_l Z hw χ F V
  obtain_dep ⟨e,U,hs⟩ := spred_exists_l I Z ⟨V,vw⟩ (piece.inside_l Z hw lc ht cw (tw _ vw))
  let N := smdl_structure_l I (R := U) hs.1.2.1
  let ρ : Env N 4 := ⟨fun i => [⟨ω,((ht ω).mp wc).1⟩,⟨V,vw⟩,⟨d,((ht d).mp dc).1⟩,⟨C,tw _ vw _ cv⟩].get i,
    fun _ => ⟨V,vw⟩⟩
  have base := ja_generated_source_l Z hw ob lx crit.source
  obtain_dep ⟨Q,cut⟩ := ra_cut_exists_l k A X
  obtain_dep ⟨c,S,dst⟩ := spred_exists_l I Z ⟨d,crit.source⟩
    (show M.MemberSubset Q X from fun x h => (cut.1 x h).1)
  obtain_dep ⟨P,q,_,_,ic,D,G,read⟩ := eg_raw_l Z hs ρ hw ht cw tw lc lb.1 lv agree cv base emb crit
    (ja_value_trans_l K ly) span ce (crit.ordinal_image.transitive χ cd) ob (ob.transitive χ cb)
    bound trace piece fin (ja_value_trans_l K le) (ja_value_ordinals_l K crit.ordinal_image le χ cd) sel cut dst
  obtain_dep ⟨H,c',S',act,full,τ,D',G',interp⟩ :=
    eg_expand_l Z hs ρ dst hw tw lb.1 lv agree cv base emb crit lim hx bd trace cb piece read ic lx cut bc
  have amen := act.amenable_l Z hw lim lx hx oy ly same lb lv (ob.transitive _ cb _ bc) agree cv
    (ja_value_ordinals_l K crit.ordinal ld) ce (ja_value_mono_l K bd lx le) emb crit
    (crit.ordinal_image.transitive χ cd) cb bound span trace
  have low := ja_generated_source_l Z hw lb.1 lv agree.index
  have sub : M.MemberSubset χ X := fun x h => ((hx x).mp (ob.transitive χ cb x h)).1
  refine ⟨hx,b,V,C,W,R,e,U,db,bc,bcard,size,lv,ld,layer,piece,hs,H,c',S',act,amen,?_,full,?_,?_,τ,D',G',interp⟩
  · exact fun _ _ app step _ zb =>
      act.full_l Z hw ob lx hx (sub ω wc) (ob.transitive _ cb _ bc) lv trace stars app step zb
  · exact ⟨fun _ h => ((ht _).mp h).1,sub,fun φ η => ⟨_,
    eg_ordinal_truth_l Z hs tw hw ht cw lc (tw _ vw) low agree.index agree.sub
      (ja_value_ordinals_l K crit.ordinal ld) base emb crit (crit.ordinal_image.transitive χ cd)
      full interp sub φ η⟩⟩
  · exact fun _ _ ac orig =>
      eg_ordinal_subset_l Z hs tw hw ht cw lc (tw _ vw) low agree.index agree.sub
        (ja_value_ordinals_l K crit.ordinal ld) base emb crit (crit.ordinal_image.transitive χ cd)
        full interp sub ac orig

end YesMetaZFC.SetTheory.LargeCardinal
