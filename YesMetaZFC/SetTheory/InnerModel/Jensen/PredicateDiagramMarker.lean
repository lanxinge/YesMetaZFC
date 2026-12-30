import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateExpansionMaster

/-! # 从原子图回读构造历史 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {Y e S γ P x a A V t F E B s G z v n w l : M.Domain}
variable {ω α X κ N W d T D : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (tv : M.TransitiveSet V) (dst : Spred_d I e V E S)
include Z tv dst

/-- 常值名字 a 的自边正好询问其值 x 是否属于高层谓词 B。
两份名字都取 a，故只需第 2 种原子问题。 -/
theoremₛ Rnm_diagram_d.predicate_l (cv : Rd_closed_d V) (vy : M.MemberSubset V Y)
    (diag : Rnm_diagram_d k V Y B s E) : Rwc_s1_d dst B := by
  have rules := rp_closed_l dst
  have ask : Rp_form_d dst (l := 5) (fun v =>
      Num_d 2 (v 1) ∧ Num_d 0 (v 2) ∧ KPair_d M (v 3) (v 2) (v 4) ∧ Rd_triple_d (v 0) (v 1) (v 3) (v 3)) := by
    refine rp_delta_l Z dst tv (set! (w t z a x) ⟪⌜num0_m 2⌝ₚ(t) ∧ ⌜num0_m 0⌝ₚ(z) ∧
      ⌜kpair0_m⌝ₚ(a,z,x) ∧ ⌜rd_triple0_m⌝ₚ(w,t,a,a)⟫)
      (.conj (num0_delta_l ..) (.conj (num0_delta_l ..) (.conj (kpair0_delta_l ..)
        (rd_triple0_delta_l ..)))) (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff, num0_sat_l Z.1, kpair0_sat_l Z.1, rd_triple0_sat_l Z.1]
    rfl
  have source : Rp_form_d dst (l := 1) (fun v => M.mem (v 0) E) := rwc_self_l Z dst
  have test := rules.conj (rules.rename source (fun _ => (0 : Fin 5))) ask
  change Rp_form_d dst (l := 1) (fun v => M.mem (v 0) B)
  refine rules.congr (rules.ex (rules.ex (rules.ex (rules.ex test)))) fun v inside => ?_
  have xv := inside 0
  have xy := vy _ xv
  have row {a z t} (av : M.mem a V) (zv : M.mem z V) (zero : Num_d 0 z)
      (ax : KPair_d M a z (v 0)) (tt : M.mem t V) (two : Num_d 2 t) :
      Rnm_answer_d E t a a ↔ M.mem (v 0) B := by
    have name : Rnm_name_d k Y B s a (v 0) := Ra_tag_d.literal_l k ⟨z,vy _ zv,zero,ax⟩
    exact (diag.edge_l cv vy tt two av av xy xy name name).trans
      ((or_iff_right (KP.mem_irrefl_d k _)).trans (and_iff_right rfl))
  constructor
  · rintro ⟨a,av,z,zv,t,tt,w,_,we,two,zero,ax,tag⟩
    exact (row av zv zero ax tt two).mp ⟨w,we,tag⟩
  · intro yes
    haveₛ⟨a,av,z,zv,zero,ax⟩ := cv.tag_l k 0 xv
    haveₛ⟨t,tt,two⟩ := cv.numeral_l k xv 2
    haveₛ⟨w,we,tag⟩ := (row av zv zero ax tt two).mpr yes
    exact ⟨a,av,z,zv,t,tt,w,dst.2.1 w we,we,two,zero,ax,tag⟩

/-- 通过相同标号识别两种构造给出的列。
一边由截面闭包产生，一边由无参数定义产生。 -/
theoremₛ Rwc_s1_d.closed_tag_l (og : M.IsOrdinal γ) (lv : Ja_value_d A γ V)
    (cl : Ra_closed_d P V) (read : Rwc_s1_d dst P) (n : Nat) :
    ∃ G, Ra_closed_d G V ∧ Rwc_s1_d dst G ∧ M.MemberSubset G V ∧ Rnm_tagged_d n V P G ∧
      ∀ w, M.mem w G → ∃ v, Ra_tag_d n V w v := by
  haveₛ⟨G,cg,gv,col,only⟩ := cl.tag_l Z og lv n
  haveₛ⟨F,df,fv,other,tags⟩ := read.tag_l Z dst tv n
  have eq : G = F := by
    refine Z.1.eq_of_same_members G F fun w => ⟨fun wg => ?_,fun wf => ?_⟩
    · haveₛ⟨v,tag⟩ := only w wg
      obtain ⟨i,iv,num,pair⟩ := tag
      have tag : Ra_tag_d n V w v := ⟨i,iv,num,pair⟩
      have vv := (pair.mem_l M tv (gv w wg)).2
      exact (other v vv _ (gv _ wg) tag).mpr ((col v vv _ (gv _ wg) tag).mp wg)
    · haveₛ⟨v,tag⟩ := tags w wf
      obtain ⟨i,iv,num,pair⟩ := tag
      have tag : Ra_tag_d n V w v := ⟨i,iv,num,pair⟩
      have vv := (pair.mem_l M tv (fv w wf)).2
      exact (col v vv _ (fv _ wf) tag).mpr ((other v vv _ (fv _ wf) tag).mp wf)
  exact ⟨G,cg,eq.symm ▸ df,gv,col,only⟩

omit tv dst in
/-- 降层时保留图的第零列，再把能读出的构造谓词放进第三列。
这里 V 的第一投射可以严格小于它的高度。 -/
theoremₛ Rnm_diagram_d.repack_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lg : M.IsLimitOrdinal γ) (lv : Ja_value_d A γ V)
    (kv : M.MemberSubset κ V) (vy : M.MemberSubset V Y)
    (diag : Rnm_diagram_d k V Y B s E) (mark : Rwc_marker_d Y A B)
    (model : Rwc_model_d k ω X N κ W V E e S) :
    ∃ P d T, Rwc_model_d k ω X N κ W V P d T ∧ Rwc_marker_d V A P ∧
      Rwc_extension_d k ω X V E e P d := by
  have tv := ja_value_trans_l K lv
  have ca := ja_value_closed_l K lg.1 lv
  have dst := model.1
  have source := diag.predicate_l Z tv dst ca.1 vy
  have read := mark.sigma_l Z dst tv ca.1 vy source
  haveₛ⟨D,cd,fd,dv,r,u⟩ := (rwc_self_l Z dst).closed_tag_l Z tv dst lg.1 lv model.2.1 0
  haveₛ⟨G,cg,fg,gv,t,o⟩ := read.closed_tag_l Z tv dst lg.1 lv ca 3
  obtainₛ P,join := ⟪D ∪ G⟫
  have pv : M.MemberSubset P V := fun x h => ((join x).mp h).elim (dv x) (gv x)
  have zero : Rnm_tagged_d 0 V E P := by
    intro x xv w wv tag
    have no (wg : M.mem w G) : False := by
      haveₛ⟨_,g⟩ := o w wg
      cases (tag.unique_l k g).1
    exact (join w).trans ((or_iff_left no).trans (r _ xv _ wv tag))
  have three : Rnm_tagged_d 3 V A P := by
    intro x xv w wv tag
    have no (wd : M.mem w D) : False := by
      haveₛ⟨_,g⟩ := u w wd
      cases (tag.unique_l k g).1
    exact (join w).trans ((or_iff_right no).trans (t _ xv _ wv tag))
  haveₛ⟨φ,hφ,cf,law⟩ := fd.union_l Z dst fg join
  haveₛ⟨d,T,next,ext⟩ := model.change_l Z hw zero oa lx lg.1 lv kv (cd.join_l k cg join) pv hφ cf law
  exact ⟨P,d,T,next,.inr (.inr three),ext⟩

end YesMetaZFC.SetTheory.InnerModel
