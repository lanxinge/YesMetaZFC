import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeNextQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeSubset

/-! # 单表查询的升阶与否定
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x y a b r A n z t D F q p u v w α χ : M.Domain}
variable {E B Q s T G a' x' y' i' σ τ θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

theoremₛ Rg_set_d.answer_l (sx : M.MemberSubset σ X)
    (next : Rth_next_d k ω c X θ D σ G) (set : Rg_set_d k ω c X D σ E) :
    ∃ a i s v z, M.mem a X ∧ M.mem i X ∧ M.mem s X ∧ M.mem v X ∧ M.mem z X ∧
      ∀ x p Q, M.mem x X → Se_quad_d p x a i s → Rth_at_d G ω p Q →
        (Rd_entry_d z v Q ↔ M.mem x E) := by
  obtain ⟨a,n,F,r,i,iw,s,sX,code,read⟩ := set
  have tr := ja_value_trans_l K lx
  have ax := ja_sformula_mem_l Z hw oa lx sX code.1
  have low := ja_nat_subset_l Z hw lx sX
  haveₛ⟨z,_,zw⟩ := hw.1.1
  haveₛ⟨v,vx,query⟩ := rg_sentence_l Z hs hw tr cl.1
  refine ⟨a,i,s,v,z,ax,low _ iw,sX,vx,low _ zw,fun x p Q xx pack hit => ?_⟩
  refine (query.next_l cl.1 sx next hit (hw.isOrdinal k) low).trans
    ((and_iff_right zw).trans (Iff.trans ?_ ((read x).trans (and_iff_right xx)).symm))
  constructor
  · rintro ⟨b,bs,q,qx,T,tx,line,u,⟨w,qt,y,bw,py⟩,p',y',x',a',i',s',key,tag,run⟩
    obtain ⟨rfl,rfl⟩ := I.injective py key
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (se_quad_l.mp pack).unique_l (se_quad_l.mp tag)
    have input : Rg_input_d X D σ y := ⟨b,bs,q,qx,T,tx,line,w,qt,bw⟩
    exact ⟨y,input,(rs_run_iff_l Z hs hw oa lx cl xx (input.mem_l Z cl.1 sx) code iw sX).mp run⟩
  rintro ⟨y,input,yes⟩
  have run := (rs_run_iff_l Z hs hw oa lx cl xx (input.mem_l Z cl.1 sx) code iw sX).mpr yes
  obtain ⟨b,bs,q,qx,T,tx,line,w,qt,bw⟩ := input
  haveₛ⟨u,py⟩ := I.total p y
  exact ⟨b,bs,q,qx,T,tx,line,u,⟨w,qt,y,bw,py⟩,p,y,x,a,i,s,py,pack,run⟩

/-- 对上一行的一次询问，在下一行中以准确表的同一槽判定肯定和否定。
两个方向都要求找到表，故缺少表不能当作阴性答案。 -/
theoremₛ Rg_set_d.verdict_l (sx : M.MemberSubset σ X)
    (next : Rth_next_d k ω c X θ D σ G) (full : Rth_full_d X G ω)
    (wx : M.mem ω X) (wt : M.mem ω τ) (set : Rg_set_d k ω c X D σ E) (o : Bool) :
    Rg_def_d hs G τ (n := 1) (fun q => if o then M.mem (q 0) E else ¬ M.mem (q 0) E) := by
  haveₛ⟨a,i,s,v,z,ax,ix,sX,vx,zx,query⟩ := set.answer_l Z hw oa lx hs cl sx next
  have tr := ja_value_trans_l K lx
  let χ := fun t => if o then Rd_entry_d z v t else ¬ Rd_entry_d z v t
  have matrix : Rs_def_d hs (n := 4) (fun q => (Se_quad_d (q 1) (q 3) a i s ∧
      Rd_triple_d (q 2) ω (q 1) (q 0)) ∧ χ (q 0)) := by
    have key : Rs_def_d hs (n := 4) (fun q => Se_quad_d (q 1) (q 3) a i s ∧
        Rd_triple_d (q 2) ω (q 1) (q 0)) :=
      rs_delta_l Z hs (n := 4) tr envₛ[a,i,s,ω] (by rowₛ)
        (set! (Q p w x a i s ω) ⟪⌜se_quad_m⌝ₚ(p,x,a,i,s) ∧ ⌜rd_triple0_m⌝ₚ(w,ω,p,Q)⟫)
        (.conj (se_quad_delta_l ..) (rd_triple0_delta_l ..)) (by closedₛ)
        (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (se_quad_sat_l Z.1 ..)
          (rd_triple0_sat_l Z.1 ..)))
    apply key.and_l
    let φ : Formula 1 6 := set! (Q _ _ _ z v) ⟪⌜rd_entry0_m⌝ₚ(z,v,Q)⟫
    have closed : φ.FreeClosed := by closedₛ
    cases o
    · exact rs_delta_l Z hs (n := 4) tr envₛ[z,v] (by rowₛ) (.neg φ)
        (.neg (rd_entry0_delta_l ..)) closed (fun _ => (Formula.satisfies_neg_iff ..).trans
          (not_congr (rd_entry0_sat_l Z.1 ..)))
    · exact rs_delta_l Z hs (n := 4) tr envₛ[z,v] (by rowₛ) φ
        (rd_entry0_delta_l ..) closed (fun _ => rd_entry0_sat_l Z.1 ..)
  refine ⟨_,matrix.exists_l.exists_l,fun q inside => ?_⟩
  have iff' {Q p} (pack : Se_quad_d p (q 0) a i s) (line : Rth_at_d G ω p Q) :
      χ Q ↔ (if o then M.mem (q 0) E else ¬ M.mem (q 0) E) := by
    unfold χ
    rw [query _ _ _ (inside 0) pack line]
  constructor
  · intro yes
    haveₛ⟨p,key⟩ := rd_quad_exists_l k (q 0) a i s
    have px := key.closed_l k cl.1 (inside 0) ax ix sX
    haveₛ⟨Q,qx,line⟩ := full p px
    haveₛ⟨w,tag⟩ := pc_triple_exists_l k ω p Q
    have pack := se_quad_l.mpr key
    exact ⟨w,⟨ω,wt,p,px,Q,qx,line,tag⟩,p,px,Q,qx,⟨pack,tag⟩,(iff' pack line).mpr yes⟩
  rintro ⟨w,⟨b,_,r,_,t,_,line,key⟩,p,_,Q,_,⟨pack,tag⟩,yes⟩
  have spec : Rd_triple_d w ω p Q := tag
  obtain ⟨rfl,rfl,rfl⟩ := spec.unique_l key
  exact (iff' pack line).mp yes

end YesMetaZFC.SetTheory.InnerModel
