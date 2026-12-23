import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformPrevious

/-! # 低级二元关系的统一查询
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i y a b r A n z t h D F q p u v w : M.Domain}
variable {α χ u' w' E B Q s T a' y' τ κ θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include prior

/-- 把任意低级二元关系放到固定列，允许第二个实参随表而变。
在首行把它直接用作默认值，在后继行把它与查询所用的小表配对。 -/
theoremₛ Rk_prev_d.query_l {Φ : M.Domain → M.Domain → Prop}
    (test : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1))) :
    ∃ u t, M.mem u X ∧ M.mem t X ∧ ∀ y, M.mem y X → ∀ p, KPair_d M p u y →
      ∀ κ Q, M.IsOrdinal κ → M.MemberSubset κ X → Rth_at_d D κ p Q →
      ∀ i, M.mem i κ → (Rd_entry_d i t Q ↔ Φ i y) := by
  have tr := ja_value_trans_l K lx
  cases g with
  | one =>
    haveₛ⟨a,n,F,r,j,s,code,jw,sx,run⟩ := Rs_def_d.binary_program_l Z hs hw tr cl.1 (Φ := Φ) test
    have ax := ja_sformula_mem_l Z hw oa lx sx code.1
    have jx := ja_nat_subset_l Z hw lx sx _ jw
    haveₛ⟨u,tag⟩ := pc_triple_exists_l k a j s
    have ux := cl.1 .triple a j s ax jx sx u (rd_triple_value_l Z.1 tag)
    haveₛ⟨t,tx,col⟩ := rg_column_l Z hs hw tr cl.1
    refine ⟨u,t,ux,tx,fun y yx p pair κ Q ok kx hit i ik =>
      (col.base_l prior.row hit ok kx).trans ((and_iff_right ik).trans ?_)⟩
    have exactAt := (rs_run_iff_l Z hs hw oa lx cl (kx _ ik) yx code jw sx).trans (run _ _ yx (kx _ ik))
    refine ⟨?_,fun h => ⟨u,y,a,j,s,pair,tag,exactAt.mpr h⟩⟩
    rintro ⟨_,_,_,_,_,key,tag',h⟩
    obtain ⟨rfl,rfl⟩ := I.injective pair key
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
    exact exactAt.mp h
  | step _ _ E τ =>
    obtain ⟨⟨_,stage⟩,next⟩ := prior
    haveₛ⟨_,_,_,_,_,height,sub⟩ := stage.layer.initial
    have low : M.MemberSubset τ X := fun _ h => sub _ ((height _).mp h).1
    obtain ⟨χ,def',read⟩ := test
    let rel := fun i h => ∃ w, M.mem w X ∧ ∃ y, M.mem y X ∧
      KPair_d M h y w ∧ χ (fun j => [w,i,y].get j)
    haveₛ⟨z,zx⟩ := hs.1.2.1
    have pack : Rs_def_d hs (n := 4) (fun v => KPair_d M (v 3) (v 0) (v 1)) :=
      rs_delta_l Z hs tr envₛ[z] (by rowₛ) (set! (y w _ p _) ⟪⌜kpair0_m⌝ₚ(p,y,w)⟫)
        (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
    have ask : Rs_def_d hs (n := 2) (fun v => rel (v 0) (v 1)) := by
      let arg : Fin 3 → Fin 4 := fun j => [1,2,0].get j
      refine (pack.and_l (def'.reindex_l arg)).exists_l.exists_l.congr_l fun v _ => ?_
      refine exists_congr fun w => and_congr_right fun _ => exists_congr fun y =>
        and_congr_right fun _ => and_congr Iff.rfl (iff_of_eq (congrArg χ ?_))
      rowₛ
    haveₛ⟨a,n,F,r,j,s,code,jw,sx,run⟩ := Rs_def_d.binary_program_l Z hs hw tr cl.1 (Φ := rel) ask
    have ax := ja_sformula_mem_l Z hw oa lx sx code.1
    have jx := ja_nat_subset_l Z hw lx sx _ jw
    haveₛ⟨u,tag⟩ := pc_triple_exists_l k a j s
    have ux := cl.1 .triple a j s ax jx sx u (rd_triple_value_l Z.1 tag)
    haveₛ⟨t,tx,col⟩ := rk_column_l Z hs hw tr cl.1
    refine ⟨u,t,ux,tx,fun y yx p pair κ Q ok kx hit i ik =>
      (col.next_l cl.1 low next hit ok kx).trans ((and_iff_right ik).trans ?_)⟩
    have ix := kx _ ik
    have exactAt {h w} (wx : M.mem w X) (key : KPair_d M h y w) :
        Rs_run_d hs i h a j s ↔ χ (Fin.cases w (fun j : Fin 2 => [i,y].get j)) := by
      have hx := cl.1 .opair y w y yx wx yx h (rd_opair_value_l Z.1 key)
      refine (rs_run_iff_l Z hs hw oa lx cl ix hx code jw sx).trans ((run h i hx ix).trans ?_)
      have eq : (fun j : Fin 3 => [w,i,y].get j) = Fin.cases w (fun j : Fin 2 => [i,y].get j) := by rowₛ
      rw [← eq]
      refine ⟨?_,fun h => ⟨w,wx,y,yx,key,h⟩⟩
      rintro ⟨_,_,_,_,pair',ans⟩
      obtain ⟨rfl,rfl⟩ := I.injective key pair'
      exact ans
    refine Iff.trans ?_ (read (fun j => [i,y].get j) (by rowₛ)).symm
    constructor
    · rintro ⟨b,bt,q,qx,T,Tx,line,v,⟨r,qt,w,bw,pw⟩,p',w',u',y',a',j',s',h,key,pair',tag',yh,ans⟩
      obtain ⟨rfl,rfl⟩ := I.injective pw key
      obtain ⟨rfl,rfl⟩ := I.injective pair pair'
      obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
      have input : Rg_input_d X E τ w := ⟨b,bt,q,qx,T,Tx,line,r,qt,bw⟩
      exact ⟨w,input,(exactAt (input.mem_l Z cl.1 low) yh).mp ans⟩
    rintro ⟨w,input,yes⟩
    haveₛ⟨h,yw⟩ := I.total y w
    have ans := (exactAt (input.mem_l Z cl.1 low) yw).mpr yes
    obtain ⟨b,bt,q,qx,T,Tx,line,r,qt,bw⟩ := input
    haveₛ⟨v,pw⟩ := I.total p w
    exact ⟨b,bt,q,qx,T,Tx,line,v,⟨r,qt,w,bw,pw⟩,p,w,u,y,a,j,s,h,pw,pair,tag,yw,ans⟩

end YesMetaZFC.SetTheory.InnerModel
