import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaGraph
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth

/-! # 沿可定义谓词截取搬运存在程序
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S i x a b r A V n t h D F q p u v α m : M.Domain}
variable {E B s T U W σ τ p' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (src : Spred_d I c X B R) (amen : Ra_closed_d B X)
    (dst : Spred_d I b X C S)
    (cut : Rs_def_d dst (n := 2) (fun v => Ra_cut_d B (v 0) (v 1)))
include Z hw oa lx src amen dst cut

/-- 若第二个语言能定义第一个谓词的截取运算，就能在它里面重新读出
任意第一个语言的内部存在程序。只在见证所用的传递集合上截取一次。 -/
theoremₛ Ra_s1_subset_d.translate_l (dx : M.MemberSubset D X)
    (graph : Ra_s1_subset_d I ω c X D E) : Ra_s1_subset_d I ω b X D E := by
  haveₛ⟨a,n,F,r,m,s,u,i,code,mw,fn,ux,iw,read⟩ := graph
  have tr := ja_value_trans_l K lx
  have ax := ja_sformula_mem_l Z hw oa lx ux code.1
  have ix := ja_nat_subset_l Z hw lx ux _ iw
  have sx := rd_finite_seq_mem_l Z hw amen.1 ux mw fn
  let Φ := fun v : Fin 5 → M.Domain => Ra_swc_d k (v 4) (v 3) (v 2) (v 1) (v 0) u a i s
  have test : Rs_def_d dst Φ := by
    exact rs_delta_l Z dst (n := 5) tr envₛ[u,a,i,s] (by rowₛ)
      (set! (W R D U x u a i s) ⟪⌜ra_swc_m⌝ₚ(x,U,D,R,W,u,a,i,s)⟫)
      (ra_swc_delta_l ..) (by closedₛ) (fun _ => ra_swc_sat_l k ..)
  have cap := cut.reindex_l (Fin.cases (3 : Fin 5) (fun _ => 2))
  have def' : Rs_def_d dst (n := 1) (fun v => Ssk_wit_d I ω c X u a i s (v 0)) := by
    refine (cap.and_l test).exists_l.exists_l.exists_l.exists_l.congr_l fun v inside => ?_
    rw [ja_s1_witness_cert_l Z hw oa lx src amen code ax ux iw (inside 0)]
    constructor
    · rintro ⟨U,uu,T,tx,V,vx,W,wx,h⟩
      exact ⟨⟨U,uu⟩,⟨T,tx⟩,⟨V,vx⟩,⟨W,wx⟩,h⟩
    rintro ⟨U,T,V,W,h⟩
    exact ⟨U.val,U.property,T.val,T.property,V.val,V.property,W.val,W.property,h⟩
  haveₛ⟨W,defW,eq⟩ := def'.set_l Z dst hw tr (Φ := Ssk_wit_d I ω c X u a i s) dx
  exact Z.1.eq_of_same_members W E (fun t => (eq t).trans (read t).symm) ▸ defW

/-- 解释原语言不会把首次分离失败推迟。 -/
theoremₛ Ra_pr1_d.translate_l (p : Ra_pr1_d k ω c X σ) (q : Ra_pr1_d k ω b X τ) :
    M.MemberSubset τ σ := by
  rcases KP.ordinal_trichotomy_l k q.1 p.1 with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact p.1.transitive _ lt
  haveₛ⟨_,p',sub⟩ := ra_pr1_exists_l Z hw src (ja_value_trans_l K lx)
  obtain rfl := p.unique_l k p'
  haveₛ⟨E,miss,def'⟩ := p.2.1
  exact (q.2.2 _ gt ⟨E,miss,def'.translate_l Z hw oa lx src amen dst cut sub⟩).elim

end YesMetaZFC.SetTheory.InnerModel
