import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaProgram

/-! # 以旧序选择新谓词语言中的见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R S i x a b A V n z h D p u v w α β E B L : M.Domain}
variable {s T K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R)
include Z hs

/-- 用构造谓词 A 的规范良序比较见证，原问题却在谓词 B 上解释。
只要在 B 的语言中能以存在式核验 A 的截面，就能统一定义这张选值图。 -/
theoremₛ Rdf_pure_d.skolem_l {C : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop}
    (rules : Rdf_pure_d hs C) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β X L) (amen : Ra_closed_d B X)
    (old : C (n := 2) (fun v => Ra_cut_d A (v 0) (v 1))) :
    C (n := 5) (fun v => Ra_sw_val_d k B X L (v 1) (v 2) (v 3) (v 4) (v 0)) := by
  have tr := ja_value_trans_l K lx
  -- 0 至 3 记录旧序列迹及序历史，4 至 7 记录新谓词迹及最小证书。
  have order : C (n := 13) (fun v =>
      Ra_osc_d (v 0) (v 3) (v 2) (v 1) (v 6) (v 5)) :=
    rules.lift (rp_delta_l Z hs tr
      (set! (D T p b _ S V _ _ _ _ _ _) ⟪⌜ra_osc_m⌝ₚ(D,b,p,T,V,S)⟫)
      (ra_osc_delta_l ..) (by closedₛ) (fun _ => ra_osc_sat_l k ..))
  have min : C (n := 13) (fun v =>
      Ra_sw_min_d k (v 4) (v 6) (v 5) (v 9) (v 10) (v 11) (v 12) (v 7) (v 8)) :=
    rules.lift (rp_delta_l Z hs tr
      (set! (_ _ _ _ E S V w x u a i s) ⟪⌜ra_sw_min_m⌝ₚ(E,V,S,u,a,i,s,w,x)⟫)
      (ra_sw_min_delta_l ..) (by closedₛ) (fun _ => ra_sw_min_sat_l k ..))
  have first := rules.rename old (Fin.cases (1 : Fin 13) (fun _ => 0))
  have second := rules.rename (rules.lift (rp_cut_l Z hs tr)) (Fin.cases (6 : Fin 13) (fun _ => 4))
  have test := rules.conj (rules.conj first order) (rules.conj second min)
  have out := rules.ex (rules.ex (rules.ex (rules.ex test)))
  apply rules.congr (rules.ex (rules.ex (rules.ex (rules.ex out))))
  intro v _
  refine Iff.trans ?_ (ra_sw_segment_l Z oa lx ob ord (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) amen)
  constructor
  · rintro ⟨w,wx,V,vx,S,sx,E,ex,b,bx,p,px,T,tx,D,dx,h⟩
    exact ⟨⟨w,wx⟩,⟨V,vx⟩,⟨S,sx⟩,⟨E,ex⟩,⟨b,bx⟩,⟨p,px⟩,⟨T,tx⟩,⟨D,dx⟩,h⟩
  · rintro ⟨w,V,S,E,b,p,T,D,h⟩
    exact ⟨w.val,w.property,V.val,V.property,S.val,S.property,E.val,E.property,b.val,b.property,
      p.val,p.property,T.val,T.property,D.val,D.property,h⟩

end YesMetaZFC.SetTheory.InnerModel
