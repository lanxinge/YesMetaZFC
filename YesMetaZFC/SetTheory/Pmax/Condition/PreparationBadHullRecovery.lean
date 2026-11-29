import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullBudget
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLevyFactor

/-! # 在接受预算条件的泛型中恢复原坏壳投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 中段的原投影和预算段的平稳交可在任意接受 q 的实际泛型中同时求值。
    由此取得同一扩张中的平稳交子集，每一点都读取原坏壳名称的实际值。 -/
theorem co_lcoll_bad_proj_recover_l {ω κ γ ζ C S L Q b c μ s ν σ τ r q : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (sub : M.MemberSubset γ ζ)
    (middle : Lcoll_d I ω κ γ C S) (bounded : Lcoll_d I ω κ ζ L Q)
    (empty : ∀ x, ¬ M.mem x b) (check : Check_d M b κ c)
    (nμ : Name_d M C μ) (ns : Name_d M C s) (nν : Name_d M C ν) (nσ : Name_d M C σ)
    (nτ : Name_d M L τ) (rC : M.mem r C)
    (proj : Forces_d M C S C co_bad_proj_m (co_bad_proj_env_l c μ s ν σ) r)
    (qr : Below_d M L Q L q r)
    (hit : Forces_d M L Q L (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => L⟩ q)
    {G : M.Domain → Prop} (g : Generic_d M L Q L G) (qG : G q) :
    let E := extension_l M Z L Q L G
    let IE := kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z bounded).1 Z g))
    ∃ (e : M.Domain → E.Domain) (H D f T Y X : E.Domain),
      Qval_d M L Q L G c (e κ) ∧
      Qval_d M L Q L G μ H ∧ Qval_d M L Q L G s D ∧ Qval_d M L Q L G ν f ∧
      Qval_d M L Q L G σ T ∧ Qval_d M L Q L G τ Y ∧
      Co_bad_projection_d IE (e κ) H D f T ∧
      Oc_stationary_d (e κ) X ∧ E.MemberSubset X T ∧ E.MemberSubset X Y := by
  let Oγ := (lcoll_on_order_l Z middle).1
  let O := (lcoll_on_order_l Z bounded).1
  let E := extension_l M Z L Q L G
  let ZE := preserves_zf_l O Z g
  have incl := lcoll_on_sub_l (ZF.modelsKP Z) sub middle bounded
  obtain ⟨U,gu,d,p,a,e,j,du,pg,agree,av,ev,_,_,_,_,ji,jf,jc,keep,values⟩ :=
    co_lcoll_factor_over_l CM hw hκ sub middle bounded g
  let F := extension_l M Z C S C U
  let ZF₀ := preserves_zf_l Oγ Z gu
  obtain ⟨_,bγ,ebγ,bγC,top⟩ := lcoll_on_order_l Z middle
  have beq : bγ = b := Z.1.eq_of_same_members _ _ fun x =>
    ⟨fun h => (ebγ x h).elim,fun h => (empty x h).elim⟩
  have bU : U b := beq ▸ gu.upward d bγ du bγC (top d (gu.proper d du).1)
  have rU := (agree r rC).mpr (g.upward q r qG (incl.1 r rC) qr.2.2)
  have cv := check_map_change_l Oγ Z gu du bU a av κ c check
  obtain ⟨H,vH⟩ := name_value_l (R := S) (z := C) (U := U) nμ
  obtain ⟨D,vD⟩ := name_value_l (R := S) (z := C) (U := U) ns
  obtain ⟨f,vf⟩ := name_value_l (R := S) (z := C) (U := U) nν
  obtain ⟨T,vT⟩ := name_value_l (R := S) (z := C) (U := U) nσ
  have image t X (v : Qval_d M C S C U t X) : Qval_d M L Q L G t (j X) := by
    obtain ⟨Y,hY⟩ := name_value_l (R := Q) (z := L) (U := G) (incl.2.2.2.2 t (qval_name_l v))
    exact (values t X Y v hY).symm ▸ hY
  have cv' : Qval_d M L Q L G c (e κ) := jc κ ▸ image c (a κ) cv
  let ξ := co_bad_proj_env_l (N := F) (a κ) H D f T
  have read : ∀ i, Qval_d M C S C U ((co_bad_proj_env_l c μ s ν σ).bound i) (ξ.bound i) :=
    Fin.cases cv (Fin.cases vH (Fin.cases vD (Fin.cases vf (fun _ => vT))))
  have closed : co_bad_proj_m.FreeClosed := co_bad_projection_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  have sat := (forcing_closed_truth_l Z Oγ gu co_bad_proj_m closed (co_bad_proj_env_l c μ s ν σ)
    ξ read).mp ⟨r,rU,proj⟩
  have d : Co_bad_projection_d (kp_pair_l (ZF.modelsKP ZF₀)) (a κ) H D f T :=
    (co_bad_projection_sat_l (kp_pair_l (ZF.modelsKP ZF₀)) ZF₀.1 ξ
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp sat
  have kept := (keep T).mp d.2.1
  rw [← jc κ] at kept
  have d' : Co_bad_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e κ) (j H) (j D) (j f) (j T) :=
    jc κ ▸ co_bad_projection_image_l ZF₀ ZE j ji jf d kept
  obtain ⟨Y,vY⟩ := name_value_l (R := Q) (z := L) (U := G) nτ
  let φ : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  let ρ : Env M 3 := ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => L⟩
  let ξ' : Env E 3 := ⟨Fin.cases (e κ) (Fin.cases (j T) (fun _ => Y)),fun _ => Y⟩
  have h := (forcing_closed_truth_l Z O g φ (ns_inter_stat_closed_l _ _ _ rfl rfl rfl) ρ ξ'
    (Fin.cases cv' (Fin.cases (image σ T vT) (fun _ => vY)))).mp ⟨q,qG,hit⟩
  obtain ⟨X,st,sT,sY⟩ := (ns_inter_stat_sat_l ξ' (.bound 0) (.bound 1) (.bound 2)).mp h
  exact ⟨e,j H,j D,j f,j T,Y,X,cv',image μ H vH,image s D vD,image ν f vf,image σ T vT,vY,d',st,sT,sY⟩

/-- 在任意较长的实际坍缩中恢复同一个坏壳投影和有界平稳交。
    全程沿同一个真实限制，逐名识别其值。 -/
theorem co_lcoll_bad_proj_over_l {ω κ γ ζ Λ C S L Q P R b c μ s ν σ τ r q : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω)
    (sub : M.MemberSubset γ ζ) (sub' : M.MemberSubset ζ Λ)
    (middle : Lcoll_d I ω κ γ C S) (bounded : Lcoll_d I ω κ ζ L Q)
    (whole : Lcoll_d I ω κ Λ P R) (empty : ∀ x, ¬ M.mem x b) (check : Check_d M b κ c)
    (nμ : Name_d M C μ) (ns : Name_d M C s) (nν : Name_d M C ν) (nσ : Name_d M C σ)
    (nτ : Name_d M L τ) (rC : M.mem r C)
    (proj : Forces_d M C S C co_bad_proj_m (co_bad_proj_env_l c μ s ν σ) r)
    (qr : Below_d M L Q L q r)
    (hit : Forces_d M L Q L (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => L⟩ q)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (qg : G q) (bg : G b)
    (e : M.Domain → (extension_l M Z P R P G).Domain)
    (ev : ∀ x t, Check_d M b x t → Qval_d M P R P G t (e x)) :
    let E := extension_l M Z P R P G
    let IE := kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z whole).1 Z g))
    ∃ H D f T Y X : E.Domain,
      Qval_d M P R P G μ H ∧ Qval_d M P R P G s D ∧ Qval_d M P R P G ν f ∧
      Qval_d M P R P G σ T ∧ Qval_d M P R P G τ Y ∧
      Co_bad_projection_d IE (e κ) H D f T ∧
      Oc_stationary_d (e κ) X ∧ E.MemberSubset X T ∧ E.MemberSubset X Y := by
  let O := (lcoll_on_order_l Z whole).1
  let OL := (lcoll_on_order_l Z bounded).1
  let E := extension_l M Z P R P G
  have incl := lcoll_on_sub_l (ZF.modelsKP Z) sub' bounded whole
  obtain ⟨U,gu,d,p,a,e₀,j,du,pg,agree,av,ev₀,_,_,_,_,ji,jf,jc,keep,values⟩ :=
    co_lcoll_factor_over_l CM hw hκ sub' bounded whole g
  have qb := (agree q qr.1).mpr qg
  obtain ⟨a₀,H,D,f,T,Y,X,vκ,vH,vD,vf,vT,vY,old,stat,sT,sY⟩ :=
    co_lcoll_bad_proj_recover_l CM hw hκ sub middle bounded empty check nμ ns nν nσ nτ rC proj qr hit gu qb
  obtain ⟨_,b₀,eb,b₀L,top⟩ := lcoll_on_order_l Z bounded
  have beq : b₀ = b := Z.1.eq_of_same_members _ _ fun x => ⟨fun h => (eb x h).elim,fun h => (empty x h).elim⟩
  have bu : U b := beq ▸ gu.upward d b₀ du b₀L (top d (gu.proper d du).1)
  have kEq : a₀ κ = a κ := qval_unique_l vκ (check_map_change_l OL Z gu du bu a av κ c check)
  have eEq : e₀ κ = e κ := (gval_check_map_l O Z g pg e₀ ev₀ κ (e κ)).mp
    ((gval_check_map_l O Z g bg e ev κ (e κ)).mpr rfl)
  have jk : j (a κ) = e κ := (jc κ).trans eEq
  have eval t A (v : Qval_d M L Q L U t A) : Qval_d M P R P G t (j A) := by
    obtain ⟨A',v'⟩ := name_value_l (R := R) (z := P) (U := G) (incl.2.2.2.2 t (qval_name_l v))
    exact (values t A A' v v').symm ▸ v'
  have old' : Co_bad_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l OL Z gu))) (a κ) H D f T :=
    kEq ▸ old
  have stT := (keep T).mp old'.2.1
  rw [← jc κ] at stT
  have proj' := co_bad_projection_image_l (preserves_zf_l OL Z gu) (preserves_zf_l O Z g) j ji jf old' stT
  have submap {A B} (h : (extension_l M Z L Q L U).MemberSubset A B) : E.MemberSubset (j A) (j B) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (jf A x).mp hx
    exact (jf B (j y)).mpr ⟨y,h y hy,rfl⟩
  exact ⟨j H,j D,j f,j T,j Y,j X,eval μ H vH,eval s D vD,eval ν f vf,eval σ T vT,eval τ Y vY,
    jk ▸ proj',eEq ▸ (keep X).mp (kEq ▸ stat),submap sT,submap sY⟩

end YesMetaZFC.SetTheory.Pmax
