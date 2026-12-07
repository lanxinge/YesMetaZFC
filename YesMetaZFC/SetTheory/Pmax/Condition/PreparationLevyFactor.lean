import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperFactor

/-! # 实际 Lévy 初段限制在全扩张中的值嵌入 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 沿真实初段限制取得成员满嵌入。它逐点同步地面检查名与全部初段名称，
    并在同一个嵌入上保留 κ 上的平稳性。 -/
theorem co_lcoll_factor_over_l {ω κ δ γ B R C S : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (sub : M.MemberSubset δ γ)
    (early : Lcoll_d I ω κ δ B R) (whole : Lcoll_d I ω κ γ C S)
    {G : M.Domain → Prop} (g : Generic_d M C S C G) :
    let F := extension_l M Z C S C G
    ∃ (U : M.Domain → Prop) (_ : Generic_d M B R B U),
      let E := extension_l M Z B R B U
      ∃ (b p : M.Domain) (a : M.Domain → E.Domain) (d : M.Domain → F.Domain) (j : E.Domain → F.Domain),
        U b ∧ G p ∧ (∀ q, M.mem q B → (U q ↔ G q)) ∧
        (∀ x t, Check_d M b x t → Qval_d M B R B U t (a x)) ∧
        (∀ x t, Check_d M p x t → Qval_d M C S C G t (d x)) ∧
        Function.Injective a ∧ (∀ x y, E.mem y (a x) ↔ ∃ z, M.mem z x ∧ a z = y) ∧
        Function.Injective d ∧ (∀ x y, F.mem y (d x) ↔ ∃ z, M.mem z x ∧ d z = y) ∧
        Function.Injective j ∧ (∀ x y, F.mem y (j x) ↔ ∃ z, E.mem z x ∧ j z = y) ∧
        (∀ x, j (a x) = d x) ∧
        (∀ X, Oc_stationary_d (a κ) X ↔ Oc_stationary_d (d κ) (j X)) ∧
        ∀ t X Y, Qval_d M B R B U t X → Qval_d M C S C G t Y → j X = Y := by
  let F := extension_l M Z C S C G
  let O := (lcoll_on_order_l Z early).1
  obtain_dep ⟨BT,RT,J,Jread,tail⟩ := lcoll_tail_exists_l Z ω κ δ γ
  obtain_dep ⟨U,gu,b,bu,a,ai,af,av,OT,Vt,gt,_,close,_,_,p,pg,d,dv,df,di,
    t,tg,k,kv,kf,ki,φ,mem,inj,onto,ground,agree⟩ := lcoll_factor_agree_l CM hw sub Jread whole early tail g
  let E := extension_l M Z B R B U
  let CE := preserves_zfc_l O CM gu
  let ZE := ZFC.models_zf_l CE
  let Tm := extension_l E ZE (a BT) (a RT) (a BT) Vt
  let ZT := ZFC.models_zf_l (preserves_zfc_l OT CE gt)
  obtain_dep ⟨inv,right⟩ := Classical.axiomOfChoice onto
  have left x : inv (φ x) = x := inj (right (φ x))
  have inv_inj : Function.Injective inv := fun x y eq => (right x).symm.trans ((congrArg φ eq).trans (right y))
  have inv_onto : Function.Surjective inv := fun x => ⟨φ x,left x⟩
  have ent x y : Tm.mem x y ↔ F.mem (inv x) (inv y) := by
    simpa only [right] using (mem (inv x) (inv y)).symm
  let j : E.Domain → F.Domain := inv ∘ k
  have jc x : j (a x) = d x := (congrArg inv (ground x)).symm.trans (left (d x))
  have jf x y : F.mem y (j x) ↔ ∃ z, E.mem z x ∧ j z = y := by
    rw [← left y]
    exact ((ent (φ y) (k x)).symm.trans (kf x (φ y))).trans
      (exists_congr fun z => and_congr_right fun _ =>
        ⟨fun h => congrArg inv h,fun h => (right (k z)).symm.trans ((congrArg φ h).trans (right (φ y)))⟩)
  obtain_dep ⟨_,wE,kE,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O hw hκ
    (lcoll_on_closed_l CM hw early).1 gu bu a ai af av
  have kept X : Oc_stationary_d (a κ) X ↔ Oc_stationary_d (d κ) (j X) := by
    have r := (closed_stationary_l OT CE gt wE kE close tg k ki kf kv X).symm.trans
      (prep_iso_stationary_l inv ent inv_onto (κ := k (a κ)) (S := k X)).symm
    exact jc κ ▸ r
  refine_pack ⟨U,gu,b,p,a,d,j,bu,pg,agree,av,dv,ai,af,di,df,inv_inj.comp ki,jf,jc,kept,?_⟩
  intro s X Y vX vY
  have eq := lcoll_factor_name_l CM sub whole early g gu agree pg d dv bu a ai af av ZT φ mem inj onto
    k ki kf ground (qval_name_l vX) vY vX
  exact (congrArg inv eq).symm.trans (left Y)

end YesMetaZFC.SetTheory.Pmax
