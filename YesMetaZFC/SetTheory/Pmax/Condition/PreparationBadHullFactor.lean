import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullStage
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullNames

/-! # 同一个 Lévy 泛型中的坏壳、后段编号和平稳投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 对实际有界坍缩泛型使用其真实首段限制。首段任一非半适当行都在同一有界
    扩张中得到平稳投影，θ 和终点 γ 在选取行之前已经固定。 -/
theorem co_lcoll_bad_hull_factor_l {ω κ δ θ γ V Vγ B R C S : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (κδ : M.mem κ δ) (δθ : M.mem δ θ) (θγ : M.mem θ γ)
    (rγ : M.IsRegularCardinal I γ) (sγ : M.IsStrongLimitCardinal I γ) (rankγ : V_d I γ Vγ)
    (rθ : M.IsRegularCardinal I θ)
    (sθ : M.IsStrongLimitCardinal I θ) (rank : V_d I θ V)
    (early : Lcoll_d I ω κ δ B R) (whole : Lcoll_d I ω κ γ C S)
    {G : M.Domain → Prop} (g : Generic_d M C S C G) :
    let F := extension_l M Z C S C G
    let IF := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l (lcoll_on_order_l Z whole).1 CM g)))
    ∃ (U : M.Domain → Prop) (gu : Generic_d M B R B U),
      let E := extension_l M Z B R B U
      let IE := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l (lcoll_on_order_l Z early).1 CM gu)))
      ∃ (b p : M.Domain) (a : M.Domain → E.Domain) (d : M.Domain → F.Domain) (j : E.Domain → F.Domain),
        U b ∧ (∀ x, ¬ M.mem x b) ∧ G p ∧ (∀ q, M.mem q B → (U q ↔ G q)) ∧
        (∀ x t, Check_d M b x t → Qval_d M B R B U t (a x)) ∧
        (∀ x t, Check_d M p x t → Qval_d M C S C G t (d x)) ∧
        Function.Injective a ∧ (∀ x y, E.mem y (a x) ↔ ∃ z, M.mem z x ∧ a z = y) ∧
        Function.Injective j ∧ (∀ x y, F.mem y (j x) ↔ ∃ z, E.mem z x ∧ j z = y) ∧
        (∀ x, j (a x) = d x) ∧
        (∀ X, Oc_stationary_d (a κ) X ↔ Oc_stationary_d (d κ) (j X)) ∧
        (∀ t X Y, Qval_d M B R B U t X → Qval_d M C S C G t Y → j X = Y) ∧
        ∀ A ν, Qval_d M B R B U ν A →
          (∀ X, E.mem X A → E.MemberSubset X (a κ)) → ¬ Sp_semiproper_d IE (a ω) (a κ) A →
          ∃ H D : E.Domain,
            (∀ x, E.mem x H ↔ Ng_mem_d M B R B U V x) ∧
            Co_bad_catalog_d IE (a ω) (a κ) H A D ∧
            (∃ w k μ s, Check_d M b ω w ∧ Check_d M b κ k ∧ Ng_name_d M B V μ ∧
              Qval_d M B R B U μ H ∧ Qval_d M B R B U s D ∧
              M.mem μ Vγ ∧ M.mem s Vγ ∧ Co_bad_recipe_d B R B w k μ ν s ∧
              Forces_d M B R B co_bad_catalog_s.code.erase ((co_bad_catalog_env_l w k μ ν).push s) b) ∧
            ∃ f T, Co_bad_projection_d IF (d κ) (j H) (j D) f T ∧
              ∃ b₁ τ, (∀ x, ¬ M.mem x b₁) ∧ M.mem b₁ C ∧ G b₁ ∧
                Lcoll_nice_sub_d M b₁ κ C τ ∧ M.mem τ Vγ ∧ Qval_d M C S C G τ T := by
  let F := extension_l M Z C S C G
  let O := (lcoll_on_order_l Z early).1
  let OF := (lcoll_on_order_l Z whole).1
  let CF := preserves_zfc_l OF CM g
  let ZF₀ := ZFC.models_zf_l CF
  let IF := kp_pair_l (ZF.modelsKP ZF₀)
  have ordγ := rγ.isCardinal.1
  have δγ := ordγ.transitive θ θγ δ δθ
  obtain ⟨BT,RT,J,Jread,tail⟩ := lcoll_tail_exists_l Z ω κ δ γ
  obtain ⟨U,gu,b,bu,a,ai,af,av,OT,Vt,gt,colt,close,_,_,p,pg,d,dv,df,di,
    t,tg,k,kv,kf,ki,φ,mem,inj,onto,ground,agree⟩ := lcoll_factor_agree_l CM hw
      (ordγ.transitive.memberSubset δγ) Jread whole early tail g
  let E := extension_l M Z B R B U
  let CE := preserves_zfc_l O CM gu
  let ZE := ZFC.models_zf_l CE
  let IE := kp_pair_l (ZF.modelsKP ZE)
  let Tm := extension_l E ZE (a BT) (a RT) (a BT) Vt
  let CT := preserves_zfc_l OT CE gt
  let ZT := ZFC.models_zf_l CT
  let IT := kp_pair_l (ZF.modelsKP ZT)
  obtain ⟨inv,right⟩ := Classical.axiomOfChoice onto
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
  obtain ⟨_,b₀,empty,bB,top⟩ := lcoll_on_order_l Z early
  obtain ⟨q,qu⟩ := gu.inhabited
  have b₀u := gu.upward q b₀ qu bB (top q (gu.proper q qu).1)
  have av₀ := check_map_change_l O Z gu bu b₀u a av
  obtain ⟨_,wE,kE,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O hw hκ
    (lcoll_on_closed_l CM hw early).1 gu bu a ai af av
  have kept X : Oc_stationary_d (a κ) X ↔ Oc_stationary_d (d κ) (j X) := by
    have r := (closed_stationary_l OT CE gt wE kE close tg k ki kf kv X).symm.trans
      (prep_iso_stationary_l inv ent inv_onto (κ := k (a κ)) (S := k X)).symm
    exact jc κ ▸ r
  refine ⟨U,gu,b₀,p,a,d,j,b₀u,empty,pg,agree,av₀,dv,ai,af,inv_inj.comp ki,jf,jc,kept,?_,?_⟩
  · intro s X Y vX vY
    have eq := lcoll_factor_name_l CM (ordγ.transitive.memberSubset δγ) whole early g gu agree pg d dv
      bu a ai af av ZT φ mem inj onto k ki kf ground (qval_name_l vX) vY vX
    exact (congrArg inv eq).symm.trans (left Y)
  intro A ν vν sub bad
  obtain ⟨H,D,_,_,κH,size,get,spec,stat⟩ :=
    co_lcoll_bad_hull_stage_l CM hw hκ κδ δθ rθ sθ rank early O empty gu b₀u a ai af av₀ sub bad
  have θJ := (Jread θ).mpr ⟨θγ,fun θδ => KP.mem_irrefl_d K θ
    ((ordγ.mem θγ).transitive δ δθ θ θδ)⟩
  obtain ⟨f,T,proj⟩ := co_lcoll_bad_projection_l CE wE kE κH ((image_member_l a ai af).mpr θJ) size
    colt OT gt tg k ki kf kv (fun X hX => let h := (spec X).mp hX; ⟨h.1,h.2.1⟩) stat
  let ρ : Env Tm 5 := ⟨fun i => [k (a κ),k H,k D,f,T].get i,fun _ => T⟩
  let ψ : Formula 1 5 := co_bad_projection_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have sat : Formula.satisfies ρ ψ := (co_bad_projection_sat_l IT ZT.1 ρ ..).mpr proj
  have res := (co_bad_projection_sat_l IF ZF₀.1 (image_env_l inv ρ)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp ((formula_image_l inv inv_onto ent ψ ρ).mp sat)
  have r : Co_bad_projection_d IF (j (a κ)) (j H) (j D) (inv f) (inv T) := res
  have proj' : Co_bad_projection_d IF (d κ) (j H) (j D) (inv f) (inv T) := jc κ ▸ r
  obtain ⟨w,k₀,μ,s,cw,ck,nμ,vμ,vs,force,recipe⟩ := co_bad_catalog_values_l CM O gu b₀u a av₀ vν get spec
  have κγ := ordγ.transitive δ δγ κ κδ
  have wκ : M.mem ω κ := (hκ.2 ω (hw.isOrdinal K)).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have wγ := ordγ.transitive κ κγ ω wκ
  have BV := ((lcoll_on_inacc_v_mem_l CM hw wγ rγ sγ κγ rankγ).2 δ δ B R δγ (fun _ h => h) early).1
  have μV := co_ng_name_rank_l Z rankγ rγ.isLimitOrdinal BV (ZF.v_mem_l I Z rank rankγ θγ) nμ
  have sV := co_bad_recipe_rank_l Z rankγ rγ.isLimitOrdinal BV μV (qval_name_l vs) recipe
  refine ⟨H,D,get,spec,⟨w,k₀,μ,s,cw,ck,nμ,vμ,vs,μV,sV,recipe,force⟩,inv f,inv T,proj',?_⟩
  obtain ⟨_,b₁,em₁,b₁C,top₁⟩ := lcoll_on_order_l Z whole
  have b₁G := g.upward p b₁ pg b₁C (top₁ p (g.proper p pg).1)
  obtain ⟨τ,nτ,τV,τT⟩ := lcoll_nice_sub_from_ext_l CM hw wγ hκ
    κγ rγ sγ rankγ whole OF em₁ b₁C g b₁G pg d di df dv proj'.2.1.1
  exact ⟨b₁,τ,em₁,b₁C,b₁G,nτ,τV,τT⟩

end YesMetaZFC.SetTheory.Pmax
