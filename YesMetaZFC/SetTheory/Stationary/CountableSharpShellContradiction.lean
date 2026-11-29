import YesMetaZFC.SetTheory.Stationary.CountableSharpBadShell
import YesMetaZFC.SetTheory.Stationary.CountableSharpShellCompare
import YesMetaZFC.SetTheory.Stationary.CountableSharpShellRead

/-! # 原小滤子的坏壳见证在同一个塔扩张中矛盾 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
local notation "Ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 塔目标产生的坏见证用同一小滤子读回。正负根均在完整任务域上经 SH11
    与塔中的实际 sharp 集合比较，因此两种坏见证都不可能。 -/
theorem cr_shell_witness_false_l {N : Structure.{v}} {ω η B S L o κ P R : M.Domain}
    {χ V X c RX α₀ ρ m W d RW α U K b : M.Domain}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (height : M.IsSetFunctionFromTo I η ω L) (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (lim : M.IsLimitOrdinal ρ) (bound : ∀ i h, Rd_entry_d i h η → M.mem h ρ)
    (below : M.mem ρ m) (meas : Measurable_d I m) (acc : Acc M.mem m) (rankm : V_d I m W)
    (κa : M.mem κ α) (αm : M.mem α m) (wa : M.mem ω α)
    (regα : M.IsRegularCardinal I α) (strα : M.IsStrongLimitCardinal I α)
    (rU : V_d I α U) (bU : M.mem B U) (sU : M.mem S U)
    (prod : Fp_product_d Z ω η B S) (rK : V_d I κ K)
    (pK : M.mem P K) (rK' : M.mem R K) (χκ : M.mem χ κ)
    (wχ : M.mem ω χ) (regχ : M.IsRegularCardinal I χ) (strχ : M.IsStrongLimitCardinal I χ)
    (rV : V_d I χ V) (sub : M.MemberSubset V X)
    (tr : M.TransitiveSet X) (src : Smem_d I c X RX) (dst : Smem_d I d W RW)
    (O : Cond_order_d M P R P) (ZN : N.Models ZF)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (gb : G b)
    (i : M.Domain → (Ext M Z P R P G).Domain) (ii : Function.Injective i)
    (ifull : ∀ a x, (Ext M Z P R P G).mem x (i a) ↔ ∃ s, M.mem s a ∧ i s = x)
    (ic : ∀ a t, Check_d M b a t → Qval_d M P R P G t (i a))
    (π : N.Domain → (Ext M Z P R P G).Domain) (pi : Function.Injective π)
    (pf : ∀ a x, (Ext M Z P R P G).mem x (π a) ↔ ∃ s, N.mem s a ∧ π s = x)
    {X' U' w' χ' α' D' : N.Domain}
    (xeq : π X' = i X) (weq : π w' = i ω) (χeq : π χ' = i χ) (aeq : π α' = i α₀)
    (uRank : V_d (kp_pair_l (ZF.modelsKP ZN)) χ' U')
    {A' : (Ext M Z P R P G).Domain}
    (ba : Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (i ω) A')
    (sharp : Cr_sharp_club_d (preserves_zf_l O Z g) (i ω) A' (i α) (π D')) :
    let H := smdl_structure_l I (R := RX) src.1.2.1
    let F := smdl_structure_l I (R := RW) dst.1.2.1
    ∀ (_ZH : H.Models ZF) (_ZF₀ : F.Models ZF) (e : H.Domain → F.Domain), Pe_d e →
    (∀ x, M.mem x.val V → (e x).val = x.val) →
    ∀ (w a : H.Domain), w.val = ω → a.val = α₀ →
      (e w).val = ω → (e a).val = α →
      ¬ Cr_bad_witness_d X' U' w' α' D' := by
  dsimp only
  intro ZH ZF₀ e el fix w a wval aval ew ea bad
  let E := Ext M Z P R P G
  let ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  let H := smdl_structure_l I (R := RX) src.1.2.1
  let F := smdl_structure_l I (R := RW) dst.1.2.1
  -- 原壳的每条下降边都送入 V_m，故从既有可测秩界得到原壳的外部可达性。
  have aW := image_rank_acc_l Z id
    (fun x y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩) acc rankm
  have pullAcc {y : M.Domain} (hy : Acc M.mem y) :
      ∀ x : H.Domain, (e x).val = y → Acc M.mem x.val := by
    induction hy with
    | intro y _ ih =>
      intro x eq
      refine .intro _ (fun z hz => ?_)
      let t : H.Domain := ⟨z,tr _ x.property _ hz⟩
      have h := (smem_member_l I src.1 src.2 t x).mpr hz
      have h' := (smem_member_l I dst.1 dst.2 (e t) (e x)).mp ((em_member_l e el t x).mp h)
      exact ih _ (eq ▸ h') t rfl
  have xacc : Acc M.mem X := .intro _ (fun x hx =>
    pullAcc (aW.inv (e ⟨x,hx⟩).property) ⟨x,hx⟩ rfl)
  obtain ⟨q',t',b',τ',p',h',S',x',qu,tu,qx,tx,bx,τx,px,_,_,sx,
    order',coded,bh,ph,supp',v',sign⟩ := bad
  have pull {y : N.Domain} (hy : N.mem y X') : ∃ x, M.mem x X ∧ π y = i x := by
    obtain ⟨x,hx,eq⟩ := (ifull X (π y)).mp (xeq ▸ (pf X' _).mpr ⟨y,hy,rfl⟩)
    exact ⟨x,hx,eq.symm⟩
  obtain ⟨Q,qX,qeq⟩ := pull qx
  obtain ⟨T,tX,teq⟩ := pull tx
  obtain ⟨b₀,bX,beq⟩ := pull bx
  obtain ⟨τ,τX,τeq⟩ := pull τx
  obtain ⟨p,pX,peq⟩ := pull px
  obtain ⟨S₀,sX,seq'⟩ := pull sx
  have κm := meas.1.1.transitive α αm κ κa
  have χm := meas.1.1.transitive κ κm χ χκ
  have acχ := acc.inv χm
  have acχ' := (image_acc_iff_l π pf).mp (χeq.symm ▸ (image_acc_iff_l i ifull).mpr acχ)
  have ord := image_ordinal_l i ii ifull Z.1 (internal_foundation_l O Z g) regχ.isCardinal.1
  obtain ⟨U₀,rU₀⟩ := ZF.v_exists_l J ZE ord
  have rU₁ : V_d J (π χ') U₀ := χeq.symm ▸ rU₀
  have up := image_rank_member_l ZN ZE π pi pf acχ' uRank rU₁
  have old := image_rank_mem_iff_l Z ZE i ii ifull acχ rV rU₀
  have qV := (old Q).mp (qeq ▸ up q' qu)
  have tV := (old T).mp (teq ▸ up t' tu)
  have OQ : Cond_order_d M Q T Q := image_cond_order_reflect_l (ZF.modelsKP Z) ZE.1 i ii ifull
    (by simpa only [qeq,teq] using image_cond_order_l (ZF.modelsKP ZN) ZE.1 π pi pf order')
  let g₀ : M.Domain → Prop := fun p => E.mem (i p) (π h')
  have hF : Gset_d (i Q) (i T) (i Q) (i X) (π h') := by
    simpa only [qeq,teq,xeq] using coded.image_l ZN ZE.1 π pi pf
  obtain ⟨smallG,c₀,k,l,A,J₀,D,_,A₁,_,D₁,_,hsub,hc,ki,kf,kc,li,lf,base,
    reg,reg₁,_,_,ba₀,ba₁,dom,_,sharp₀,sharp₁,_,_,_,_,agree,_⟩ :=
    cr_shell_sharp_l CM hw seq height empty row lim bound below meas acc κa αm wa regα strα rU bU sU
      prod rK pK rK' χκ rV sub qV tV O OQ g gb i ii ifull ic hF
  -- 先独立取得塔扩张的完整 sharp，再与原地面 sharp 的塔像识别。
  have aeq₁ := baire_unique_l J ZE.1 ba₁ ba
  subst A₁
  have deq₁ := Cr_sharp_club_d.eq_l ZE reg₁ sharp₁ sharp
  subst D₁
  let E₀ := Ext M Z Q T Q g₀
  have hitB : g₀ b₀ := by
    change E.mem (i b₀) (π h')
    exact beq ▸ (pf h' (π b')).mpr ⟨b',bh,rfl⟩
  have hitP : g₀ p := by
    change E.mem (i p) (π h')
    exact peq ▸ (pf h' (π p')).mpr ⟨p',ph,rfl⟩
  have sm : Supp_d M Q S₀ := (image_supp_l (ZF.modelsKP Z) ZE.1 i ii ifull).mpr (by
    simpa only [qeq,seq'] using (image_supp_l (ZF.modelsKP ZN) ZE.1 π pi pf).mp supp')
  obtain ⟨τS',R₀,V₀,F₀,edges,ev,edge⟩ := v'
  obtain ⟨edges',ev'⟩ := nv_eval_image_l ZN ZE π pi pf edges ev
  have edge' := (image_entry_iff_l π pi pf (KP.exists_pair (ZF.modelsKP ZN)) ZE.1 _ _ _).mp edge
  have vF : Nv_value_d (π h') (i S₀) (i τ) (π x') :=
    ⟨by simpa only [seq',τeq] using (image_member_l π pi pf).mpr τS',
      π R₀,π V₀,π F₀,by simpa only [seq'] using edges',by simpa only [seq'] using ev',
      by rw [← τeq]; exact edge'⟩
  have τS : M.mem τ S₀ := (image_member_l i ii ifull).mp vF.1
  obtain ⟨x,tx₀⟩ := name_value_l (R := T) (z := Q) (U := g₀) (show Name_d M Q τ from ⟨S₀,τS,sm⟩)
  have actual := (nv_value_image_l Z ZE OQ smallG i ii ifull l lf sm τS
    (fun _ => Iff.rfl) hsub (xacc.inv τX) tx₀ _).mp vF
  have ti : Function.Injective (Subtype.val : H.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have full := smem_full_l I src tr
  let q : H.Domain := ⟨Q,qX⟩
  let t : H.Domain := ⟨T,tX⟩
  let τ₀ : H.Domain := ⟨τ,τX⟩
  let b₁ : H.Domain := ⟨b₀,bX⟩
  let p₁ : H.Domain := ⟨p,pX⟩
  let S₁ : H.Domain := ⟨S₀,sX⟩
  have OH : Cond_order_d H q t q := image_cond_order_reflect_l (ZF.modelsKP ZH) Z.1 Subtype.val ti full OQ
  have GH : Generic_d H q t q (g₀ ∘ Subtype.val) := smallG.ground_pull_l (ZF.modelsKP ZH) Z.1 Subtype.val ti full
  have nt : Name_d H q τ₀ := ⟨S₁,(@image_member_l H M Subtype.val ti full τ₀ S₁).mp τS,
    (image_supp_l (ZF.modelsKP ZH) Z.1 Subtype.val ti full).mpr sm⟩
  obtain ⟨r,rv⟩ := name_value_l (R := t) (z := q) (U := g₀ ∘ Subtype.val) nt
  let η : Env H 7 := ⟨fun i => [q,t,w,a,b₁,τ₀,p₁].get i,fun _ => b₁⟩
  have known (s : Bool) (check : Formula.satisfies η (cr_query_force_m s)) :
      if s then E.mem (π x') (π D') else ¬ E.mem (π x') (π D') := by
    obtain ⟨w₁,a₁,A₁,J₁,gw,ga,b0,tasks,_,sgn⟩ :=
      cr_query_accepted_l ZH OH GH (b := b₁) (p := p₁) hitB hitP s check rv
    have wm := meas.1.1.transitive α αm ω wa
    have read := cr_small_shell_read_l CM src tr xacc dst hw wm (meas.regular_l I Z)
      (meas.strong_limit_l I CM) rankm acc αm wχ regχ strχ rV sub ZH ZF₀ e el OH qV tV fix
      smallG hc k ki kf kc reg ba₀ sharp₀ dom (preserves_zf_l OH ZH GH) w a τ₀ w₁ A₁ a₁ r J₁
      ew ea gw ga b0 tasks rv x tx₀
    have cmp := (agree x).2.trans (sharp.read_l ZE reg₁ (l x))
    have truth : Cr_sharp_d (preserves_zf_l OH ZH GH) w₁ A₁ a₁ r ↔ E.mem (π x') (π D') :=
      read.2.trans (cmp.trans (by rw [actual]))
    cases s with
    | true => exact truth.mp sgn
    | false => exact fun hx => sgn (truth.mpr hx)
  have native (s : Bool) (v₀ : Fin 7 → N.Domain)
      (rel : Lr_env_d X' (fun _ => X') (cr_query_force_m s) v₀)
      (same : ∀ j, v₀ j = [q',t',w',α',b',τ',p'].get j) : Formula.satisfies η (cr_query_force_m s) := by
    let ρ : Env M 8 := ⟨fun j => [X,Q,T,ω,α₀,b₀,τ,p].get j,fun _ => X⟩
    let ζ : Env N 8 := ⟨fun j => [X',q',t',w',α',b',τ',p'].get j,fun _ => X'⟩
    let v : Fin 7 → Term 8 := fun j => .bound j.succ
    let φ := lr_rel_m (cr_query_force_m s) (.bound (0 : Fin 8)) v
    have eqv : v₀ = fun j => (v j).eval ζ := funext same
    have a₀ : Formula.satisfies ζ φ := (lr_rel_anchor_sat_l ⟨_,cr_query_force_closed_l s⟩ ζ _ _).mpr (eqv ▸ rel)
    have a₁ := (delta0_image_l π pi pf (lr_rel_delta_l ..) ζ).mp a₀
    have eq : (image_env_l π ζ).bound = (image_env_l i ρ).bound := by
      funext j
      exact Fin.cases xeq (Fin.cases qeq (Fin.cases teq (Fin.cases weq (Fin.cases aeq
        (Fin.cases beq (Fin.cases τeq (Fin.cases peq (fun j => Fin.elim0 j)))))))) j
    have cl : φ.FreeClosed := lr_rel_closed_l _ (cr_query_force_closed_l s) _ _ rfl (fun _ => rfl)
    have a₂ := (delta0_image_l i ii ifull (lr_rel_delta_l ..) ρ).mpr
      ((Formula.closed_env_l φ cl eq).mp a₁)
    exact (lr_rel_decode_l I src.1 src.2 tr _ (cr_query_force_closed_l s) η ρ _ _ rfl
      (fun j => Fin.cases rfl (Fin.cases rfl (Fin.cases wval.symm (Fin.cases aval.symm
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) j)).mp a₂
  rcases sign with ⟨h,neg⟩ | ⟨h,pos⟩
  · have yes : E.mem (π x') (π D') := known true (native true _ h (fun j => Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun j => Fin.elim0 j))))))) j))
    exact neg ((@image_member_l N E π pi pf x' D').mp yes)
  · have no : ¬ E.mem (π x') (π D') := known false (native false _ h (fun j => Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun j => Fin.elim0 j))))))) j))
    exact no ((@image_member_l N E π pi pf x' D').mpr pos)

end YesMetaZFC.SetTheory.Stationary
