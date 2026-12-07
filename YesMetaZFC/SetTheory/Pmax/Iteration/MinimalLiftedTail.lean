import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveWindow
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationBadTailPair
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryCandidateRoot
import YesMetaZFC.SetTheory.Pmax.Iteration.BadOriginalMinimum
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorHistoryWellFounded

section _merged_0_RelationHistoryReroot
/-! # 原坏尾史换到实际遗传根 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在同一阶段序上把实际坏史换到给定根。唯一改变的模型行是根行，
    临界元素、理想及窗口值使用同一根同构，末行的原下降函数保持。 -/
theorem il_bad_window_reroot_l {ω α z κ J i a c X R d Y S π κ' J' a' : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (bj : M.IsSetBijectionFromTo I π X Y) (map : Smap_d I ω c d X Y π)
    (κπ : Rd_entry_d κ κ' π) (Jπ : Rd_entry_d J J' π) (aπ : Rd_entry_d a a' π)
    (kp : (smdl_structure_l I (R := S) dst.2.1).Models KP)
    (th : Sc_theory_d I ω Y S) (un : Sc_uniform_d I ω Y S κ')
    (later : i ≠ z) (bad : Il_bad_window_d Z ω α z κ J i a c) :
    Il_bad_window_d Z ω α z κ' J' i a' d := by
  obtain_dep ⟨T,Q,G,H,b,B,U,j,v,f,diag,linear,zα,empty,root,steps,limits,end',leg,last,model,av,down⟩ := bad
  obtain_dep ⟨E,N,r,rows,zr,pack,fixed⟩ := il_history_reroot_rows_l ZC hw diag zα root src dst bj map
  obtain_dep ⟨K,arrows⟩ := il_history_recode_arrows_l ZC hw diag rows
  obtain_dep ⟨ι,back,read⟩ := il_recode_inverse_l Z hw src dst bj map
  have kp₀ := back.native_models_l Z hw dst src kp
  have th₀ := th.map_l I Z hw dst src back
  have ext : Rf_ext_d I Y S := fun a ha b hb same => congrArg Subtype.val
    (kp.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun t => same t.val t.property))
  have un₀ := il_uniform_image_l Z hw dst src ext (back.extensional_l Z hw dst src ext) back ((read κ' κ).mpr κπ) un
  obtain_dep ⟨H',root',steps',_⟩ := il_recode_successors_l ZC hw diag rows arrows root src dst zr pack
    (bj.1.1.input_mem_of_pairMember κπ) (bj.1.1.input_mem_of_pairMember Jπ) κπ Jπ kp₀ th₀ un₀ steps
  have new := il_recode_diagram_l Z hw diag rows arrows
  have limits' := il_recode_limits_l Z diag rows arrows limits
  obtain_dep ⟨c₀,X₀,R₀,p,b',B',U',σ,row⟩ := rows.node_l Z diag end'.predecessor_mem
  have base := (fixed i p b' σ row.archive row.code later).1
  have eb := diag.model_function.2 i b' b base last
  subst b'
  obtain_dep ⟨eB,eU⟩ := smdl_unique_l I row.new_model model
  subst B' U'
  have old := diag.elementary z i j c X R b B U leg root last src model
  have vB := old.1.1.output_mem_of_pairMember av
  have vv := (fixed i p b σ row.archive row.code later).2 B U model v vB
  obtain_dep ⟨j',leg'⟩ := arrows.image_edge_l Z diag.map_domain leg
  have a'v := (arrows.read z i j r p d b π σ j' leg zr row.archive pack row.code leg').2 a' v |>.mpr
    ⟨a,v,aπ,av,vv⟩
  exact_pack ⟨T,N,K,H',b,B,U,j',v,f,new,linear,zα,empty,root',steps',limits',end',leg',row.new_entry,model,a'v,down⟩

/-- 旧小尾史使用大行坍塌的标记集合为真实新根。三个原参数都由同一比较方块读值，
    这里可直接采用规范种子的成员码及其闭性。 -/
theorem il_bad_tail_collapsed_root_l
    {ω α Q G Q' G' A F k c X R b Y S m f d N U p H e T β z i κ J ζ κ₁ J₁ ζ₁ κ' J' ζ' : M.Domain}
    (hw : M.IsOmega ω) (pair : Il_pair_rows_d I α Q G Q' G' A F)
    (km : Rd_entry_d k m A) (kf : Rd_entry_d k f F) (kc : Rd_entry_d k c Q) (kb : Rd_entry_d k b Q')
    (src : Smdl_d I c X R) (large : Smdl_d I b Y S) (dst : Smem_d I d N U) (trN : M.TransitiveSet N)
    (collapse : Smap_d I ω b d Y N p) (onto : M.IsSetBijectionFromTo I p Y N)
    (mh : Rd_entry_d m H p) (root : Smem_d I e H T)
    (κf : Rd_entry_d κ κ₁ f) (Jf : Rd_entry_d J J₁ f) (ζf : Rd_entry_d ζ ζ₁ f)
    (κp : Rd_entry_d κ₁ κ' p) (Jp : Rd_entry_d J₁ J' p) (ζp : Rd_entry_d ζ₁ ζ' p)
    (kp : (smdl_structure_l I (R := T) root.1.2.1).Models KP)
    (th : Sc_theory_d I ω H T) (un : Sc_uniform_d I ω H T κ')
    (later : i ≠ z) (bad : Il_bad_window_d Z ω β z κ J i ζ c) :
    Il_bad_window_d Z ω β z κ' J' i ζ' e := by
  obtain_dep ⟨π,bj,map,read⟩ := pair.collapsed_cut_l Z hw km kf kc kb src large dst trN collapse onto mh root
  exact il_bad_window_reroot_l ZC hw src root.1 bj map ((read κ κ').mpr ⟨κ₁,κf,κp⟩)
    ((read J J').mpr ⟨J₁,Jf,Jp⟩) ((read ζ ζ').mpr ⟨ζ₁,ζf,ζp⟩) kp th un later bad

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryReroot

section _merged_1_MinimalLiftedTail
/-! # 同一较早大行中的最小候选反证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 最小候选的小史若在极限末行有坏窗口，其配对大史必已有较早坏行。
    反证中的长度、遗传根、理想和缩小窗均由同一次大行坍塌确定。 -/
theorem il_min_lifted_tail_false_l {ω N c R T Q G Q' G' A F H b Y S j y f : M.Domain}
    (wf : WellFounded M.mem) (enumerate : Nat → M.Domain) (onto : Function.Surjective enumerate)
    (hw : M.IsOmega ω) (src : Smem_d I c N R) (trN : M.TransitiveSet N)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (weak : Mh_weak_ground_d kp)
    (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.1.2.1))
    (a : Fin 4 → (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (s : Fin 10 → (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (minimum : Il_min_original_d kp (a 0) (a 1) (a 2) (a 3))
    (seed : Il_window_seed_d kp (a 0) (a 1) (a 2) (a 3) s)
    (root : Smem_d I (s 9).val (s 7).val (s 8).val)
    (kH : (smdl_structure_l I (R := (s 8).val) root.1.2.1).Models KP)
    (th : Sc_theory_d I ω (s 7).val (s 8).val) (un : Sc_uniform_d I ω (s 7).val (s 8).val (s 5).val)
    (small : It_diagram_d I ω (s 3).val T Q G)
    (linear : ∀ k i, M.mem i (s 3).val → M.mem k i → Rd_entry_d k i T)
    (lift : Il_lifted_d Z ω (s 4).val (s 5).val (a 3).val H c (s 7).val (s 7).val
      (fun i : Fin 8 => [(s 3).val,T,Q,G,Q',G',A,F].get i))
    (steps : Il_input_successors_d Z ω (s 3).val Q G (s 4).val (s 5).val (a 3).val H)
    (limits : Il_input_limits_d Z (s 3).val Q G) (limit : M.IsLimitOrdinal (a 0).val)
    (start : Rd_entry_d (s 4).val (s 9).val Q) (last : Rd_entry_d (a 0).val b Q)
    (dst : Smdl_d I b Y S) (leg : It_map_d G (s 4).val (a 0).val j)
    (ey : Rd_entry_d (a 2).val y j) (bad : Il_descent0_d ω Y S y f)
    (earlier : ∀ i, M.mem i (a 0).val → ∀ d B U, Rd_entry_d i d Q' → ∀ m : Smdl_d I d B U,
      WellFounded (smdl_structure_l I (R := U) m.2.1).mem) : False := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let e (x : L.Domain) : M.Domain := x.val
  have full := smem_full_l I src trN
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have wfL : WellFounded L.mem := Subrelation.wf
    (fun h => (smem_member_l I src.1 src.2 _ _).mp h) (InvImage.wf e wf)
  obtain_dep ⟨_,_,_,_,endα,empty,_,trH,κH,JH,ηH⟩ := il_window_seed_image_l kp Z weak.power wfL e inj full seed
  obtain_dep ⟨zero,hzero,wzero⟩ := hw.1.1
  have eqz : zero = (s 4).val := Z.1.eq_of_same_members _ _ (fun x => iff_of_false (hzero x) (empty x))
  have zw := eqz ▸ wzero
  have native := seed
  obtain_dep ⟨og,reg,_,_,ec,_,_,_,_,_,_,_,_,hH,_,_,_,_,_,_⟩ := native
  have minimal X := KP.mem_minimal_exists_d K (set := X)
  have oη : M.IsOrdinal (a 2).val := image_ordinal_l e inj full kp.1 minimal (reg.1.1.mem ec)
  let Lh := smdl_structure_l I (R := (s 8).val) root.1.2.1
  let η : Lh.Domain := ⟨(a 2).val,ηH⟩
  let ρ : Env Lh 1 := ⟨fun _ => η,fun _ => η⟩
  have ηord : Lh.IsOrdinal η := by
    apply (KP.ord0_sat_l kH ρ .newest).mp
    apply (smem_delta_image_l I root trH (KP.ord0_delta_l .newest) ρ).mpr
    apply (KP.ord0_sat_l K (image_env_l (fun x : Lh.Domain => x.val) ρ) .newest).mpr
    exact oη
  obtain_dep ⟨k,d,C,U,p,leg',κ₀,J₀,u,ζ,y',f',kγ,kd,mid,zp,kleg,κp,Jp,ηp,low,_,ζy,_,down,
    β,δ,T₀,Q₀,G₀,H₀,endβ,short,later,tail,lin,after,cover,root₀,last₀,leg₀⟩ :=
    il_bad_tail_l Z hw empty zw small linear endα limit steps limits start root.1 last dst leg ey κH JH kH ηord bad
  have pair : Il_pair_rows_d I (s 3).val Q G Q' G' A F := lift.2.1
  have large : It_diagram_d I ω (s 3).val T Q' G' := lift.1
  obtain_dep ⟨f₀,zf₀,identity⟩ := lift.2.2.1.2.2
  have start' : Rd_entry_d (s 4).val c Q' := lift.2.2.1.1
  have marker : Rd_entry_d (s 4).val (s 7).val A := lift.2.2.1.2.1
  have ζC := (small.elementary k (a 0).val leg' d C U b Y S kleg kd last mid dst).1.1.input_mem_of_pairMember ζy
  have kα := small.order.ordinal.transitive _ endα.predecessor_mem k kγ
  obtain_dep ⟨b₀,B,V,q,m,g,v,w',kb,model,zq,km,kg,ηq,_,ζg,_,lt⟩ :=
    il_bad_tail_pair_l Z small large pair kα zp kd mid start' src.1 zf₀ ((identity _ _).mpr ⟨ηH,rfl⟩)
      (a 2).property ηp low ζC
  have qm := large.elementary _ _ _ _ _ _ _ _ _ zq start' kb src.1 model
  obtain_dep ⟨γ',_,γq⟩ := qm.1.1.2.2 (a 0).val (a 0).property
  have pB := qm.native_models_l Z hw src.1 model kp
  have wB := (pair.row k m g d C U b₀ B V km kg kd kb mid model).2.1.1.output_mem_of_pairMember ζg
  have oγ := image_ordinal_l e inj full kp.1 minimal og
  obtain_dep ⟨N',p',c',R',l,γ₁,t,v',tr,model',_,bij,collapse,lm,γl,wt,vv,δN,le,lt',read⟩ :=
    il_bad_tail_collapse_l Z hw trN src model pB (earlier k kγ b₀ B V kb model) qm oγ γq short
      wB (qm.1.1.output_mem_of_pairMember ηq) lt
  let L' := smdl_structure_l I (R := R') model'.1.2.1
  have all i : ∃ x : L'.Domain, Rd_entry_d (a i).val x.val l := by
    obtain_dep ⟨x,hx,ax⟩ := lm.1.1.2.2 (a i).val (a i).property
    exact ⟨⟨x,hx⟩,ax⟩
  obtain_dep ⟨a',ap⟩ := Classical.axiomOfChoice all
  have γeq := lm.1.1.1.2 (a 0).val γ₁ (a' 0).val γl (ap 0)
  have vl := (read (a 2).val v').mpr ⟨(a 2).property,v,ηq,vv⟩
  have ηeq := lm.1.1.1.2 (a 2).val v' (a' 2).val vl (ap 2)
  let δ' : L'.Domain := ⟨δ,δN⟩
  let ζ' : L'.Domain := ⟨t,collapse.1.1.output_mem_of_pairMember wt⟩
  have shorter : δ' = a' 0 ∨ L'.mem δ' (a' 0) := le.elim
    (fun e => Or.inl (Subtype.ext (e.trans γeq)))
    (fun e => Or.inr ((smem_member_l I model'.1 model'.2 δ' (a' 0)).mpr (γeq ▸ e)))
  have lower : L'.mem ζ' (a' 2) := (smem_member_l I model'.1 model'.2 ζ' (a' 2)).mpr (ηeq ▸ lt')
  have kL := lm.native_models_l Z hw src.1 model'.1 kp
  have min' := il_min_original_image_l Z hw src.1 model'.1 lm kp a a' ap minimum
  obtain_dep ⟨s',seed',sp⟩ := il_window_seed_move_l Z hw src.1 model'.1 lm kp a a' ap s seed
  obtain_dep ⟨t',tailSeed,fixed⟩ := il_window_seed_shrink_l kL seed' shorter (.inr lower)
  have preserved (i : Fin 10) (hi : i ≠ 3) : Rd_entry_d (s i).val (t' i).val l :=
    (fixed i hi).symm ▸ sp i
  have her : Mh_hereditary_d Z src (a 1).val (s 7).val := by
    let σ : Env L 2 := ⟨Fin.cases (a 1) (fun _ => s 7),fun _ => a 1⟩
    exact ⟨(a 1).property,(s 7).property,(h_sat_l (kp_pair_l kp) kp.1 σ (.bound 0) (.bound 1)).mpr hH⟩
  obtain_dep ⟨_,target,_,_,kt,tht,unt⟩ := il_window_candidate_image_l CM wf hw trN tr src model' lm
    her trH κH root kH th un kL tailSeed (ap 1) (preserved 5 (by decide))
  obtain_dep ⟨_,m₁,mq,mp⟩ := (read (s 7).val (t' 7).val).mp (preserved 7 (by decide))
  have mm := qm.1.1.1.2 (s 7).val m₁ m mq (pair.marker_move _ _ _ _ _ zq marker km)
  have mH := mm ▸ mp
  obtain_dep ⟨_,κ₁,κq,κc⟩ := (read (s 5).val (t' 5).val).mp (preserved 5 (by decide))
  obtain_dep ⟨_,J₁,Jq,Jc⟩ := (read (a 3).val (a' 3).val).mp (ap 3)
  have κg := pair.commute _ _ _ _ _ _ zp zq zf₀ kg _ _ _ _ κp ((identity _ _).mpr ⟨κH,rfl⟩) κq
  have Jg := pair.commute _ _ _ _ _ _ zp zq zf₀ kg _ _ _ _ Jp ((identity _ _).mpr ⟨JH,rfl⟩) Jq
  have old : Il_bad_window_d Z ω β (s 4).val κ₀ J₀ δ ζ d :=
    ⟨T₀,Q₀,G₀,H₀,b,Y,S,leg',y',f',tail,lin,(tail.model_domain _).mpr ⟨d,root₀⟩,empty,root₀,after,cover,
      endβ,leg₀,last₀,dst,ζy,down⟩
  have full' := smem_full_l I model' tr
  have inj' : Function.Injective (fun x : L'.Domain => x.val) := fun _ _ h => Subtype.ext h
  have wf' : WellFounded L'.mem := Subrelation.wf
    (fun h => (smem_member_l I model'.1 model'.2 _ _).mp h) (InvImage.wf Subtype.val wf)
  have ground := mh_weak_ground_image_l Z hw src.1 model'.1 lm kp weak
  have rank' := (il_local_rank_iff_l Z hw src.1 model'.1 lm kp).mp rank
  have ts := tailSeed
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rt,_⟩ := ts
  have check := il_window_seed_image_l kL Z ground.power wf' Subtype.val inj' full' tailSeed
  obtain_dep ⟨ωt,_,_,_,αt,zt,_⟩ := check
  have wEq : (t' 0).val = ω := Z.1.eq_of_same_members _ _ (fun x => ⟨ωt.2 ω hw.1 x,hw.2 _ ωt.1 x⟩)
  have new := il_bad_tail_collapsed_root_l CM hw pair km kg kd kb mid model model' tr collapse bij mH target
    κg Jg ζg κc Jc wt kt (wEq ▸ tht) (wEq ▸ unt) later old
  have zEq : (t' 4).val = (s 4).val := Z.1.eq_of_same_members _ _ (fun x => iff_of_false (zt x) (empty x))
  have αEq : (t' 3).val = β := Structure.SuccessorOf.eq Z.1 αt endβ
  have cert : Il_bad_window_d Z (t' 0).val (t' 3).val (t' 4).val (t' 5).val (a' 3).val δ ζ'.val (t' 9).val := by
    simpa only [wEq,zEq,αEq] using new
  have smallB := il_aux_original_recover_l kL CM ground.sep ground.power ground.enum rank' wf' wf Subtype.val inj' full'
    enumerate onto tailSeed rt kt tht unt cert
  rcases shorter with eq | proper
  · exact min'.2.2.2 ζ' lower (eq ▸ smallB)
  · exact min'.2.1 δ' proper (a' 1) ζ' smallB

end YesMetaZFC.SetTheory.Pmax
end _merged_1_MinimalLiftedTail
