import YesMetaZFC.SetTheory.Pmax.Closure.GenericHistorySize

/-! # 由末参数和实际 NS 迹反射原加强 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (W : M.Models ZF) (Z : E.Models ZF)
local_alias "L" => ZF.modelsKP W
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- (E7) 使用的原档案只给出需要的真实历史、末参数和理想迹。 -/
noncomputable def Cl_end_certificate_d (ω Ω z p μ A NS : E.Domain) : Prop :=
  ∃ r, Hmem_d I μ r ∧ ∃ v : Fin 18 → E.Domain,
    Rt_tuple_d v r ∧ Cl_record0_d ω z Ω A p (Fin.lastCases NS v)

include Z in
private theorem cl_checked_code_image_l {ω Ω z p : M.Domain} {j : M.Domain → E.Domain}
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y)
    (P : Co_pmax_condition_d W ω Ω z p) :
    Rt_tuple_d (fun i : Fin 3 => [j P.D,j P.J.val,j P.a.val].get i) (j p) := by
  have names : (fun i : Fin 3 => j ([P.D,P.J.val,P.a.val].get i)) = fun i => [j P.D,j P.J.val,j P.a.val].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => Fin.elim0 i)))
  exact names ▸ (cl_tuple_image_l Z.1 W.1 j ji jf).mp P.code

/-- 原三元组及其根坐标共用一个实际的可数传递覆盖。 -/
private theorem cl_checked_root_cover_l {ω Ω z p : M.Domain} {j : M.Domain → E.Domain}
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y)
    (hw : E.IsOmega (j ω)) (hΩ : E.IsHartogsNumber I (j Ω) (j ω)) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d W ω Ω z p) :
    ∃ b T f, Rt_tuple_d (fun i : Fin 6 => [j p,j z,j P.k.val,j P.J.val,j P.c,j P.a.val].get i) b ∧
      Kc_cover_d (j ω) T f b := by
  obtain ⟨g,idω⟩ := ZF.exists_identityBijection Z I (j ω)
  have wΩ := (hΩ.2 (j ω) (hw.isOrdinal K)).mpr ⟨g,idω.1⟩
  have lim := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨C,layer⟩ := ZF.h_exists_l I Z (hΩ.isCardinal Z I)
  have tr := ZF.h_transitive_l I Z layer
  have copy {x y : M.Domain} := image_member_l j ji jf (a := x) (b := y)
  have trD := image_transitive_l j jf P.transitive
  obtain_dep ⟨h,hh⟩ := P.count
  have dC := (layer (j P.D)).mpr (ZF.hmem_of_subset_l I Z lim trD (fun _ h => h) wΩ
    ⟨j h,image_injection_l (hEN := Z.1) (hPN := KP.exists_pair K) j ji jf hh⟩)
  have kC := tr _ dC _ (copy.mpr P.k.property)
  have jC := tr _ dC _ (copy.mpr P.J.property)
  have aC := tr _ dC _ (copy.mpr P.a.property)
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I (j P.D) (j P.D)
  have sm := image_smem_l j ji jf L K P.src
  have rC := ZF.h_subsets_l I Z lim layer (ZF.h_product_limit_l Z hw lim wΩ layer dC dC prod) (j P.R) (fun p hp => by
    obtain_dep ⟨x,y,tag⟩ := sm.1.2.2.1 p hp
    obtain_dep ⟨xD,yD,_⟩ := (sm.2 x y).mp ⟨p,tag,hp⟩
    exact (prod p).mpr ⟨x,xD,y,yD,tag⟩)
  have cC := ZF.h_kpair_limit_l Z hw lim wΩ layer dC rC sm.1.1
  obtain_dep ⟨empty,he,ew⟩ := hw.1.1
  have ze : j z = empty := Z.1.eq_of_same_members _ _ fun x =>
    iff_of_false (fun hx => ((jf z x).mp hx).elim fun a h => zero a h.1) (he x)
  have zC := ze.symm ▸ tr _ (ZF.h_ordinal_l I Z lim layer wΩ) _ ew
  have code := (cl_tuple_image_l Z.1 W.1 j ji jf).mp P.code
  have pC := cl_h_tuple_limit_l Z hw lim wΩ layer code
    (Fin.cases dC (Fin.cases jC (Fin.cases aC fun i => Fin.elim0 i)))
  let s : Fin 6 → E.Domain := fun i => [j p,j z,j P.k.val,j P.J.val,j P.c,j P.a.val].get i
  obtain_dep ⟨b,pack⟩ := rt_tuple_exists_l K s
  have bC := cl_h_tuple_limit_l Z hw lim wΩ layer pack
    (Fin.cases pC (Fin.cases zC (Fin.cases kC (Fin.cases jC (Fin.cases cC (Fin.cases aC fun i => Fin.elim0 i))))))
  obtain_dep ⟨T,ν,tc,νΩ,⟨f,ff⟩⟩ := (layer b).mp bC
  obtain_dep ⟨g,gg⟩ := (hΩ.2 ν (hΩ.1.mem νΩ)).mp νΩ
  obtain_dep ⟨t,tt⟩ := ZF.exists_compositionInjection Z I ff gg
  have inj := (co_inj0_iff_l K).mpr tt
  exact_pack ⟨b,T,t,pack,tc.1,tc.2.1,inj.1,inj.2⟩

/-- (E7) 反向。原档案和可数根覆盖一起经 V12 进入同一末行。 -/
theorem cl_end_certificate_strength_l {ω Ω z p : M.Domain} {j : M.Domain → E.Domain} {G : M.Domain → Prop}
    {μ C A NS : E.Domain}
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ow : E.IsOmega (j ω)) (hΩ : E.IsHartogsNumber I (j Ω) (j ω))
    (lim : E.IsLimitOrdinal μ) (Ωμ : E.mem (j Ω) μ) (layer : H_d I μ C)
    (capture : ∀ x, Hmem_d I μ x →
      ∃ q, G q ∧ ∃ Q : Co_pmax_condition_d W ω Ω z q, ∃ (a : M.Domain) (T N F H u Y : E.Domain),
        Co_generic_root_d W Z j G A Q T N F H u Y ∧ Rd_entry_d (j a) x u)
    (trace : ∀ q, G q → ∀ (Q : Co_pmax_condition_d W ω Ω z q) T N F H u Y,
      Co_generic_root_d W Z j G A Q T N F H u Y →
      ∃ J, Rd_entry_d (j Q.J.val) J u ∧ Co_ns_trace0_d J Y NS)
    (P : Co_pmax_condition_d W ω Ω z p)
    (history : Cl_end_certificate_d Z (j ω) (j Ω) (j z) (j p) μ A NS) :
    ∃ q, G q ∧ ∃ Q : Co_pmax_condition_d W ω Ω z q, Co_pmax_lt_d W P Q := by
  obtain_dep ⟨r,rμ,v,tag,record⟩ := history
  obtain_dep ⟨cert,hz,_,hA,_,D,R,dcode,model,height⟩ := (cl_record0_iff_l K).mp record
  have pcode := cl_checked_code_image_l W Z ji jf P
  have eq := rt_tuple_inj_l dcode pcode
  have dD : D = j P.D := congrFun eq 0
  have hJ : v 8 = j P.J.val := congrFun eq 1
  have ha : v 16 = j P.a.val := congrFun eq 2
  have hc : v 9 = j P.c := (smem_unique_l I Z.1 (dD ▸ (co_member0_iff_l K).mp model |>.2)
    (image_smem_l j ji jf L K P.src)).1
  have hk : v 7 = j P.k.val := cl_upper_height_unique_l Z (dD ▸ height)
    ((cl_height0_image_l K L j ji jf).mp (cl_condition_height_l W P))
  obtain_dep ⟨b,T,f,base,count⟩ := cl_checked_root_cover_l W Z ji jf ow hΩ zero P
  obtain ⟨g,idω⟩ := ZF.exists_identityBijection Z I (j ω)
  have wΩ := (hΩ.2 (j ω) (ow.isOrdinal K)).mpr ⟨g,idω.1⟩
  have wμ := lim.1.transitive (j Ω) Ωμ (j ω) wΩ
  have trC := ZF.h_transitive_l I Z layer
  obtain_dep ⟨tC,fC⟩ := kh_cover_members_l Z ow lim wμ layer count
  have bC := trC T tC b count.2.1
  let s : Fin 4 → E.Domain := fun i => [r,b,T,f].get i
  obtain_dep ⟨x,pack⟩ := rt_tuple_exists_l K s
  have xC := cl_h_tuple_limit_l Z ow lim wμ layer pack
    (Fin.cases ((layer r).mpr rμ) (Fin.cases bC (Fin.cases tC (Fin.cases fC fun i => Fin.elim0 i))))
  obtain_dep ⟨q,gq,Q,a,T₀,N,F,H,u,Y,root,ax⟩ := capture x ((layer x).mp xC)
  obtain_dep ⟨J,jJ,traceQ⟩ := trace q gq Q T₀ N F H u Y root
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,tr,sm,cone,_,zu,_,_,_,_⟩ := root.terminal
  have src := image_smem_l j ji jf L K Q.src
  have trD := image_transitive_l j jf Q.transitive
  have map := cone.elementary _ _ _ _ _ zu root.history.first src.1
  obtain_dep ⟨t,_,img⟩ := map.tuple_preimage_l Z ow trD tr src sm ax pack
  have copy {x y : M.Domain} := image_member_l j ji jf (a := x) (b := y)
  have ωD : M.mem ω Q.D := by simpa only [Q.omega_eq] using Q.w.property
  have wD := copy.mpr ωD
  have hf : E.IsSetInjectionFromTo I f T (j ω) := (co_inj0_iff_l K).mp ⟨count.2.2.1,count.2.2.2⟩
  obtain_dep ⟨eT,fix,h,hD,hinj⟩ := co_countable_transitive_preimage_l Z ow trD tr src sm map wD
    (img 2) count.1 (map.1.1.output_mem_of_pairMember (img 3)) hf
  have eqT : t 2 = T := eT
  have coord := Rt_tuple_d.members_l base count.1 count.2.1
  have owned : Kh_counted_in_d (j Q.D) (j ω) (j p) :=
    ⟨T,eqT ▸ map.1.1.input_mem_of_pairMember (img 2),h,hD,count.1,coord 0,(co_inj0_iff_l K).mpr (eqT ▸ hinj)⟩
  obtain_dep ⟨w,_,entry⟩ := map.tuple_preimage_l Z ow trD tr src sm (img 0) tag
  have mid : E.mem (v 12) Y := map.1.1.output_mem_of_pairMember (entry 12)
  have amend : Co_ns_trace0_d (v 15) (v 12) J := by
    have old : Co_ns_trace0_d (v 15) (v 12) NS := cert.2.2.2.2.2.2.2.2
    exact ⟨fun a ha => let h := old.1 a ha; ⟨h.1,traceQ.2 a (tr _ mid a h.1) h.2⟩,
      fun a av aj => old.2 a av (traceQ.1 a aj).2⟩
  obtain_dep ⟨c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇,_⟩ := cert
  have check : Co_strength_check0_d (Fin.lastCases J v) := ⟨c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇,amend⟩
  let v₁ : Fin 19 → E.Domain := Fin.lastCases J v
  let w₁ : Fin 19 → E.Domain := Fin.lastCases (j Q.J.val) w
  have img' : ∀ i, Rd_entry_d (w₁ i) (v₁ i) u := by
    apply Fin.lastCases
    · exact jJ
    · intro i
      simpa only [v₁,w₁,Fin.lastCases_castSucc] using entry i
  let ρ : Env E 19 := ⟨w₁,fun _ => j ω⟩
  let η : Env E 19 := ⟨v₁,fun _ => j ω⟩
  let e : Fin 19 → Term 19 := .bound
  let φ := co_strength_check0_m e
  have close := co_strength_check0_m_freeClosed e (fun _ => rfl)
  have δ := co_strength_check0_delta_l e
  have move := smap_delta_l I Z ow trD tr src sm map φ close δ ρ η img'
  have back := move.mpr ((co_strength_check0_sat_l K η e).mpr check)
  have coords : ∀ i, E.mem (w₁ i) (j Q.D) := fun i => map.1.1.input_mem_of_pairMember (img' i)
  obtain_dep ⟨y,atY⟩ := Classical.axiomOfChoice (fun i => (jf Q.D (w₁ i)).mp (coords i))
  let σ : Env M 19 := ⟨y,fun _ => ω⟩
  have es : image_env_l j σ = ρ := by
    change (⟨fun i => j (y i),fun _ => j ω⟩ : Env E 19) = ⟨w₁,fun _ => j ω⟩
    rw [Env.mk.injEq]
    exact ⟨funext fun i => (atY i).2,rfl⟩
  have read : Co_strength_check0_d y :=
    (co_strength_check0_sat_l L σ e).mp ((delta0_image_l j ji jf δ σ).mpr (es.symm ▸ back))
  have pins {i : Fin 19} {a : M.Domain} {b : E.Domain} (h : v₁ i = b) (fix₀ : Rd_entry_d (j a) b u) : y i = a :=
    ji ((atY i).2.trans (map.1.2 _ _ _ (img' i) (h.symm ▸ fix₀)))
  have ep : y 17 = Q.a.val := pins hA root.parameter
  have ej : y 18 = Q.J.val := ji (atY 18).2
  obtain_dep ⟨_,pRow⟩ := P.row_l W wf hw
  exact ⟨q,gq,Q,co_strength_checked_read_l W hw P Q pRow (fun i => (atY i).1)
    ((kh_counted_image_l W.1 Z.1 j ji jf).mpr owned) read
    (pins hz (fix _ (coord 1))) (pins hk (fix _ (coord 2))) (pins hJ (fix _ (coord 3))) (pins hc (fix _ (coord 4)))
    (pins ha (fix _ (coord 5))) ep (ej ▸ read.2.2.2.2.2.2.2.2)⟩

/-- (E7) 的双向识别在同一实际泛型模型中使用同一份 Ω⁺ 遗传层。 -/
theorem cl_end_certificate_iff_l {ω Ω z p B R : M.Domain} {j : M.Domain → E.Domain} {G : M.Domain → Prop}
    {μ C g A NS : E.Domain}
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ow : E.IsOmega (j ω)) (hΩ : E.IsHartogsNumber I (j Ω) (j ω))
    (lim : E.IsLimitOrdinal μ) (Ωμ : E.mem (j Ω) μ) (layer : H_d I μ C)
    (num : E.IsSetInjectionFromTo I g C μ)
    (ord : Co_pmax_poset_d W ω Ω z B R) (gen : Generic_d M B R B G)
    (roots : ∀ q, G q → ∀ Q : Co_pmax_condition_d W ω Ω z q, ∃ T N F H u Y, Co_generic_root_d W Z j G A Q T N F H u Y)
    (capture : ∀ x, Hmem_d I μ x →
      ∃ q, G q ∧ ∃ Q : Co_pmax_condition_d W ω Ω z q, ∃ (a : M.Domain) (T N F H u Y : E.Domain),
        Co_generic_root_d W Z j G A Q T N F H u Y ∧ Rd_entry_d (j a) x u)
    (trace : ∀ q, G q → ∀ (Q : Co_pmax_condition_d W ω Ω z q) T N F H u Y,
      Co_generic_root_d W Z j G A Q T N F H u Y →
      ∃ J, Rd_entry_d (j Q.J.val) J u ∧ Co_ns_trace0_d J Y NS)
    (P : Co_pmax_condition_d W ω Ω z p) :
    G p ↔ Cl_end_certificate_d Z (j ω) (j Ω) (j z) (j p) μ A NS := by
  constructor
  · intro gp
    obtain_dep ⟨T,Q,F,H,u,Y,root⟩ := roots p gp P
    obtain_dep ⟨J,jJ,tr⟩ := trace p gp P T Q F H u Y root
    obtain_dep ⟨r,rC,v,tag,cert,hz,hk,hJ,hc,hΩ',_,_,_,ha,hA,crit⟩ :=
      root.history_certificate_l W Z ji jf wf hw zero ow hΩ lim Ωμ layer num P jJ tr
    have src := image_smem_l j ji jf L K P.src
    have shape : Co_member0_d (v 9) (j P.D) (j P.R) :=
      hc.symm ▸ (co_member0_iff_l K).mpr ⟨image_transitive_l j jf P.transitive,src⟩
    have ht : Cl_upper_height_d (j P.D) (j ω) (v 7) :=
      hk.symm ▸ (cl_height0_image_l K L j ji jf).mp (cl_condition_height_l W P)
    have pc : Rt_tuple_d (fun i : Fin 3 => [j P.D,v 8,v 16].get i) (j p) := by
      rw [hJ,ha]
      exact cl_checked_code_image_l W Z ji jf P
    exact ⟨r,(layer r).mp rC,v,tag,(cl_record0_iff_l K).mpr
      ⟨cert,hz,hΩ',hA,hΩ' ▸ crit,j P.D,j P.R,pc,shape,ht⟩⟩
  · intro h
    obtain_dep ⟨q,gq,Q,qp⟩ := cl_end_certificate_strength_l W Z ji jf wf hw zero ow hΩ lim Ωμ layer capture trace P h
    exact gen.upward q p gq ((ord.carrier p).mpr ⟨P⟩) ((ord.edges p q P Q).mpr (.inr qp))

end YesMetaZFC.SetTheory.Pmax
