import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGenericRecode
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistorySequence

section _merged_0_RelationGivenSuccessor
/-! # 提升输入迭代史指定的后继行与箭头 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 给定小行原滤子及其已选超幂表示，实际构造大后继。
    小行到新成员截面的比较与输入史的原箭头交换，且随时可读取两个实际滤子。 -/
theoremₛ il_given_successor_l
    {ω c X R d D S n N W m π κ ζ J J' P H a₀ B₀ T₀ j₀}
    (hw : M.IsOmega ω) (mx : Smdl_d I c X R) (sub : Ssub_d I n d N W D S)
    (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m W) (mN : M.mem m N) (pD : M.mem P D)
    (map : Smap_d I ω c d X D π) (bij : M.IsSetBijectionFromTo I π X D)
    (k : Rd_entry_d κ ζ π) (jj : Rd_entry_d J J' π)
    (kpX : (smdl_structure_l I (R := R) mx.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := W) sub.source.2.1).Models KP)
    (thX : Sc_theory_d I ω X R) (thN : Sc_theory_d I ω N W)
    (uX : Sc_uniform_d I ω X R κ) (uN : Sc_uniform_d I ω N W ζ)
    (budget : Il_budget_d (M := smdl_structure_l I (R := W) sub.source.2.1)
      ⟨ζ,sub.subset ζ (bij.1.1.output_mem_of_pairMember k)⟩ ⟨m,mN⟩ ⟨P,sub.subset P pD⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := W) sub.source.2.1)
      ⟨ζ,sub.subset ζ (bij.1.1.output_mem_of_pairMember k)⟩ ⟨J',sub.subset J' (bij.1.1.output_mem_of_pairMember jj)⟩)
    (archive : Il_succ_d I ω c X R κ J H a₀ B₀ T₀ j₀) :
      ∃ H' b C T' l m' D' d' S' f ζ' P' J'',
        (∀ y, M.mem y H' ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y π) ∧
        Il_succ_d I ω n N W ζ J' H' b C T' l ∧
        Rd_entry_d m m' l ∧ (∀ x, M.mem x D' ↔ Rd_entry_d x m' T') ∧
        ∃ sub' : Ssub_d I b d' C T' D' S',
          M.IsSetBijectionFromTo I f B₀ D' ∧ Smap_d I ω a₀ d' B₀ D' f ∧
          (∀ x y a b, Rd_entry_d x y j₀ → Rd_entry_d x a π → Rd_entry_d a b l → Rd_entry_d y b f) ∧
          Rd_entry_d ζ ζ' l ∧ Rd_entry_d P P' l ∧ Rd_entry_d J' J'' l ∧
          Sc_theory_d I ω D' S' ∧ Sc_theory_d I ω C T' ∧ Sc_uniform_d I ω D' S' ζ' ∧ Sc_uniform_d I ω C T' ζ' ∧
          (smdl_structure_l I (R := S') sub'.target.2.1).Models KP ∧
          (smdl_structure_l I (R := T') sub'.source.2.1).Models KP ∧
          ∃ (kD : M.mem ζ' D') (pD : M.mem P' D') (jD : M.mem J'' D') (mC : M.mem m' C),
            Il_budget_d (M := smdl_structure_l I (R := T') sub'.source.2.1)
              ⟨ζ',sub'.subset ζ' kD⟩ ⟨m',mC⟩ ⟨P',sub'.subset P' pD⟩ ∧
            Id_ideal_d (M := smdl_structure_l I (R := T') sub'.source.2.1) ⟨ζ',sub'.subset ζ' kD⟩ ⟨J'',sub'.subset J'' jD⟩ := by
  obtain_dep ⟨q₀,E,t,A₀,U,a,F,p,B,T,j,ν,g₀,cert,pres,νbij,νe,arrow⟩ := archive
  chaseₛ as kX : M.mem κ X
  chaseₛ as jX : M.mem J X
  obtain_dep ⟨q,s,_,hX,pos,order,gen⟩ := fillₛ il_pos_generic_read_l via []
  obtain_dep ⟨ft,bt,ot,u₀,us,given⟩ := fillₛ il_rel_ultra_read_l via []
  have base := u₀.base
  have ext : Rf_ext_d I X R := fun a ha b hb eq => congrArg Subtype.val
    (kpX.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have exD : Rf_ext_d I D S := map.extensional_l Z hw mx sub.target ext
  chaseₛ as kD : M.mem ζ D
  chaseₛ as jD : M.mem J' D
  haveₛ kpD := map.native_models_l via [sub.target]
  haveₛ thD := thX.map_l via [sub.target]
  haveₛ uD := il_uniform_image_l via [sub.target]
  obtain_dep ⟨H',hD,Hs,paired,transfer⟩ := il_ideal_generic_iso_l Z hw mx sub.target map bij k jj exD hX q s pos order gen
  obtain_dep ⟨E',t',A,Q,RQ,LQ,aQ,q₀,s₀,qN,sN,coords,fn,rows,_,source,pos₀,order₀,posN,orderN,_,_,_,_,_,_,gset,_,successor⟩ :=
    (fillₛ il_relation_successor_l via [budget, ideal])
  have g := (gset H').mpr ⟨hD,by balance [transfer]⟩
  obtain_dep ⟨genN,V,ultra,vs,F',G,a',b,p₀,p',B',C,S₀,T',r,j',l,m',ult,big,_,mm,comm,D',d',S',point,sub',
    rb,re,_,ζ',P',J'',_,_,_,kk,pp,jj',thD',thN',uD',uN',kpD',kpN',kD',pD',jD',mC,bd',id'⟩ := successor H' g
  have bounds s x (sx : Rd_entry_d s x t') : Rd_entry_d x ζ W := by
    obtain ⟨hs,rfl⟩ := (rows s x).mp sx
    exact (coords s).mp hs
  have onto x (hx : Rd_entry_d x ζ W) : ∃ s, Rd_entry_d s x t' :=
    ⟨x,(rows x x).mpr ⟨(coords x).mpr hx,rfl⟩⟩
  have gN := (il_pos_generic_iff_l Z (H := H') sub.source ⟨ζ,sub.subset ζ kD⟩
    ⟨J',sub.subset J' jD⟩ qN sN orderN).mpr ⟨fun x hx => sub.subset x (hD x hx),posN,genN⟩
  haveₛ power := big.archive_l via []
  obtain_dep ⟨ι,id,idi⟩ := smap_identity_l I Z (X := C) (c := b) hw
  have ib : M.IsSetBijectionFromTo I ι C C := ⟨id.1,fun x hx => ⟨x,hx,(idi x x).mpr ⟨hx,rfl⟩⟩⟩
  have comp : It_comp_d l ι l := ⟨big.elementary.1.1.1.1,fun x y => ⟨fun xy =>
    ⟨y,xy,(idi y y).mpr ⟨by chaseₛ [big.elementary.1.1] ,rfl⟩⟩,
    fun ⟨z,xz,zy⟩ => (idi z y).mp zy |>.2 ▸ xz⟩⟩
  have next : Il_succ_d I ω n N W ζ J' H' b C T' l :=
    ⟨qN.val,E',t',A,V,b,G,p',C,T',l,ι,gN,power,big.model.code,ib,id,comp⟩
  obtain_dep ⟨fu,scope⟩ := fillₛ il_cut_coordinates_l via [budget.1]
  have dom y : M.mem y E' ↔ Rd_entry_d y ζ S :=
    ⟨scope y,fun yk => (coords y).mpr ((sub.relation y ζ).mp yk).2.2⟩
  have bu s x (sx : Rd_entry_d s x t') : Rd_entry_d x ζ S := by
    obtain ⟨hs,rfl⟩ := (rows s x).mp sx
    exact (dom s).mp hs
  have ou x (xk : Rd_entry_d x ζ S) : ∃ s, Rd_entry_d s x t' := ⟨x,(rows x x).mpr ⟨(dom x).mpr xk,rfl⟩⟩
  obtain_dep ⟨cB,cf,co,cl⟩ := fillₛ il_coordinate_map_l via [sub.target, fn0_function_l (ZF.modelsKP Z) ft]
  have chart s s' x x' (ss : Rd_entry_d s s' cB) (sx : Rd_entry_d s x t) (sx' : Rd_entry_d s' x' t') : Rd_entry_d x x' π :=
    ((rows s' x').mp sx').2 ▸ cl s x s' sx ss
  have vs₀ A : M.mem A V ↔ ∃ x, M.mem x H' ∧ Rt_trace_d I E' t' S x A := by
    refine (vs A).trans (exists_congr fun x => and_congr_right fun hx => forall_congr' fun s => ?_)
    apply iff_congr Iff.rfl
    apply and_congr_right
    intro _
    exact exists_congr fun y => and_congr_right fun sy => ((sub.relation y x).trans
      ((and_iff_right (fu.bound_l sy).2).trans (and_iff_right (hD x hx)))).symm
  haveₛ measures := il_trace_filter_iso_l via
    [sub.target, fn0_function_l (ZF.modelsKP Z) ft, fn0_function_l (ZF.modelsKP Z) fu]
  obtain_dep ⟨_,e,_,eb,ee,_,_,ex⟩ := fillₛ il_rel_ult_iso_l via [ultra.base, given, ult]
  obtainₛ u, ub, uv := ⟪invₛ(ν)⟫
  have ui := smap_of_iso_l I Z hw pres given.model.code ub (fun a b x y ax by₀ =>
    (νe.relation_l I Z hw given.model.code pres ((uv a x).mp ax) ((uv b y).mp by₀)).symm)
  obtain_dep ⟨v,vi,vg⟩ := smap_comp_l I Z ui ee
  obtain_dep ⟨f,fe,fg⟩ := smap_comp_l I Z vi re
  have fb : M.IsSetBijectionFromTo I f B₀ D' := ⟨fe.1,fun y hy => by
    chaseₛ⟩
  refine_pack ⟨H',b,C,T',l,m',D',d',S',f,ζ',P',J'',Hs,next,mm,point,sub',fb,fe,?_,kk,pp,jj',
    thD',thN',uD',uN',kpD',kpN',kD',pD',jD',mC,bd',id'⟩
  chaseₛ [ult]

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationGivenSuccessor

section _merged_1_RelationHistoryState
/-! # 从根行读取任意后继入口所需的真实参数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原理想、共同幂集、代表闭性和全内部统一化全都从根图运输。
    给定小迭代史读出的两个标记，与大行对应的根像由交换图逐点识别。 -/
theoremₛ il_history_state_l
    {ω α T Q G Q' G' A F z i p c₀ X₀ R₀ n₀ N₀ W₀ c X R n N W m₀ f₀ κ₀ ζ₀ P₀ J₀ J₀' κ J}
    (hw : M.IsOmega ω) (small : It_diagram_d I ω α T Q G) (large : It_diagram_d I ω α T Q' G')
    (pair : Il_pair_rows_d I α Q G Q' G' A F)
    (zc : Rd_entry_d z c₀ Q) (zn : Rd_entry_d z n₀ Q') (ic : Rd_entry_d i c Q) (in₀ : Rd_entry_d i n Q')
    (zm : Rd_entry_d z m₀ A) (zf : Rd_entry_d z f₀ F) (zp : It_map_d G z i p)
    (mx₀ : Smdl_d I c₀ X₀ R₀) (mn₀ : Smdl_d I n₀ N₀ W₀)
    (mx : Smdl_d I c X R) (mn : Smdl_d I n N W)
    (k₀ : Rd_entry_d κ₀ ζ₀ f₀) (j₀ : Rd_entry_d J₀ J₀' f₀)
    (ki : Rd_entry_d κ₀ κ p) (ji : Rd_entry_d J₀ J p)
    (mk : M.mem ζ₀ N₀) (mm : M.mem m₀ N₀) (mp : M.mem P₀ N₀) (mj : M.mem J₀' N₀)
    (kpX : (smdl_structure_l I (R := R₀) mx₀.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := W₀) mn₀.2.1).Models KP)
    (thX : Sc_theory_d I ω X₀ R₀) (thN : Sc_theory_d I ω N₀ W₀)
    (uX : Sc_uniform_d I ω X₀ R₀ κ₀) (uN : Sc_uniform_d I ω N₀ W₀ ζ₀)
    (budget : Il_budget_d (M := smdl_structure_l I (R := W₀) mn₀.2.1) ⟨ζ₀,mk⟩ ⟨m₀,mm⟩ ⟨P₀,mp⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := W₀) mn₀.2.1) ⟨ζ₀,mk⟩ ⟨J₀',mj⟩) :
    ∃ q m f ζ P J' D d S, It_map_d G' z i q ∧ Rd_entry_d i m A ∧ Rd_entry_d i f F ∧
      Rd_entry_d m₀ m q ∧ Rd_entry_d ζ₀ ζ q ∧ Rd_entry_d P₀ P q ∧ Rd_entry_d J₀' J' q ∧
      Rd_entry_d κ ζ f ∧ Rd_entry_d J J' f ∧
      (∀ x, M.mem x D ↔ Rd_entry_d x m W) ∧
      ∃ sub : Ssub_d I n d N W D S,
        M.IsSetBijectionFromTo I f X D ∧ Smap_d I ω c d X D f ∧
        (smdl_structure_l I (R := R) mx.2.1).Models KP ∧
        (smdl_structure_l I (R := W) sub.source.2.1).Models KP ∧
        Sc_theory_d I ω X R ∧ Sc_theory_d I ω N W ∧ Sc_uniform_d I ω X R κ ∧ Sc_uniform_d I ω N W ζ ∧
        ∃ (kD : M.mem ζ D) (pD : M.mem P D) (jD : M.mem J' D) (mN : M.mem m N),
          Il_budget_d (M := smdl_structure_l I (R := W) sub.source.2.1)
            ⟨ζ,sub.subset ζ kD⟩ ⟨m,mN⟩ ⟨P,sub.subset P pD⟩ ∧
          Id_ideal_d (M := smdl_structure_l I (R := W) sub.source.2.1)
            ⟨ζ,sub.subset ζ kD⟩ ⟨J',sub.subset J' jD⟩ := by
  have zi := small.map_bound_l Z zp
  have hi := (small.order.bound z i zi).2
  obtain_dep ⟨q,zq⟩ := large.map_l Z zi
  obtain_dep ⟨m,im⟩ := (pair.marker_domain i).mp hi
  obtain ⟨f,if₀⟩ := (pair.factor_domain i).mp hi
  obtain_dep ⟨D,d,S,mN,cut,sub,fb,fe⟩ := pair.cut_l Z hw im if₀ ic in₀ mx mn
  haveₛ fp := small.elementary via []
  haveₛ fq := large.elementary via []
  chaseₛ [fq.1] at ζ₀ as ⟨ζ,_,kq⟩
  chaseₛ [fq.1] at P₀ as ⟨P,_,pq⟩
  chaseₛ [fq.1] at J₀' as ⟨J',_,jq⟩
  haveₛ mq := pair.marker_move .. zq zm im
  haveₛ kf := pair.commute .. zp zq zf if₀ κ₀ κ ζ₀ ζ ki k₀ kq
  haveₛ jf := pair.commute .. zp zq zf if₀ J₀ J J₀' J' ji j₀ jq
  have extX : Rf_ext_d I X₀ R₀ := fun a ha b hb eq => congrArg Subtype.val
    (kpX.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have extN : Rf_ext_d I N₀ W₀ := fun a ha b hb eq => congrArg Subtype.val
    (kpN.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have moved := il_native_budget_image_l Z hw mn₀ sub.source extN fq ⟨ζ₀,mk⟩ ⟨m₀,mm⟩ ⟨P₀,mp⟩ kq mq pq budget
  have newI := il_native_ideal_image_l Z hw mn₀ sub.source fq kq jq ideal
  exact_pack ⟨q,m,f,ζ,P,J',D,d,S,zq,im,if₀,mq,kq,pq,jq,kf,jf,cut,sub,fb,fe,
    by balance [fp.native_models_l] ,fq.native_models_l Z hw mn₀ sub.source kpN,
    by balance [thX.map_l] ,thN.map_l I Z hw mn₀ sub.source fq,
    il_uniform_image_l Z hw mx₀ mx extX (fp.extensional_l Z hw mx₀ mx extX) fp ki uX,
    il_uniform_image_l Z hw mn₀ sub.source extN (fq.extensional_l Z hw mn₀ sub.source extN) fq kq uN,
    fb.1.1.output_mem_of_pairMember kf,(cut P).mpr moved.2.2.1,by chaseₛ,mN,moved,newI⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryState
