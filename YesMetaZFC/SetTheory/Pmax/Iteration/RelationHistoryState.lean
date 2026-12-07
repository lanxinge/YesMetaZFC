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
theorem il_given_successor_l
    {ω c X R d D S n N W m π κ ζ J J' P H a₀ B₀ T₀ j₀ : M.Domain}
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
  have kX := bij.1.1.input_mem_of_pairMember k
  have jX := bij.1.1.input_mem_of_pairMember jj
  obtain_dep ⟨q,s,_,hX,pos,order,gen⟩ := il_pos_generic_read_l Z mx kpX kX jX g₀
  obtain_dep ⟨ft,bt,ot,u₀,us,given⟩ := il_rel_ultra_read_l Z hw mx kX kpX thX uX cert
  have base := u₀.base
  have ext : Rf_ext_d I X R := fun a ha b hb eq => congrArg Subtype.val
    (kpX.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have exD : Rf_ext_d I D S := map.extensional_l Z hw mx sub.target ext
  have kD := bij.1.1.output_mem_of_pairMember k
  have jD := bij.1.1.output_mem_of_pairMember jj
  have kpD := map.native_models_l Z hw mx sub.target kpX
  have thD := thX.map_l I Z hw mx sub.target map
  have uD := il_uniform_image_l Z hw mx sub.target ext exD map k uX
  obtain_dep ⟨H',hD,Hs,paired,transfer⟩ := il_ideal_generic_iso_l Z hw mx sub.target map bij k jj exD hX q s pos order gen
  obtain_dep ⟨E',t',A,Q,RQ,LQ,aQ,q₀,s₀,qN,sN,coords,fn,rows,_,source,pos₀,order₀,posN,orderN,_,_,_,_,_,_,gset,_,successor⟩ :=
    il_relation_successor_l Z hw sub cut mN kD pD jD kpD kpN budget ideal thD thN uD uN
  have g := (gset H').mpr ⟨hD,transfer q₀ s₀ pos₀ order₀⟩
  obtain_dep ⟨genN,V,ultra,vs,F',G,a',b,p₀,p',B',C,S₀,T',r,j',l,m',ult,big,_,mm,comm,D',d',S',point,sub',
    rb,re,_,ζ',P',J'',_,_,_,kk,pp,jj',thD',thN',uD',uN',kpD',kpN',kD',pD',jD',mC,bd',id'⟩ := successor H' g
  have bounds s x (sx : Rd_entry_d s x t') : Rd_entry_d x ζ W := by
    obtain ⟨hs,rfl⟩ := (rows s x).mp sx
    exact (coords s).mp hs
  have onto x (hx : Rd_entry_d x ζ W) : ∃ s, Rd_entry_d s x t' :=
    ⟨x,(rows x x).mpr ⟨(coords x).mpr hx,rfl⟩⟩
  have gN := (il_pos_generic_iff_l Z (H := H') sub.source ⟨ζ,sub.subset ζ kD⟩
    ⟨J',sub.subset J' jD⟩ qN sN orderN).mpr ⟨fun x hx => sub.subset x (hD x hx),posN,genN⟩
  have power := big.archive_l Z kpN fn bounds onto source ultra vs
  obtain_dep ⟨ι,id,idi⟩ := smap_identity_l I Z (X := C) (c := b) hw
  have ib : M.IsSetBijectionFromTo I ι C C := ⟨id.1,fun x hx => ⟨x,hx,(idi x x).mpr ⟨hx,rfl⟩⟩⟩
  have comp : It_comp_d l ι l := ⟨big.elementary.1.1.1.1,fun x y => ⟨fun xy =>
    ⟨y,xy,(idi y y).mpr ⟨big.elementary.1.1.output_mem_of_pairMember xy,rfl⟩⟩,
    fun ⟨z,xz,zy⟩ => (idi z y).mp zy |>.2 ▸ xz⟩⟩
  have next : Il_succ_d I ω n N W ζ J' H' b C T' l :=
    ⟨qN.val,E',t',A,V,b,G,p',C,T',l,ι,gN,power,big.model.code,ib,id,comp⟩
  obtain_dep ⟨fu,scope⟩ := il_cut_coordinates_l Z sub mN kD cut budget.1 coords rows fn
  have dom y : M.mem y E' ↔ Rd_entry_d y ζ S :=
    ⟨scope y,fun yk => (coords y).mpr ((sub.relation y ζ).mp yk).2.2⟩
  have bu s x (sx : Rd_entry_d s x t') : Rd_entry_d x ζ S := by
    obtain ⟨hs,rfl⟩ := (rows s x).mp sx
    exact (dom s).mp hs
  have ou x (xk : Rd_entry_d x ζ S) : ∃ s, Rd_entry_d s x t' := ⟨x,(rows x x).mpr ⟨(dom x).mpr xk,rfl⟩⟩
  obtain_dep ⟨cB,cf,co,cl⟩ := il_coordinate_map_l Z hw mx sub.target map bij k (fn0_function_l (ZF.modelsKP Z) ft) bt ot dom
  have chart s s' x x' (ss : Rd_entry_d s s' cB) (sx : Rd_entry_d s x t) (sx' : Rd_entry_d s' x' t') : Rd_entry_d x x' π :=
    ((rows s' x').mp sx').2 ▸ cl s x s' sx ss
  have vs₀ A : M.mem A V ↔ ∃ x, M.mem x H' ∧ Rt_trace_d I E' t' S x A := by
    refine (vs A).trans (exists_congr fun x => and_congr_right fun hx => forall_congr' fun s => ?_)
    apply iff_congr Iff.rfl
    apply and_congr_right
    intro _
    exact exists_congr fun y => and_congr_right fun sy => ((sub.relation y x).trans
      ((and_iff_right (fu.bound_l sy).2).trans (and_iff_right (hD x hx)))).symm
  have measures := il_trace_filter_iso_l Z hw mx sub.target map bij (fn0_function_l (ZF.modelsKP Z) ft)
    (fn0_function_l (ZF.modelsKP Z) fu) cf chart hX hD paired us vs₀
  obtain_dep ⟨_,e,_,eb,ee,_,_,ex⟩ := il_rel_ult_iso_l Z hw mx sub.target map bij k ext ft fu bt bu ot ou cf co chart
    base ultra.base measures given ult
  obtain_dep ⟨u,ub,uv⟩ := ZF.exists_inverseBijectionWithPairs Z I νbij
  have ui := smap_of_iso_l I Z hw pres given.model.code ub (fun a b x y ax by₀ =>
    (νe.relation_l I Z hw given.model.code pres ((uv a x).mp ax) ((uv b y).mp by₀)).symm)
  obtain_dep ⟨v,vi,vg⟩ := smap_comp_l I Z ui ee
  obtain_dep ⟨f,fe,fg⟩ := smap_comp_l I Z vi re
  have fb : M.IsSetBijectionFromTo I f B₀ D' := ⟨fe.1,fun y hy => by
    obtain_dep ⟨z,hz,zy⟩ := rb.2 y hy
    obtain_dep ⟨x,hx,xz⟩ := eb.2 z hz
    obtain_dep ⟨w,hw,wx⟩ := ub.2 x hx
    exact ⟨w,hw,(fg w y).mpr ⟨hw,z,(vg w z).mpr ⟨hw,x,wx,xz⟩,zy⟩⟩⟩
  refine_pack ⟨H',b,C,T',l,m',D',d',S',f,ζ',P',J'',Hs,next,mm,point,sub',fb,fe,?_,kk,pp,jj',
    thD',thN',uD',uN',kpD',kpN',kD',pD',jD',mC,bd',id'⟩
  intro x y a b xy xa ab
  obtain_dep ⟨z,xz,zy⟩ := (arrow.2 x y).mp xy
  have hy := νbij.1.1.output_mem_of_pairMember zy
  obtain_dep ⟨w,_,aw⟩ := ult.elementary.1.1.2.2 a (bij.1.1.output_mem_of_pairMember xa)
  have zw := ex x a z w xa xz aw
  exact (fg y b).mpr ⟨hy,w,(vg y w).mpr ⟨hy,z,(uv y z).mpr zy,zw⟩,comm a w b aw ab⟩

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
theorem il_history_state_l
    {ω α T Q G Q' G' A F z i p c₀ X₀ R₀ n₀ N₀ W₀ c X R n N W m₀ f₀ κ₀ ζ₀ P₀ J₀ J₀' κ J : M.Domain}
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
  have fp := small.elementary z i p c₀ X₀ R₀ c X R zp zc ic mx₀ mx
  have fq := large.elementary z i q n₀ N₀ W₀ n N W zq zn in₀ mn₀ mn
  obtain_dep ⟨ζ,_,kq⟩ := fq.1.1.2.2 ζ₀ mk
  obtain_dep ⟨P,_,pq⟩ := fq.1.1.2.2 P₀ mp
  obtain_dep ⟨J',_,jq⟩ := fq.1.1.2.2 J₀' mj
  have mq := pair.marker_move z i q m₀ m zq zm im
  have kf := pair.commute z i p q f₀ f zp zq zf if₀ κ₀ κ ζ₀ ζ ki k₀ kq
  have jf := pair.commute z i p q f₀ f zp zq zf if₀ J₀ J J₀' J' ji j₀ jq
  have extX : Rf_ext_d I X₀ R₀ := fun a ha b hb eq => congrArg Subtype.val
    (kpX.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have extN : Rf_ext_d I N₀ W₀ := fun a ha b hb eq => congrArg Subtype.val
    (kpN.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have moved := il_native_budget_image_l Z hw mn₀ sub.source extN fq ⟨ζ₀,mk⟩ ⟨m₀,mm⟩ ⟨P₀,mp⟩ kq mq pq budget
  have newI := il_native_ideal_image_l Z hw mn₀ sub.source fq kq jq ideal
  exact_pack ⟨q,m,f,ζ,P,J',D,d,S,zq,im,if₀,mq,kq,pq,jq,kf,jf,cut,sub,fb,fe,
    fp.native_models_l Z hw mx₀ mx kpX,fq.native_models_l Z hw mn₀ sub.source kpN,
    thX.map_l I Z hw mx₀ mx fp,thN.map_l I Z hw mn₀ sub.source fq,
    il_uniform_image_l Z hw mx₀ mx extX (fp.extensional_l Z hw mx₀ mx extX) fp ki uX,
    il_uniform_image_l Z hw mn₀ sub.source extN (fq.extensional_l Z hw mn₀ sub.source extN) fq kq uN,
    fb.1.1.output_mem_of_pairMember kf,(cut P).mpr moved.2.2.1,fb.1.1.output_mem_of_pairMember jf,mN,moved,newI⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryState
