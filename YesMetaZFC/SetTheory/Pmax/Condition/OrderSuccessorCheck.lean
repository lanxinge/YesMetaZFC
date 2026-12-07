import YesMetaZFC.SetTheory.Pmax.Condition.RowParameters

/-! # 从有界求值检查恢复实际泛型后继 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Co_succ_eval0_d / co_succ_eval0_m (D Y κ j f y) in M using (Extensional M) :=
  ⟪Sfun_d(D,κ,f) ∧ y ∈ Y ∧ ∃ F ∈ Y, rd_entry0_sat_l(f,F,j) ∧ rd_entry0_sat_l(κ,y,F)⟫

theorem co_succ_eval0_delta_l {n} (D Y κ j f y : Term n) :
    (co_succ_eval0_m D Y κ j f y).IsDelta0 :=
  .conj (.conj (.mem ..) (.existsMem _ (fn0_delta_l ..)))
    (.conj (.mem ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

set_predicate Co_succ_values0_d / co_succ_values0_m (D R H f g x y) in M using (Extensional M) :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(x,y) ↔ Rp_eq_d(D,H,f,g)) ∧
    (x ∈ y ↔ ∃ A ∈ H, ∀ i ∈ A, ∃ v ∈ D, ∃ w ∈ D,
      rd_entry0_sat_l(i,v,f) ∧ rd_entry0_sat_l(i,w,g) ∧ rd_entry0_sat_l(v,w,R))⟫

theorem co_succ_values0_delta_l {n} (D R H f g x y : Term n) :
    (co_succ_values0_m D R H f g x y).IsDelta0 :=
  .conj (.iff (.atom ..) (rp_eq_delta_l ..)) (.iff (.mem ..) (.existsMem _ (.forallMem _
    (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))

/-- 对同一实际函数池检验求值总性、满覆盖、商核、商隶属和常值箭头。 -/
set_predicate Co_succ_graph0_d / co_succ_graph0_m (D R Y κ H j) in M using (Extensional M) :=
  ⟪fn0_sat_l(D,Y,j) ∧
    (∀ f ∈ D, Sfun_d(D,κ,f) → ∃ y ∈ Y, Co_succ_eval0_d(D,Y,κ,j,f,y)) ∧
    (∀ y ∈ Y, ∃ f ∈ D, Co_succ_eval0_d(D,Y,κ,j,f,y)) ∧
    (∀ f ∈ D, ∀ g ∈ D, ∀ x ∈ Y, ∀ y ∈ Y,
      Co_succ_eval0_d(D,Y,κ,j,f,x) → Co_succ_eval0_d(D,Y,κ,j,g,y) → Co_succ_values0_d(D,R,H,f,g,x,y)) ∧
    ∀ x ∈ D, ∀ f ∈ D, ∀ y ∈ Y, Sfun_d(D,κ,f) → (∀ i ∈ κ, rd_entry0_sat_l(i,x,f)) →
      rd_entry0_sat_l(x,y,j) → Co_succ_eval0_d(D,Y,κ,j,f,y)⟫

theorem co_succ_graph0_delta_l {n} (D R Y κ H j : Term n) :
    (co_succ_graph0_m D R Y κ H j).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.conj (.forallMem _ (.imp ?_ (.existsMem _ (co_succ_eval0_delta_l ..)))) ?_)
  · exact .conj (.mem ..) (.existsMem _ (fn0_delta_l ..))
  refine .conj (.forallMem _ (.existsMem _ (co_succ_eval0_delta_l ..))) ?_
  refine .conj (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (co_succ_eval0_delta_l ..) (.imp (co_succ_eval0_delta_l ..) (co_succ_values0_delta_l ..))))))) ?_
  exact .forallMem _ (.forallMem _ (.forallMem _ (.imp
    (.conj (.mem ..) (.existsMem _ (fn0_delta_l ..))) (.imp (.forallMem _ (rd_entry0_delta_l ..))
      (.imp (rd_entry0_delta_l ..) (co_succ_eval0_delta_l ..))))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 从固定源上的实际原泛型及有界求值检查构造完整后继。
    商投影后的降图是满的关系同构，初等性与常值图均由实际商给出。 -/
theorem co_succ_graph_read_l {ω D c R κ J P H q Y d S j : M.Domain}
    (hw : M.IsOmega ω) (row : Co_row_d Z ω c D R κ J P) (dst : Smem_d I d Y S)
    (raw : Il_pos_generic_d D R κ J q H) (cert : Co_succ_graph0_d D R Y κ H j) :
    Il_succ_d I ω c D R κ J H d Y S j := by
  obtain_dep ⟨ultra,_,_⟩ := co_pos_generic_props_l Z row.transitive row.model row.kp row.kappa_mem
    row.power_mem row.ideal_mem row.power row.ideal row.normal raw
  obtain_dep ⟨f₀,fD,ff,_⟩ := il_const_member_l Z row.model row.transitive row.kp row.kappa_mem row.kappa_mem row.kappa_mem
  obtain_dep ⟨F,o,π,B,T,rep,model⟩ := rp_family_model_l I Z ultra.base fD ff R
  obtain_dep ⟨e,elem,rows⟩ := rs_constant_embedding_l Z hw row.transitive row.model row.theory row.uniform
    row.kappa_mem row.power ultra rep model
  have pool f : M.mem f F ↔ Sfun_d D κ f := by
    refine (rep f).trans ⟨fun ⟨fd,h⟩ => sc_function_domain_l
      (row.theory.algebra_l I kp row.transitive row.model) fd h,
      fun h => ⟨h.1,h.function_l row.transitive⟩⟩
  obtain_dep ⟨jf,total,onto,compare,constant⟩ := cert
  have cmp {f g x y} (fx : Co_succ_eval0_d D Y κ j f x) (gy : Co_succ_eval0_d D Y κ j g y) :
      (x = y ↔ Rp_eq_d D H f g) ∧ (M.mem x y ↔ Rp_rel_d I D H R f g) :=
    compare f fx.1.1 g gy.1.1 x fx.2.1 y gy.2.1 fx gy
  let ρ : Env M 6 := ⟨fun i => [F,π,D,Y,κ,j].get i,fun _ => j⟩
  let φ : BinarySchema 6 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
      (co_succ_eval0_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest (.bound 1))) }
  have sat b y : φ.denote ρ b y ↔ ∃ f, M.mem f F ∧ Rd_entry_d f b π ∧ Co_succ_eval0_d D Y κ j f y := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,co_succ_eval0_sat_l Z.1]
    rfl
  have kernel {f g b v} (fb : Rd_entry_d f b π) (gv : Rd_entry_d g v π) :=
    rp_kernel_l I Z.1 ultra.base model.map fb gv
  obtain_dep ⟨ν,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := B) (target := Y)
    (fun b bB => by
      obtain_dep ⟨f,fb⟩ := (model.map.range b).mp bB
      have fF := model.map.projection.input_mem_of_pairMember fb
      have sf := (pool f).mp fF
      obtain_dep ⟨y,_,fy⟩ := total f sf.1 sf
      exact ⟨y,(sat b y).mpr ⟨f,fF,fb,fy⟩⟩)
    (fun b _ x y bx by₀ => by
      obtain_dep ⟨f,_,fb,fx⟩ := (sat b x).mp bx
      obtain_dep ⟨g,_,gb,gy⟩ := (sat b y).mp by₀
      exact (cmp fx gy).1.mpr ((kernel fb gb).mp rfl))
    (fun b y _ by₀ => by
      obtain_dep ⟨f,_,_,fy⟩ := (sat b y).mp by₀
      exact fy.2.1)
  have leg {f b y} (fb : Rd_entry_d f b π) (fy : Co_succ_eval0_d D Y κ j f y) : Rd_entry_d b y ν :=
    (read b y).mpr ⟨model.map.projection.output_mem_of_pairMember fb,
      (sat b y).mpr ⟨f,model.map.projection.input_mem_of_pairMember fb,fb,fy⟩⟩
  have get {b y} (by₀ : Rd_entry_d b y ν) : ∃ f, Rd_entry_d f b π ∧ Co_succ_eval0_d D Y κ j f y := by
    obtain_dep ⟨f,_,fb,fy⟩ := (sat b y).mp ((read b y).mp by₀).2
    exact ⟨f,fb,fy⟩
  have bij : M.IsSetBijectionFromTo I ν B Y := by
    refine ⟨⟨fn,?_⟩,?_⟩
    · intro b v y by₀ vy
      obtain_dep ⟨f,fb,fy⟩ := get by₀
      obtain_dep ⟨g,gv,gy⟩ := get vy
      exact (kernel fb gv).mpr ((cmp fy gy).1.mp rfl)
    · intro y yY
      obtain_dep ⟨f,_,fy⟩ := onto y yY
      obtain_dep ⟨b,bB,fb⟩ := model.map.projection.2.2 f ((pool f).mpr fy.1)
      exact ⟨b,bB,leg fb fy⟩
  have iso := smap_of_iso_l I Z hw model.code dst.1 bij (fun b v x y bx vy => by
    obtain_dep ⟨f,fb,fx⟩ := get bx
    obtain_dep ⟨g,gv,gy⟩ := get vy
    exact (model.relation f g b v fb gv).trans ((cmp fx gy).2.symm.trans
      ⟨fun h => (dst.2 x y).mpr ⟨fx.2.1,gy.2.1,h⟩,fun h => ((dst.2 x y).mp h).2.2⟩))
  have const {x b y} (xb : Rd_entry_d x b e) (xy : Rd_entry_d x y j) : Rd_entry_d b y ν := by
    obtain_dep ⟨xD,f,fF,hf,fb⟩ := (rows x b).mp xb
    have sf := (pool f).mp fF
    exact leg fb (constant x xD f sf.1 y (jf.bound_l xy).2 sf hf xy)
  have comp : It_comp_d e ν j := ⟨(fn0_function_l kp jf).1.1,fun x y => ⟨fun xy => by
    obtain_dep ⟨b,_,xb⟩ := elem.1.1.2.2 x (jf.bound_l xy).1
    exact ⟨b,xb,const xb xy⟩,fun ⟨b,xb,by₀⟩ => by
    obtain_dep ⟨v,_,xv⟩ := jf.2.1 x (elem.1.1.input_mem_of_pairMember xb)
    exact (fn.1.2 b v y (const xb xv) by₀) ▸ xv⟩⟩
  have los : Il_los_d Z ω κ D c R H o π B :=
    fun _ _ _ _ _ hc space ha he ha' hz =>
      rs_satisfies_l Z hw row.transitive row.model row.theory row.uniform row.kappa_mem row.power ultra rep model
        space hc ha he ha' hz
  let ult : Il_ult_d Z ω κ D c R H o F π B T e := ⟨rep,model,elem,rows,los⟩
  obtain_dep ⟨t,arc⟩ := co_raw_archive_l Z row.transitive row.model row.kappa_mem row.kp row.theory row.power ultra ult
  exact_pack ⟨q,κ,t,P,H,o,F,π,B,T,e,ν,raw,arc,dst.1,bij,iso,comp⟩

/-- 任意坐标呈示的真实后继都满足同一个有界求值检查。
    任意坐标图的恒等类进入旧临界点，商的核及隶属沿该图逐点读回。 -/
theorem co_succ_graph_of_step_l {ω D c R κ J P H Y d S j : M.Domain}
    (hw : M.IsOmega ω) (row : Co_row_d Z ω c D R κ J P) (trY : M.TransitiveSet Y) (dst : Smem_d I d Y S)
    (step : Il_succ_d I ω c D R κ J H d Y S j) :
    (∃ q, M.mem q D ∧ Il_pos_generic_d D R κ J q H) ∧ Co_succ_graph0_d D R Y κ H j := by
  have jm := (step.arrow_l Z).2
  obtain_dep ⟨κ',κκ',_,fix,_,_⟩ := co_succ_seed_l Z hw row.transitive row.model row.kp row.kappa_mem
    row.power_mem row.ideal_mem row.limit row.theory row.power row.bounded row.ideal row.normal trY dst step
  obtain_dep ⟨q,E,t,A,U,o,F,π,B,T,e,ν,raw,arc,_,bij,iso,comp⟩ := step
  obtain_dep ⟨ultra,norm,null⟩ := co_pos_generic_props_l Z row.transitive row.model row.kp row.kappa_mem
    row.power_mem row.ideal_mem row.power row.ideal row.normal raw
  obtain_dep ⟨h,th,coord⟩ := co_ult_id_class_l Z hw row.transitive row.model row.kp row.kappa_mem row.theory
    row.limit row.power ultra norm null row.bounded arc
  obtain_dep ⟨ft,bd,onto,pool,hu,trace,family,model,map,rows⟩ := arc
  obtain_dep ⟨u,uY,hu₀⟩ := iso.1.1.2.2 h (model.map.projection.output_mem_of_pairMember th)
  have move {b v x y} (bx : Rd_entry_d b x ν) (vy : Rd_entry_d v y ν) :
      Rd_entry_d b v T ↔ M.mem x y :=
    (iso.relation_l I Z hw model.code dst.1 bx vy).trans
      ⟨fun h => ((dst.2 x y).mp h).2.2,fun h => (dst.2 x y).mpr
        ⟨iso.1.1.output_mem_of_pairMember bx,iso.1.1.output_mem_of_pairMember vy,h⟩⟩
  have seed : Rd_entry_d h κ ν := by
    have eq : u = κ := Z.1.eq_of_same_members u κ fun x => ⟨fun xu => by
      obtain_dep ⟨b,_,bx⟩ := bij.2 x (trY u uY x xu)
      obtain_dep ⟨a,aκ,ab⟩ := (coord.below b).mp ((move bx hu₀).mpr xu)
      exact jm.1.1.1.2 a a x (fix a aκ) ((comp.2 a x).mpr ⟨b,ab,bx⟩) ▸ aκ,fun xκ => by
      obtain_dep ⟨b,xb,bx⟩ := (comp.2 x x).mp (fix x xκ)
      exact (move bx hu₀).mp ((coord.below b).mpr ⟨x,xκ,xb⟩)⟩
    exact eq ▸ hu₀
  let K : (smdl_structure_l I (R := R) row.model.1.2.1).Domain := ⟨κ,row.kappa_mem⟩
  have ext := rf_ext_mem_l I Z.1 row.transitive row.model
  have source {f : M.Domain} : Sfun_d D κ f ↔ Rf_fun_d I D R κ f :=
    (rf_fun_mem_l I Z.1 row.transitive row.model row.kappa_mem).symm
  have rep {f} (ff : Sfun_d D κ f) : ∃ g, M.mem g F ∧ Rc_graph_d I D R t f g := by
    let f₀ : (smdl_structure_l I (R := R) row.model.1.2.1).Domain := ⟨f,ff.1⟩
    obtain_dep ⟨C,fC⟩ := (rf_fun_native_l I row.model.1.2.1 row.kp.1 K f₀).mp (source.mp ff)
    obtain_dep ⟨g,fg,eval⟩ := smdl_function_l Z row.model.1.2.1 row.kp.1 K C f₀ fC ft bd
    have graph := (rc_graph_native_l I row.model.1.2.1 row.kp.1 ft fg f₀).mpr eval
    exact ⟨g,(family g).mpr ⟨fg,f,source.mp ff,graph⟩,graph⟩
  have evaluate {f g b x} (ff : Rf_fun_d I D R κ f) (fg : Rc_graph_d I D R t f g) (gb : Rd_entry_d g b π)
      (bx : Rd_entry_d b x ν) : Co_succ_eval0_d D Y κ j f x := by
    obtain_dep ⟨v,vB,fv⟩ := map.1.1.2.2 f (ff.mem_l I)
    obtain_dep ⟨g',_,con,gv⟩ := ((rows f v).mp fv).2
    obtain_dep ⟨Q,qY,vQ⟩ := iso.1.1.2.2 v vB
    have qx := rc_application_l Z hw row.model.1 ext row.theory K row.uniform ft bd pool hu family model dst.1 iso
      ff fg con th gb gv seed bx vQ
    exact_pack ⟨source.mpr ff,iso.1.1.output_mem_of_pairMember bx,Q,qY,(comp.2 f Q).mpr ⟨v,fv,vQ⟩,
      (rf_val_mem_l I Z.1 trY dst qY).mp qx⟩
  have unique {f x y} (fx : Co_succ_eval0_d D Y κ j f x) (fy : Co_succ_eval0_d D Y κ j f y) : x = y := by
    obtain_dep ⟨⟨_,C,cD,fn⟩,_,Q,_,fQ,kx⟩ := fx
    obtain_dep ⟨_,_,Q',_,fQ',ky⟩ := fy
    obtain_dep ⟨W,_,cW⟩ := jm.1.1.2.2 C cD
    have funQ := (jm.function_l Z hw row.transitive trY row.model dst κκ' cW fQ).mp fn
    exact (fn0_function_l kp funQ).1.2 κ x y kx ((jm.1.1.1.2 f Q' Q fQ' fQ) ▸ ky)
  have repr {f x} (fx : Co_succ_eval0_d D Y κ j f x) :
      ∃ g b, Rc_graph_d I D R t f g ∧ Rd_entry_d g b π ∧ Rd_entry_d b x ν := by
    obtain_dep ⟨g,gF,fg⟩ := rep fx.1
    obtain_dep ⟨b,bB,gb⟩ := model.map.projection.2.2 g gF
    obtain_dep ⟨y,_,by₀⟩ := iso.1.1.2.2 b bB
    exact ⟨g,b,fg,gb,(unique (evaluate (source.mp fx.1) fg gb by₀) fx) ▸ by₀⟩
  have pull (P Q : M.Domain → Prop)
      (same : ∀ s i, Rd_entry_d s i t → (P s ↔ Q i)) :
      (∃ V, M.mem V U ∧ ∀ s, M.mem s V → P s) ↔ (∃ C, M.mem C H ∧ ∀ i, M.mem i C → Q i) := by
    have val {C V s i} (h : Rt_trace_d I E t R C V) (cD : M.mem C D) (si : Rd_entry_d s i t) :
        M.mem s V ↔ M.mem i C :=
      (h.value_l I (fn0_function_l kp ft) si).trans ⟨fun v => ((row.model.2 i C).mp v).2.2,
        fun hi => (row.model.2 i C).mpr ⟨(ft.bound_l si).2,cD,hi⟩⟩
    constructor
    · rintro ⟨V,vu,ps⟩
      obtain_dep ⟨C,ch,h⟩ := (trace V).mp vu
      have cD := ((row.power C).mp (ultra.admissible C ch)).1
      refine ⟨C,ch,fun i ic => ?_⟩
      have iκ := ultra.base.bounds C ch i ic
      obtain_dep ⟨s,si⟩ := onto i ((row.model.2 i κ).mpr
        ⟨row.transitive κ row.kappa_mem i iκ,row.kappa_mem,iκ⟩)
      exact (same s i si).mp (ps s ((val h cD si).mpr ic))
    · rintro ⟨C,ch,pr⟩
      obtain_dep ⟨V,h⟩ := rt_trace_exists_l I Z E t R C
      have vu := (trace V).mpr ⟨C,ch,h⟩
      have cD := ((row.power C).mp (ultra.admissible C ch)).1
      refine ⟨V,vu,fun s sv => ?_⟩
      obtain_dep ⟨i,_,si⟩ := ft.2.1 s (hu.base.bounds V vu s sv)
      exact (same s i si).mpr (pr i ((val h cD si).mp sv))
  have entry {f g s i v} (fg : Rc_graph_d I D R t f g) (ff : Sfun_d D κ f) (si : Rd_entry_d s i t) :
      Rd_entry_d s v g ↔ Rd_entry_d i v f :=
    (fg s i v si).trans (rf_val_mem_l I Z.1 row.transitive row.model ff.1)
  refine_pack ⟨⟨q,raw.1,raw⟩,fn0_of_function_l kp jm.1.1,?_,?_,?_,?_⟩
  · intro f _ ff
    obtain_dep ⟨g,gF,fg⟩ := rep ff
    obtain_dep ⟨b,bB,gb⟩ := model.map.projection.2.2 g gF
    obtain_dep ⟨x,xY,bx⟩ := iso.1.1.2.2 b bB
    exact ⟨x,xY,evaluate (source.mp ff) fg gb bx⟩
  · intro x xY
    obtain_dep ⟨b,bB,bx⟩ := bij.2 x xY
    obtain_dep ⟨g,gb⟩ := (model.map.range b).mp bB
    obtain_dep ⟨_,f,ff,fg⟩ := (family g).mp (model.map.projection.input_mem_of_pairMember gb)
    exact ⟨f,ff.mem_l I,evaluate ff fg gb bx⟩
  · intro f _ g _ x _ y _ fx gy
    obtain_dep ⟨g₀,b,fg,gb,bx⟩ := repr fx
    obtain_dep ⟨g₁,v,gg,gv,vy⟩ := repr gy
    have eq : x = y ↔ b = v :=
      ⟨fun h => bij.1.2 b v y (h ▸ bx) vy,fun h => iso.1.1.1.2 v x y (h ▸ bx) vy⟩
    refine ⟨eq.trans ((rp_kernel_l I Z.1 hu.base model.map gb gv).trans ?_),
      (move bx vy).symm.trans ((model.relation g₀ g₁ b v gb gv).trans ?_)⟩
    · apply pull
      intro s i si
      exact exists_congr fun w => and_congr_right fun _ => and_congr
        (entry fg fx.1 si) (entry gg gy.1 si)
    · apply pull
      intro s i si
      exact exists_congr fun w => and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ =>
        and_congr (entry fg fx.1 si) (and_congr (entry gg gy.1 si) Iff.rfl)
  · intro x xD f _ y _ ff fx xy
    obtain_dep ⟨g,gF,fg⟩ := rep ff
    obtain_dep ⟨b,bB,gb⟩ := model.map.projection.2.2 g gF
    obtain_dep ⟨v,ev⟩ := (comp.2 x y).mp xy
    obtain_dep ⟨_,g',_,con,gv⟩ := (rows x v).mp ev.1
    have eq : b = v := (rp_kernel_l I Z.1 hu.base model.map gb gv).mpr ⟨E,hu.base.top,fun s se => by
      obtain_dep ⟨i,_,si⟩ := ft.2.1 s se
      have iκ := ((row.model.2 i κ).mp (bd s i si)).2.2
      exact ⟨x,xD,(entry fg ff si).mpr (fx i iκ),con s se⟩⟩
    exact evaluate (source.mp ff) fg gb (eq.symm ▸ ev.2)

end YesMetaZFC.SetTheory.Pmax
