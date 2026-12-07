import YesMetaZFC.SetTheory.Pmax.Condition.SeedCoordinate
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorLos
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.Model.SetTheory.Relations.Collapse
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

section _merged_0_SeedSuccessor
/-! # 给定正集种子的实际单模型后继 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 传递行使用原 κ 作坐标，真实子集迹和函数代表逐点一致。 -/
theorem co_raw_archive_l {ω κ D c R P U o F π B S j : M.Domain}
    (tr : M.TransitiveSet D) (src : Smem_d I c D R) (κD : M.mem κ D)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (th : Sc_theory_d I ω D R) (power : FilterZF.Source_d D κ P)
    (ultra : FilterZF.Rel_ultra_d (ℳ := M) κ P U) (ult : Il_ult_d Z ω κ D c R U o F π B S j) :
    ∃ t, Il_rel_ultra_d I ω c D R κ U κ t P U o F π B S j := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  have ext : Extensional L := smem_ext_l I src.1 src.2 tr Z.1
  obtain_dep ⟨t,ft₀,read⟩ := fn0_identity_l kp κ
  have ft := ft₀.mono_target_l (tr κ κD)
  have trace {C A : M.Domain} (cD : M.mem C D) :
      Rt_trace_d I κ t R C A ↔ ∀ x, M.mem x A ↔ M.mem x κ ∧ M.mem x C := by
    refine forall_congr' fun x => iff_congr Iff.rfl ?_
    exact and_congr_right fun xκ => ⟨fun ⟨y,xy,yc⟩ =>
      ((read x y).mp xy).2.symm ▸ ((src.2 y C).mp yc).2.2,
      fun xc => ⟨x,(read x x).mpr ⟨xκ,rfl⟩,(src.2 x C).mpr ⟨tr κ κD x xκ,cD,xc⟩⟩⟩
  have sources : Rt_source_d I D R κ t P := by
    intro A
    constructor
    · intro h
      obtain_dep ⟨aD,sub⟩ := (power A).mp h
      exact ⟨A,aD,(trace aD).mpr fun x => ⟨fun xa => ⟨sub x xa,xa⟩,And.right⟩⟩
    · rintro ⟨C,cD,tab⟩
      have arb := (trace cD).mp tab
      let φ : Delta0UnarySchema 1 := {code := .mem 0 1,delta0 := .mem _ _}
      let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
      obtain_dep ⟨E,eD,inter⟩ := il_delta_separate_l Z src tr kD φ ρ (fun _ => cD) κD
      have cut x : M.mem x E ↔ M.mem x κ ∧ M.mem x C :=
        (inter x).trans (and_congr_right fun _ => Iff.rfl)
      have eq := Z.1.eq_of_same_members E A (fun x => (cut x).trans (arb x).symm)
      exact eq ▸ (power E).mpr ⟨eD,fun x hx => ((cut x).mp hx).1⟩
  have fibers : ∀ A, M.mem A U ↔ ∃ C, M.mem C U ∧ Rt_trace_d I κ t R C A := by
    intro A
    constructor
    · intro au
      have ⟨aD,sub⟩ := (power A).mp (ultra.admissible A au)
      exact ⟨A,au,(trace aD).mpr fun x => ⟨fun xa => ⟨sub x xa,xa⟩,And.right⟩⟩
    · rintro ⟨C,cu,tab⟩
      obtain_dep ⟨cD,sub⟩ := (power C).mp (ultra.admissible C cu)
      have arb := (trace cD).mp tab
      exact (Z.1.eq_of_same_members C A (fun x =>
        ⟨fun xc => (arb x).mpr ⟨sub x xc,xc⟩,fun xa => ((arb x).mp xa).2⟩)) ▸ cu
  have graph {f : M.Domain} (fD : M.mem f D) (ff : Fn0_d κ D f) : Rc_graph_d I D R t f f := by
    refine (rc_graph_native_l I src.1.2.1 ext ft ff ⟨f,fD⟩).mpr fun s x y sx => ?_
    have eq : s = x.val := ((read s x.val).mp sx).2
    subst s
    exact (image_entry_iff_l (Subtype.val : L.Domain → M.Domain) (fun _ _ h => Subtype.ext h)
      (smem_full_l I src tr) (KP.exists_pair kD) Z.1 x y ⟨f,fD⟩).symm
  have family : Rc_family_d I D R κ κ t F := by
    intro g
    constructor
    · intro gF
      obtain_dep ⟨gD,gg⟩ := (ult.representatives g).mp gF
      have sf := sc_function_domain_l (th.algebra_l I kp tr src) gD gg
      exact ⟨gg,g,(rf_fun_mem_l I Z.1 tr src κD).mpr sf,graph gD gg⟩
    · rintro ⟨gg,f,rf,fgg⟩
      obtain_dep ⟨fD,C,cD,ff⟩ := (rf_fun_mem_l I Z.1 tr src κD).mp rf
      have fv := ff.mono_target_l (tr C cD)
      have eq := Rc_graph_d.unique_l I Z.1 ft gg fv fgg (graph fD fv)
      exact (ult.representatives g).mpr ⟨eq.symm ▸ fD,gg⟩
  exact_pack ⟨t,ft,fun s x sx => by
      obtain ⟨sκ,rfl⟩ := (read s x).mp sx
      exact (src.2 s κ).mpr ⟨tr κ κD s sκ,κD,sκ⟩,
    fun x h => ⟨x,(read x x).mpr ⟨((src.2 x κ).mp h).2.2,rfl⟩⟩,
    sources,ultra,fibers,family,ult.model,ult.elementary,ult.rows⟩

/-- 种子给出真正的原后继证书，并在应用可迭代性之前交付可数商和恒等类。 -/
theorem co_seed_raw_successor_l {ω κ D c R P J p : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (count : M.CardinalLessOrEqual I D ω) (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (lim : M.IsLimitOrdinal κ) (bound : Id_bounded_d κ J)
    (th : Sc_theory_d I ω D R) (unif : Sc_uniform_d I ω D R κ)
    (power : FilterZF.Source_d D κ P)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (normal : Id_normal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (pp : M.mem p P) (pj : ¬ M.mem p J) :
    ∃ q U t o F π B S j d, M.mem p U ∧ M.CardinalLessOrEqual I B ω ∧ Il_pos_generic_d D R κ J q U ∧
      Il_rel_ultra_d I ω c D R κ U κ t P U o F π B S j ∧
      Il_succ_d I ω c D R κ J U o B S j ∧ Co_id_class_d κ P U j S d := by
  obtain_dep ⟨Q,U,pu,raw,ultra,norm,null⟩ :=
    co_seed_ideal_l Z hw dc tr src kD count κD pD jD power ideal normal pp pj
  obtain_dep ⟨f,fD,ff,_⟩ := il_const_member_l Z src tr kD κD κD κD
  obtain_dep ⟨F,o,π,B,S,rep,model⟩ := rp_family_model_l I Z ultra.base fD ff R
  obtain_dep ⟨j,map,rows⟩ := rs_constant_embedding_l Z hw tr src th unif κD power ultra rep model
  have los : Il_los_d Z ω κ D c R U o π B :=
    fun _ _ _ _ _ hc space ha he ha' hz =>
      rs_satisfies_l Z hw tr src th unif κD power ultra rep model space hc ha he ha' hz
  let ult : Il_ult_d Z ω κ D c R U o F π B S j := ⟨rep,model,map,rows,los⟩
  obtain_dep ⟨t,archive⟩ := co_raw_archive_l Z tr src κD kD th power ultra ult
  obtain_dep ⟨d,_,coord⟩ := co_ult_id_class_l Z hw tr src kD κD th lim power ultra norm null bound archive
  obtain_dep ⟨ι,ident,read⟩ := smap_identity_l I Z (X := B) (c := o) hw
  have bij : M.IsSetBijectionFromTo I ι B B := ⟨ident.1,fun x hx => ⟨x,hx,(read x x).mpr ⟨hx,rfl⟩⟩⟩
  have comp : It_comp_d j ι j := ⟨map.1.1.1.1,fun x y => ⟨
    fun xy => ⟨y,xy,(read y y).mpr ⟨map.1.1.output_mem_of_pairMember xy,rfl⟩⟩,
    fun ⟨z,xz,zy⟩ => ((read z y).mp zy).2 ▸ xz⟩⟩
  obtain ⟨g₀,gD⟩ := count
  obtain_dep ⟨inc,iF⟩ := ZF.exists_inclusionInjection Z I (fun v h => ((rep v).mp h).1)
  obtain_dep ⟨e,eF⟩ := ZF.exists_compositionInjection Z I iF gD
  obtain_dep ⟨a,ef,ret⟩ := ZF.injection_retract_l I Z eF (fun _ h => h) ((rep f).mpr ⟨fD,ff⟩)
  obtain_dep ⟨v,vf,vread⟩ := ZF.exists_compositionFunction Z I ef model.map.projection
  have onto : M.IsSetSurjectiveOnto I v ω B := by
    intro b bB
    obtain_dep ⟨r,rb⟩ := (model.map.range b).mp bB
    obtain_dep ⟨i,iw,ri⟩ := eF.1.2.2 r (model.map.projection.input_mem_of_pairMember rb)
    exact ⟨i,iw,(vread i b).mpr ⟨iw,r,ret r i ri,rb⟩⟩
  obtain_dep ⟨w,inj,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I (hw.isOrdinal kp) vf onto
  exact_pack ⟨Q,U,t,o,F,π,B,S,j,d,pu,⟨w,inj⟩,raw,archive,
    ⟨Q,κ,t,P,U,o,F,π,B,S,j,ι,raw,archive,model.code,bij,ident,comp⟩,coord⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_SeedSuccessor

section _merged_1_SeedCollapse
/-! # 实际后继的传递坍塌保留恒等坐标 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 已有的商恒等坐标经任意给定换码送入传递行，并在其中恰是旧临界点。 -/
private theorem co_seed_coordinates_l {ω κ D c R P H o B S j d a Y T k ν : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet D) (src : Smem_d I c D R) (κD : M.mem κ D)
    (oκ : M.IsOrdinal κ) (trY : M.TransitiveSet Y) (dst : Smem_d I a Y T)
    (raw : Smdl_d I o B S) (map : Smap_d I ω c o D B j)
    (bij : M.IsSetBijectionFromTo I ν B Y) (iso : Smap_d I ω o a B Y ν)
    (comp : It_comp_d j ν k) (coord : Co_id_class_d κ P H j S d) :
    Rd_entry_d d κ ν ∧ ∃ κ', Rd_entry_d κ κ' k ∧ M.mem κ κ' ∧ (∀ x, M.mem x κ → Rd_entry_d x x k) ∧
      ∀ A y, M.mem A P → Rd_entry_d A y k → (M.mem κ y ↔ M.mem A H) := by
  obtain_dep ⟨g,mg,cg⟩ := it_comp_elementary_l Z map iso
  have mk := It_comp_d.unique_l Z.1 cg comp ▸ mg
  obtain_dep ⟨β,_,κβ⟩ := map.1.1.2.2 κ κD
  have dβ := coord.above β κβ
  obtain_dep ⟨u,uY,du⟩ := bij.1.1.2.2 d (raw.2.2.2 d β dβ).1
  obtain_dep ⟨κ',_,βκ'⟩ := bij.1.1.2.2 β (map.1.1.output_mem_of_pairMember κβ)
  have κk := (comp.2 κ κ').mpr ⟨β,κβ,βκ'⟩
  have ord := mk.ordinal_l Z hw tr trY src dst κk oκ
  have rel {s t x y : M.Domain} (sx : Rd_entry_d s x ν) (ty : Rd_entry_d t y ν) :
      Rd_entry_d s t S ↔ M.mem x y :=
    (iso.relation_l I Z hw raw dst.1 sx ty).trans
      ⟨fun h => ((dst.2 x y).mp h).2.2,fun h => (dst.2 x y).mpr ⟨
        iso.1.1.output_mem_of_pairMember sx,iso.1.1.output_mem_of_pairMember ty,h⟩⟩
  have uκ' := (rel du βκ').mp dβ
  have below y : M.mem y u ↔ ∃ x, M.mem x κ ∧ Rd_entry_d x y k := by
    constructor
    · intro yu
      obtain_dep ⟨b,_,by₀⟩ := bij.2 y (trY u uY y yu)
      obtain_dep ⟨x,xκ,xb⟩ := (coord.below b).mp ((rel by₀ du).mpr yu)
      exact ⟨x,xκ,(comp.2 x y).mpr ⟨b,xb,by₀⟩⟩
    · rintro ⟨x,xκ,xy⟩
      obtain_dep ⟨b,xb,by₀⟩ := (comp.2 x y).mp xy
      exact (rel by₀ du).mp ((coord.below b).mpr ⟨x,xκ,xb⟩)
  have fix := (mem_embedding_fixed_l Z tr mk.1
    (fun _ _ _ _ xx yy => mk.member_l I Z hw src dst xx yy)
    (ord.mem uκ').transitive (fun y hy => ((below y).mp hy).imp fun _ h => h.2)).2
  have eq : u = κ := Z.1.eq_of_same_members u κ fun x => ⟨fun xu => by
    obtain_dep ⟨y,yκ,yx⟩ := (below x).mp xu
    exact (mk.1.2 y x x yx (fix x xu)) ▸ yκ,
    fun xκ => by
      obtain_dep ⟨y,_,xy⟩ := mk.1.1.2.2 x (tr κ κD x xκ)
      have yu := (below y).mpr ⟨x,xκ,xy⟩
      exact (mk.1.2 x y y xy (fix y yu)).symm ▸ yu⟩
  refine_pack ⟨eq ▸ du,κ',κk,eq ▸ uκ',fun x h => fix x (eq.symm ▸ h),?_⟩
  intro A y AP ay
  obtain_dep ⟨b,Ab,by₀⟩ := (comp.2 A y).mp ay
  have read := (rel du by₀).symm.trans (coord.reads A b AP Ab)
  exact eq ▸ read

/-- 给定的实际后继在传递目标中移动临界点、固定其前驱，并唯一确定原滤子。 -/
theorem co_succ_seed_l {ω κ D c R P H J a Y T k : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D) (lim : M.IsLimitOrdinal κ)
    (th : Sc_theory_d I ω D R) (power : FilterZF.Source_d D κ P) (bounded : Id_bounded_d κ J)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (normal : Id_normal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (trY : M.TransitiveSet Y) (dst : Smem_d I a Y T)
    (step : Il_succ_d I ω c D R κ J H a Y T k) :
    ∃ κ', Rd_entry_d κ κ' k ∧ M.mem κ κ' ∧ (∀ x, M.mem x κ → Rd_entry_d x x k) ∧
      M.MemberSubset H P ∧ ∀ A y, M.mem A P → Rd_entry_d A y k → (M.mem κ y ↔ M.mem A H) := by
  obtain_dep ⟨q,E,t,A,U,o,F,p,B,S,j,ν,raw,archive,_,bij,iso,comp⟩ := step
  obtain_dep ⟨ultra,norm,null⟩ := co_pos_generic_props_l Z tr src kD κD pD jD power ideal normal raw
  obtain_dep ⟨d,_,coord⟩ := co_ult_id_class_l Z hw tr src kD κD th lim power ultra norm null bounded archive
  obtain_dep ⟨_,_,_,_,_,_,_,model,map,_⟩ := archive
  obtain_dep ⟨_,κ',κk,lt,fix,reads⟩ := co_seed_coordinates_l Z hw tr src κD lim.1 trY dst model.code map bij iso comp coord
  exact_pack ⟨κ',κk,lt,fix,ultra.admissible,reads⟩

/-- 任意实际后继的末腿像，恰由原源函数的末像在旧临界点处求值得到。
    旧临界点由末腿固定时，求值只使用原源模型及复合后的原箭头。 -/
theorem co_succ_terminal_range_l {ω κ D c R P H J a Y T k b W V s r : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D) (lim : M.IsLimitOrdinal κ)
    (th : Sc_theory_d I ω D R) (unif : Sc_uniform_d I ω D R κ)
    (power : FilterZF.Source_d D κ P) (bounded : Id_bounded_d κ J)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (normal : Id_normal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (trY : M.TransitiveSet Y) (dst : Smem_d I a Y T)
    (step : Il_succ_d I ω c D R κ J H a Y T k)
    (trW : M.TransitiveSet W) (last : Smem_d I b W V) (tail : Smap_d I ω a b Y W s)
    (fixed : Rd_entry_d κ κ s) (total : It_comp_d k s r) :
    ∀ y, (∃ x, Rd_entry_d x y s) ↔ ∃ f F, Sfun_d D κ f ∧ Rd_entry_d f F r ∧ Rd_entry_d κ y F := by
  have km := (step.arrow_l Z).2
  obtain_dep ⟨q,E,t,A,U,o,G,π,B,S,j,ν,raw,archive,_,bij,iso,comp⟩ := step
  obtain_dep ⟨ultra,norm,null⟩ := co_pos_generic_props_l Z tr src kD κD pD jD power ideal normal raw
  obtain_dep ⟨d,td,coord⟩ := co_ult_id_class_l Z hw tr src kD κD th lim power ultra norm null bounded archive
  obtain_dep ⟨ft,bd,_,pool,hu,_,family,model,map,rows⟩ := archive
  obtain_dep ⟨dκ,κ',kκ',_,_,_⟩ :=
    co_seed_coordinates_l Z hw tr src κD lim.1 trY dst model.code map bij iso comp coord
  let K : (smdl_structure_l I (R := R) src.1.2.1).Domain := ⟨κ,κD⟩
  have ext := rf_ext_mem_l I Z.1 tr src
  have rf {f : M.Domain} : Rf_fun_d I D R κ f ↔ Sfun_d D κ f := rf_fun_mem_l I Z.1 tr src κD
  have value {f g z x} (ff : Rf_fun_d I D R κ f) (fg : Rc_graph_d I D R t f g)
      (gz : Rd_entry_d g z π) (zx : Rd_entry_d z x ν) :
      ∃ F, Rd_entry_d f F k ∧ Rd_entry_d κ x F := by
    obtain_dep ⟨v,vB,fv⟩ := map.1.1.2.2 f (ff.mem_l I)
    obtain_dep ⟨h,_,hc,hv⟩ := ((rows f v).mp fv).2
    obtain_dep ⟨F,fY,vF⟩ := iso.1.1.2.2 v vB
    exact ⟨F,(comp.2 f F).mpr ⟨v,fv,vF⟩,(rf_val_mem_l I Z.1 trY dst fY).mp
      (rc_application_l Z hw src.1 ext th K unif ft bd pool hu family model dst.1 iso
        ff fg hc td gz hv dκ zx vF)⟩
  have moved {f F x y} (fF : Rd_entry_d f F k) (xy : Rd_entry_d x y s) (κx : Rd_entry_d κ x F) :
      ∃ Q, Rd_entry_d f Q r ∧ Rd_entry_d κ y Q := by
    obtain_dep ⟨Q,_,FQ⟩ := tail.1.1.2.2 F (km.1.1.output_mem_of_pairMember fF)
    exact ⟨Q,(total.2 f Q).mpr ⟨F,fF,FQ⟩,(tail.entry_l Z hw trY trW dst last fixed xy FQ).mp κx⟩
  intro y
  constructor
  · rintro ⟨x,xy⟩
    obtain_dep ⟨z,zB,zx⟩ := bij.2 x (tail.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨g,gz⟩ := (model.map.range z).mp zB
    obtain_dep ⟨_,f,ff,fg⟩ := (family g).mp (model.map.projection.input_mem_of_pairMember gz)
    obtain_dep ⟨F,fF,κx⟩ := value ff fg gz zx
    obtain_dep ⟨Q,fQ,κy⟩ := moved fF xy κx
    exact ⟨f,Q,rf.mp ff,fQ,κy⟩
  · rintro ⟨f,Q,sf,fQ,κy⟩
    have ff := rf.mpr sf
    let u : (smdl_structure_l I (R := R) src.1.2.1).Domain := ⟨f,ff.mem_l I⟩
    obtain_dep ⟨C,fc⟩ := (rf_fun_native_l I src.1.2.1 kD.1 K u).mp ff
    obtain_dep ⟨g,fg,eval⟩ := smdl_function_l Z src.1.2.1 kD.1 K C u fc ft bd
    have graph := (rc_graph_native_l I src.1.2.1 kD.1 ft fg u).mpr eval
    have gG := (family g).mpr ⟨fg,f,ff,graph⟩
    obtain_dep ⟨z,zB,gz⟩ := model.map.projection.2.2 g gG
    obtain_dep ⟨x,xY,zx⟩ := iso.1.1.2.2 z zB
    obtain_dep ⟨F,fF,κx⟩ := value ff graph gz zx
    obtain_dep ⟨y',_,xy'⟩ := tail.1.1.2.2 x xY
    obtain_dep ⟨Q',fQ',κy'⟩ := moved fF xy' κx
    obtain_dep ⟨r₀,rm,comp₀⟩ := it_comp_elementary_l Z km tail
    have rm := It_comp_d.unique_l Z.1 comp₀ total ▸ rm
    have eq := rm.1.1.1.2 f Q' Q fQ' fQ
    obtain_dep ⟨_,C',cD,funf⟩ := sf
    obtain_dep ⟨w,_,cw⟩ := rm.1.1.2.2 C' cD
    obtain_dep ⟨v,_,κ'v⟩ := tail.1.1.2.2 κ' (km.1.1.output_mem_of_pairMember kκ')
    have funQ := (rm.function_l Z hw tr trW src last ((total.2 κ v).mpr ⟨κ',kκ',κ'v⟩) cw fQ).mp funf
    have same := (fn0_function_l kp funQ).1.2 κ y' y (eq ▸ κy') κy
    exact ⟨x,same ▸ xy'⟩

/-- 已证良基的原后继坍塌到实际传递模型，坍塌保持原滤子和完整历史证书。 -/
theorem co_seed_collapse_l {ω κ D c R P U J q t o F π B S j d : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet D) (src : Smem_d I c D R) (κD : M.mem κ D)
    (oκ : M.IsOrdinal κ) (count : M.CardinalLessOrEqual I B ω)
    (raw : Il_pos_generic_d D R κ J q U) (archive : Il_rel_ultra_d I ω c D R κ U κ t P U o F π B S j)
    (coord : Co_id_class_d κ P U j S d) (wf : Wf_rel_d B S) :
    ∃ Y a T k κ', M.TransitiveSet Y ∧ Smem_d I a Y T ∧ M.CardinalLessOrEqual I Y ω ∧
      Smap_d I ω c a D Y k ∧ Il_succ_d I ω c D R κ J U a Y T k ∧
      Rd_entry_d κ κ' k ∧ M.mem κ κ' ∧ (∀ x, M.mem x κ → Rd_entry_d x x k) ∧
      ∀ A y, M.mem A P → Rd_entry_d A y k → (M.mem κ y ↔ M.mem A U) := by
  have proof := archive
  obtain_dep ⟨_,_,_,_,_,_,_,model,map,_⟩ := proof
  have ext := rf_ext_mem_l I Z.1 tr src
  have wext : Wc_ext_d B S := map.extensional_l Z hw src.1 model.code ext
  obtain_dep ⟨Y,h,e,a,T,trY,_,bij,dst,he,inv,_,_⟩ := wc_smaps_l Z hw model.code wf wext
  obtain_dep ⟨k,mk,comp⟩ := it_comp_elementary_l Z map he
  obtain_dep ⟨_,κ',κk,lt,fixed,read⟩ := co_seed_coordinates_l Z hw tr src κD oκ trY dst model.code map bij he comp coord
  have countY : M.CardinalLessOrEqual I Y ω := by
    obtain_dep ⟨i,injt⟩ := count
    exact ZF.exists_compositionInjection Z I inv.1 injt
  have step : Il_succ_d I ω c D R κ J U a Y T k :=
    ⟨q,κ,t,P,U,o,F,π,B,S,j,h,raw,archive,dst.1,bij,he,comp⟩
  exact_pack ⟨Y,a,T,k,κ',trY,dst,countY,mk,step,κk,lt,fixed,read⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_SeedCollapse
