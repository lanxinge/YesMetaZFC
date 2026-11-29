import YesMetaZFC.SetTheory.Pmax.Condition.SeedSuccessor
import YesMetaZFC.Model.SetTheory.Relations.Collapse
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 实际后继的传递坍塌保留恒等坐标 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 已有的商恒等坐标经任意给定换码送入传递行，并在其中恰是旧临界点。 -/
private theorem co_seed_coordinates_l {ω κ D c R P H o B S j d a Y T k ν : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet D) (src : Smem_d I c D R) (κD : M.mem κ D)
    (oκ : M.IsOrdinal κ) (trY : M.TransitiveSet Y) (dst : Smem_d I a Y T)
    (raw : Smdl_d I o B S) (map : Smap_d I ω c o D B j)
    (bij : M.IsSetBijectionFromTo I ν B Y) (iso : Smap_d I ω o a B Y ν)
    (comp : It_comp_d j ν k) (coord : Co_id_class_d κ P H j S d) :
    Rd_entry_d d κ ν ∧ ∃ κ', Rd_entry_d κ κ' k ∧ M.mem κ κ' ∧ (∀ x, M.mem x κ → Rd_entry_d x x k) ∧
      ∀ A y, M.mem A P → Rd_entry_d A y k → (M.mem κ y ↔ M.mem A H) := by
  obtain ⟨g,mg,cg⟩ := it_comp_elementary_l Z map iso
  have mk := It_comp_d.unique_l Z.1 cg comp ▸ mg
  obtain ⟨β,_,κβ⟩ := map.1.1.2.2 κ κD
  have dβ := coord.above β κβ
  obtain ⟨u,uY,du⟩ := bij.1.1.2.2 d (raw.2.2.2 d β dβ).1
  obtain ⟨κ',_,βκ'⟩ := bij.1.1.2.2 β (map.1.1.output_mem_of_pairMember κβ)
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
      obtain ⟨b,_,by₀⟩ := bij.2 y (trY u uY y yu)
      obtain ⟨x,xκ,xb⟩ := (coord.below b).mp ((rel by₀ du).mpr yu)
      exact ⟨x,xκ,(comp.2 x y).mpr ⟨b,xb,by₀⟩⟩
    · rintro ⟨x,xκ,xy⟩
      obtain ⟨b,xb,by₀⟩ := (comp.2 x y).mp xy
      exact (rel by₀ du).mp ((coord.below b).mpr ⟨x,xκ,xb⟩)
  have fix := (mem_embedding_fixed_l Z tr mk.1
    (fun _ _ _ _ xx yy => mk.member_l I Z hw src dst xx yy)
    (ord.mem uκ').transitive (fun y hy => ((below y).mp hy).imp fun _ h => h.2)).2
  have eq : u = κ := Z.1.eq_of_same_members u κ fun x => ⟨fun xu => by
    obtain ⟨y,yκ,yx⟩ := (below x).mp xu
    exact (mk.1.2 y x x yx (fix x xu)) ▸ yκ,
    fun xκ => by
      obtain ⟨y,_,xy⟩ := mk.1.1.2.2 x (tr κ κD x xκ)
      have yu := (below y).mpr ⟨x,xκ,xy⟩
      exact (mk.1.2 x y y xy (fix y yu)).symm ▸ yu⟩
  refine ⟨eq ▸ du,κ',κk,eq ▸ uκ',fun x h => fix x (eq.symm ▸ h),?_⟩
  intro A y AP ay
  obtain ⟨b,Ab,by₀⟩ := (comp.2 A y).mp ay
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
  obtain ⟨q,E,t,A,U,o,F,p,B,S,j,ν,raw,archive,_,bij,iso,comp⟩ := step
  obtain ⟨ultra,norm,null⟩ := co_pos_generic_props_l Z tr src kD κD pD jD power ideal normal raw
  obtain ⟨d,_,coord⟩ := co_ult_id_class_l Z hw tr src kD κD th lim power ultra norm null bounded archive
  obtain ⟨_,_,_,_,_,_,_,model,map,_⟩ := archive
  obtain ⟨_,κ',κk,lt,fix,reads⟩ := co_seed_coordinates_l Z hw tr src κD lim.1 trY dst model.code map bij iso comp coord
  exact ⟨κ',κk,lt,fix,ultra.admissible,reads⟩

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
  obtain ⟨q,E,t,A,U,o,G,π,B,S,j,ν,raw,archive,_,bij,iso,comp⟩ := step
  obtain ⟨ultra,norm,null⟩ := co_pos_generic_props_l Z tr src kD κD pD jD power ideal normal raw
  obtain ⟨d,td,coord⟩ := co_ult_id_class_l Z hw tr src kD κD th lim power ultra norm null bounded archive
  obtain ⟨ft,bd,_,pool,hu,_,family,model,map,rows⟩ := archive
  obtain ⟨dκ,κ',kκ',_,_,_⟩ :=
    co_seed_coordinates_l Z hw tr src κD lim.1 trY dst model.code map bij iso comp coord
  let K : (smdl_structure_l I (R := R) src.1.2.1).Domain := ⟨κ,κD⟩
  have ext := rf_ext_mem_l I Z.1 tr src
  have rf {f : M.Domain} : Rf_fun_d I D R κ f ↔ Sfun_d D κ f := rf_fun_mem_l I Z.1 tr src κD
  have value {f g z x} (ff : Rf_fun_d I D R κ f) (fg : Rc_graph_d I D R t f g)
      (gz : Rd_entry_d g z π) (zx : Rd_entry_d z x ν) :
      ∃ F, Rd_entry_d f F k ∧ Rd_entry_d κ x F := by
    obtain ⟨v,vB,fv⟩ := map.1.1.2.2 f (ff.mem_l I)
    obtain ⟨h,_,hc,hv⟩ := ((rows f v).mp fv).2
    obtain ⟨F,fY,vF⟩ := iso.1.1.2.2 v vB
    exact ⟨F,(comp.2 f F).mpr ⟨v,fv,vF⟩,(rf_val_mem_l I Z.1 trY dst fY).mp
      (rc_application_l Z hw src.1 ext th K unif ft bd pool hu family model dst.1 iso
        ff fg hc td gz hv dκ zx vF)⟩
  have moved {f F x y} (fF : Rd_entry_d f F k) (xy : Rd_entry_d x y s) (κx : Rd_entry_d κ x F) :
      ∃ Q, Rd_entry_d f Q r ∧ Rd_entry_d κ y Q := by
    obtain ⟨Q,_,FQ⟩ := tail.1.1.2.2 F (km.1.1.output_mem_of_pairMember fF)
    exact ⟨Q,(total.2 f Q).mpr ⟨F,fF,FQ⟩,(tail.entry_l Z hw trY trW dst last fixed xy FQ).mp κx⟩
  intro y
  constructor
  · rintro ⟨x,xy⟩
    obtain ⟨z,zB,zx⟩ := bij.2 x (tail.1.1.input_mem_of_pairMember xy)
    obtain ⟨g,gz⟩ := (model.map.range z).mp zB
    obtain ⟨_,f,ff,fg⟩ := (family g).mp (model.map.projection.input_mem_of_pairMember gz)
    obtain ⟨F,fF,κx⟩ := value ff fg gz zx
    obtain ⟨Q,fQ,κy⟩ := moved fF xy κx
    exact ⟨f,Q,rf.mp ff,fQ,κy⟩
  · rintro ⟨f,Q,sf,fQ,κy⟩
    have ff := rf.mpr sf
    let u : (smdl_structure_l I (R := R) src.1.2.1).Domain := ⟨f,ff.mem_l I⟩
    obtain ⟨C,fc⟩ := (rf_fun_native_l I src.1.2.1 kD.1 K u).mp ff
    obtain ⟨g,fg,eval⟩ := smdl_function_l Z src.1.2.1 kD.1 K C u fc ft bd
    have graph := (rc_graph_native_l I src.1.2.1 kD.1 ft fg u).mpr eval
    have gG := (family g).mpr ⟨fg,f,ff,graph⟩
    obtain ⟨z,zB,gz⟩ := model.map.projection.2.2 g gG
    obtain ⟨x,xY,zx⟩ := iso.1.1.2.2 z zB
    obtain ⟨F,fF,κx⟩ := value ff graph gz zx
    obtain ⟨y',_,xy'⟩ := tail.1.1.2.2 x xY
    obtain ⟨Q',fQ',κy'⟩ := moved fF xy' κx
    obtain ⟨r₀,rm,comp₀⟩ := it_comp_elementary_l Z km tail
    have rm := It_comp_d.unique_l Z.1 comp₀ total ▸ rm
    have eq := rm.1.1.1.2 f Q' Q fQ' fQ
    obtain ⟨_,C',cD,funf⟩ := sf
    obtain ⟨w,_,cw⟩ := rm.1.1.2.2 C' cD
    obtain ⟨v,_,κ'v⟩ := tail.1.1.2.2 κ' (km.1.1.output_mem_of_pairMember kκ')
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
  obtain ⟨_,_,_,_,_,_,_,model,map,_⟩ := proof
  have ext := rf_ext_mem_l I Z.1 tr src
  have wext : Wc_ext_d B S := map.extensional_l Z hw src.1 model.code ext
  obtain ⟨Y,h,e,a,T,trY,_,bij,dst,he,inv,_,_⟩ := wc_smaps_l Z hw model.code wf wext
  obtain ⟨k,mk,comp⟩ := it_comp_elementary_l Z map he
  obtain ⟨_,κ',κk,lt,fixed,read⟩ := co_seed_coordinates_l Z hw tr src κD oκ trY dst model.code map bij he comp coord
  have countY : M.CardinalLessOrEqual I Y ω := by
    obtain ⟨i,injt⟩ := count
    exact ZF.exists_compositionInjection Z I inv.1 injt
  have step : Il_succ_d I ω c D R κ J U a Y T k :=
    ⟨q,κ,t,P,U,o,F,π,B,S,j,h,raw,archive,dst.1,bij,he,comp⟩
  exact ⟨Y,a,T,k,κ',trY,dst,countY,mk,step,κk,lt,fixed,read⟩

end YesMetaZFC.SetTheory.Pmax
