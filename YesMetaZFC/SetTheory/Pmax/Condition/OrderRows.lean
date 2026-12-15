import YesMetaZFC.SetTheory.Pmax.Condition.OrderRangeRecursion

/-! # 在加强模型内同时收集原传递行与原末腿 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 表中每个 Kuratowski 对的两坐标都属于表的二重并。 -/
theorem co_pair_bound_l (K : M.Models KP) {E U} (close : Rd_closed_d E) (uE : M.mem U E) :
    ∃ V, M.mem V E ∧ ∀ p x y, M.mem p U → KPair_d M p x y → M.mem x V ∧ M.mem y V := by
  letₛ V := ⟪⋃ (⋃ U as D)⟫
  have dE := close .union U U U uE uE uE D hD
  refine ⟨V,close .union D D D dE dE dE V hV,fun p x y pu pair => ?_⟩
  have part q (hq : q = x ∨ q = y) : M.mem q V := by
    obtain_dep ⟨s,sp,qs⟩ := (kpair_union_l M pair q).mpr hq
    exact (hV q).mpr ⟨s,(hD s).mpr ⟨p,pu,sp⟩,qs⟩
  exact ⟨part x (.inl rfl),part y (.inr rfl)⟩

variable (K : M.Models KP) in
private set_predicate Co_trace_row0_d / co_trace_row0_m (W A i C B Y V d h f) in M using K, K.1 :=
  ⟪C ⊆ W ∧ (∀ y ∈ W, y ∈ C ↔ rd_entry0_sat_l(i,y,A)) ∧
    rd_graph_sat_l[.mem] (C,C,C,B) ∧ wc_iso_sat_l(C,B,Y,h) ∧ Co_member0_d(d,Y,V) ∧
    fn0_sat_l(Y,C,f) ∧ ∀ y ∈ Y, ∀ x ∈ C, rd_entry0_sat_l(x,y,h) ↔ rd_entry0_sat_l(y,x,f)⟫

private theoremₛ co_trace_row0_delta_l {n} (W A i C B Y V d h f : Term n) :
    (co_trace_row0_m W A i C B Y V d h f).IsDelta0 := by
  refine .conj (.atom ..) (.conj (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))) ?_)
  refine .conj (rd_graph_delta_l .mem ..) (.conj (wc_iso_delta_l ..) (.conj (co_member0_delta_l ..) ?_))
  exact .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

variable (K : M.Models KP) in
private set_predicate Co_trace_box0_d / co_trace_box0_m (W A i t p) in M using K, K.1 :=
  ⟪p ∈ t ∧ ∃ C ∈ t, ∃ B ∈ t, ∃ Y ∈ t, ∃ V ∈ t, ∃ d ∈ t, ∃ h ∈ t, ∃ f ∈ t,
    kpair0_sat_l(p,d,f) ∧ Co_trace_row0_d(W,A,i,C,B,Y,V,d,h,f)⟫

private theoremₛ co_trace_box0_delta_l {n} (W A i t p : Term n) :
    (co_trace_box0_m W A i t p).IsDelta0 := by
  refine .conj (.mem ..) (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  exact .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (co_trace_row0_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

include Z in
/-- 一个索引的两个坍塌检查给出同一个实际模型码和同一个正向末腿。 -/
private theoremₛ co_trace_row0_unique_l {W A i C B Y V d h f C' B' Y' V' d' h' f' : M.Domain}
    (row : Co_trace_row0_d W A i C B Y V d h f) (other : Co_trace_row0_d W A i C' B' Y' V' d' h' f') :
    d = d' ∧ f = f' := by
  obtain_dep ⟨cs,cut,rel,iso,model,fn,inv⟩ := row
  obtain_dep ⟨ds,cut',rel',iso',model',fn',inv'⟩ := other
  have eq : C = C' := Z.1.eq_of_same_members C C' fun x =>
    ⟨fun xc => (cut' x (cs x xc)).mpr ((cut x (cs x xc)).mp xc),
     fun xd => (cut x (ds x xd)).mpr ((cut' x (ds x xd)).mp xd)⟩
  subst C'
  have eqB := rd_fun_unique_l Z.1 rel rel'
  subst B'
  have eqY := iso.unique_l Z iso'
  subst Y'
  have eqH := iso.graph_unique_l Z iso'
  subst h'
  refine ⟨(smem_unique_l I Z.1 ((co_member0_iff_l kp).mp model).2 ((co_member0_iff_l kp).mp model').2).1,?_⟩
  apply fn.ext_l Z.1 fn'
  intro y yY
  obtain_dep ⟨x,xC,yx⟩ := fn.2.1 y yY
  exact ⟨x,yx,by balance [Iff.mp, inv', Iff.mpr, inv]⟩

/-- 逐项已有的原函数值可用有界判据收集成同一个实际函数图。 -/
theoremₛ co_bounded_table_inside_l {c E R D F}
    (tr : M.TransitiveSet E) (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (dE : M.mem D E) (fn : M.IsSetFunction I F) (dom : M.IsDomainOf I D F)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (params : ∀ i, M.mem (ρ.bound i) E)
    (read : ∀ x y, M.mem x D → (φ.toBinarySchema.denote ρ x y ↔ Rd_entry_d x y F))
    (inside : ∀ x y, M.mem x D → Rd_entry_d x y F → M.mem y E) :
    M.mem F E := by
  obtain_dep ⟨U,uE,coll⟩ := il_delta_collect_l Z src tr k φ ρ params dE (fun x xd => by
    obtain_dep ⟨y,xy⟩ := (dom x).mp xd
    exact ⟨y,inside x y xd xy,(read x y xd).mpr xy⟩)
  obtain_dep ⟨B,bE,rel,graph⟩ := co_bounded_graph_inside_l Z tr src k dE uE φ ρ params
  have eq : B = F := by
    apply rel.eq_of_pairMember_iff Z.1 fn.1
    intro x y
    refine (graph x y).trans ⟨fun h => (read x y h.1).mp h.2.2,fun xy => ?_⟩
    have xd := (dom x).mpr ⟨y,xy⟩
    obtain_dep ⟨v,vu,h⟩ := coll x xd
    exact ⟨xd,(fn.2 x v y ((read x v xd).mp h) xy) ▸ vu,(read x y xd).mpr xy⟩
  exact eq ▸ bE

/-- 逐行坍塌证书可以在同一加强模型里有界收集。
    结果以 `(i,(d,f))` 记录原模型码 d 与该行到末模型的原箭头 f。 -/
theoremₛ co_strength_joint_rows_l {ω α T N G l b W S A c E R}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T N G) (hα : M.SuccessorOf α l)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (stage : ∀ i, M.mem i α → ∃ d Y V, Rd_entry_d i d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y V)
    (lb : Rd_entry_d l b N) (last : Smem_d I b W S)
    (trE : M.TransitiveSet E) (src k)
    (core : (smdl_structure_l I (R := R) src.1.2.1).Models Co_zf_core_d)
    (aE : M.mem α E) (wE : M.mem W E) (AE : M.mem A E)
    (read : ∀ i y, Rd_entry_d i y A ↔ M.mem i α ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f) :
    ∃ J, M.mem J E ∧ M.IsSetFunction I J ∧ M.IsDomainOf I α J ∧
      ∀ i d f, (∃ p, Rd_entry_d i p J ∧ KPair_d M p d f) ↔
        M.mem i α ∧ Rd_entry_d i d N ∧ It_map_d G i l f := by
  have close := il_kp_rudimentary_l Z src trE k
  have make i (iα : M.mem i α) :
      ∃ t p d f, M.mem t E ∧ Co_trace_box0_d W A i t p ∧
        Rd_entry_d i d N ∧ It_map_d G i l f ∧ KPair_d M p d f := by
    obtain_dep ⟨d,Y,V,id,trY,sm⟩ := stage i iα
    obtain_dep ⟨f,hf⟩ := diag.map_l Z (co_stage_last_l Z.1 diag.order hα linear iα)
    have tail := diag.elementary i l f d Y V b W S hf id lb sm.1 last.1
    obtain_dep ⟨C,cE,rows,range⟩ := co_stage_range_l Z diag hf
      (fun xy => tail.1.1.output_mem_of_pairMember xy) trE src k (trE α aE i iα) wE AE read
    obtain_dep ⟨yE,fE,B,h,bE,hE,rel,iso,inv⟩ :=
      co_strength_range_collapse_l Z hw trY sm last tail trE src k (Co_zf_core_d.separates_l core) cE range
    have memRel : Rd_fun_d .mem Y Y Y V := by
      intro p
      constructor
      · intro pv
        obtain_dep ⟨x,y,hp⟩ := sm.1.2.2.1 p pv
        obtain_dep ⟨xY,yY,xy⟩ := (sm.2 x y).mp ⟨p,hp,pv⟩
        exact_pack ⟨x,y,xY,yY,xy,hp⟩
      · rintro ⟨x,y,xY,yY,xy,hp⟩
        obtain_dep ⟨q,hq,qv⟩ := (sm.2 x y).mpr ⟨xY,yY,xy⟩
        exact kpair_unique_l M Z.1 hq hp ▸ qv
    have vE := close .mem Y Y Y yE yE yE V memRel
    have dE := close .opair Y V Y yE vE yE d (rd_opair_value_l Z.1 sm.1.1)
    obtain_dep ⟨p,pack⟩ := (I).total d f
    have pE := close .opair d f d dE fE dE p (rd_opair_value_l Z.1 pack)
    have ff : M.IsSetFunctionFromTo I f Y C :=
      ⟨tail.1.1.1,tail.1.1.2.1,fun x xY => by
        obtain_dep ⟨y,_,xy⟩ := tail.1.1.2.2 x xY
        exact ⟨y,(range y).mpr ⟨x,xy⟩,xy⟩⟩
    have cert : Co_trace_row0_d W A i C B Y V d h f :=
      ⟨fun y hy => ((rows y).mp hy).1,fun y yW => (rows y).trans (and_iff_right yW),rel,iso,
        (co_member0_iff_l kp).mpr ⟨trY,sm⟩,fn0_of_function_l kp ff,fun y _ x _ => inv y x⟩
    let u : Fin 8 → {x // M.mem x E} := fun j =>
      [⟨C,cE⟩,⟨B,bE⟩,⟨Y,yE⟩,⟨V,vE⟩,⟨d,dE⟩,⟨h,hE⟩,⟨f,fE⟩,⟨p,pE⟩].get j
    obtain_dep ⟨t,tE,box⟩ := co_finite_inside_l trE src k u
    exact_pack ⟨t,p,d,f,tE,⟨(box 7).2,C,(box 0).2,B,(box 1).2,Y,(box 2).2,V,(box 3).2,
      d,(box 4).2,h,(box 5).2,f,(box 6).2,pack,cert⟩,id,hf,pack⟩
  let ψ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.existsMem .newest (co_trace_box0_m (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (co_trace_box0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases W (fun _ => A),fun _ => A⟩
  have spec i t : ψ.toBinarySchema.denote η i t ↔ ∃ p, M.mem p t ∧ Co_trace_box0_d W A i t p := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,co_trace_box0_sat_l kp]
    rfl
  obtain_dep ⟨D,dE,collect⟩ := il_delta_collect_l Z src trE k ψ η
    (Fin.cases wE (Fin.cases AE (fun n => Fin.elim0 n))) aE (fun i iα => by
      obtain_dep ⟨t,p,_,_,tE,tst,_,_,_⟩ := make i iα
      exact ⟨t,tE,(spec i t).mpr ⟨p,tst.1,tst⟩⟩)
  -- 有界收集得到证书族 D，所有实际记录 p 均落在其并集中。
  letₛ U := ⟪⋃D⟫
  have uE := close .union D D D dE dE dE U hU
  let δ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (co_trace_box0_m (.bound 4) (.bound 5) (.bound 2) .newest (.bound 1))
    delta0 := deltaₛ .existsMem _ (co_trace_box0_delta_l ..) }
  let ρ := η.push D
  obtain_dep ⟨J,jE,rel,graph⟩ := co_bounded_graph_inside_l Z trE src k aE uE δ ρ
    (Fin.cases dE (Fin.cases wE (Fin.cases AE (fun n => Fin.elim0 n))))
  have tab i p : Rd_entry_d i p J ↔ M.mem i α ∧ M.mem p U ∧ ∃ t, M.mem t D ∧ Co_trace_box0_d W A i t p := by
    refine (graph i p).trans (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,co_trace_box0_sat_l kp]
    rfl
  have pick i (iα : M.mem i α) : ∃ p, Rd_entry_d i p J := by
    obtain_dep ⟨t,ht,ok⟩ := collect i iα
    obtain_dep ⟨p,pt,test⟩ := (spec i t).mp ok
    exact ⟨p,(tab i p).mpr ⟨iα,(hU p).mpr ⟨t,ht,pt⟩,t,ht,test⟩⟩
  -- 由坍塌的唯一性，收集到的证书与原图给出同一模型码和同一末腿。
  have decode {i p} (ip : Rd_entry_d i p J) :
      M.mem i α ∧ ∃ d f, KPair_d M p d f ∧ Rd_entry_d i d N ∧ It_map_d G i l f := by
    obtain_dep ⟨iα,_,_,_,test⟩ := (tab i p).mp ip
    obtain_dep ⟨t',p',d',f',_,fresh,di,fi,pack⟩ := make i iα
    obtain_dep ⟨_,C,_,B,_,Y,_,V,_,d,_,h,_,f,_,pc,cert⟩ := test
    obtain_dep ⟨_,C',_,B',_,Y',_,V',_,d₀,_,h',_,f₀,_,pc',cert'⟩ := fresh
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc' pack
    obtain ⟨rfl,rfl⟩ := co_trace_row0_unique_l Z cert cert'
    exact ⟨iα,d,f,pc,di,fi⟩
  refine ⟨J,jE,⟨rel,?_⟩,fun i => ⟨pick i,fun ⟨_,ip⟩ => (decode ip).1⟩,fun i d f => ⟨?_,?_⟩⟩
  · intro i p q ip iq
    obtain_dep ⟨_,d,f,pp,id,fi⟩ := decode ip
    obtain_dep ⟨_,d',f',qq,id',fi'⟩ := decode iq
    exact kpair_unique_l M Z.1 pp
      ((diag.model_function.2 i d' d id' id) ▸ (diag.map_unique_l Z fi' fi) ▸ qq)
  · rintro ⟨p,ip,pack⟩
    obtain_dep ⟨iα,_,_,pc,di,fi⟩ := decode ip
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pack
    exact ⟨iα,di,fi⟩
  · rintro ⟨iα,id,fi⟩
    obtain_dep ⟨p,ip⟩ := pick i iα
    obtain_dep ⟨_,d',f',pack,id',fi'⟩ := decode ip
    exact ⟨p,ip,(diag.model_function.2 i d' d id' id) ▸ (diag.map_unique_l Z fi' fi) ▸ pack⟩

/-- 原过渡箭头由同一末模型内的两条末腿唯一确定。 -/
theoremₛ co_strength_edge_factor_l {ω α T N G i j l a X U d Y V b W S g f h}
    (diag)
    (ig : It_map_d G i j g) (if₀ : It_map_d G i l f) (jh : It_map_d G j l h)
    (ia : Rd_entry_d i a N) (jd : Rd_entry_d j d N) (lb)
    (old : Smdl_d I a X U) (new : Smdl_d I d Y V) (last : Smdl_d I b W S) :
    ∀ x y, Rd_entry_d x y g ↔ ∃ z, M.mem z W ∧ Rd_entry_d x z f ∧ Rd_entry_d y z h := by
  have gm := diag.elementary i j g a X U d Y V ig ia jd old new
  have fm := diag.elementary i l f a X U b W S if₀ ia lb old last
  have hm := diag.elementary j l h d Y V b W S jh jd lb new last
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨z,zW,yz⟩ := hm.1.1.2.2 y (gm.1.1.output_mem_of_pairMember xy)
    exact ⟨z,zW,diag.comp i j l g h f ig jh if₀ x y z xy yz,yz⟩
  · rintro ⟨z,_,xz,yz⟩
    obtain_dep ⟨v,vY,xv⟩ := gm.1.1.2.2 x (fm.1.1.input_mem_of_pairMember xz)
    obtain_dep ⟨w,_,vw⟩ := hm.1.1.2.2 v vY
    have eq := fm.1.1.1.2 x w z (diag.comp i j l g h f ig jh if₀ x v w xv vw) xz
    exact (hm.1.2 v y z (eq ▸ vw) yz) ▸ xv

/-- 同一个末像中的相等关系精确确定任意一条原过渡图。
    只用已收集的末腿表，即可在加强模型中恢复该图。 -/
theoremₛ co_strength_edge_inside_l {ω α T N G l b W S J c E R}
    (diag hα linear lb) (last : Smdl_d I b W S)
    (trE src k wE) (jE : M.mem J E)
    (read : ∀ i d f, (∃ p, Rd_entry_d i p J ∧ KPair_d M p d f) ↔
      M.mem i α ∧ Rd_entry_d i d N ∧ It_map_d G i l f) :
    ∀ i j g, It_map_d G i j g → M.mem g E := by
  have owned {i d f} (iα : M.mem i α) (id : Rd_entry_d i d N) (hf : It_map_d G i l f) :
      M.mem d E ∧ M.mem f E := by
    obtain_dep ⟨p,ip,pack⟩ := (read i d f).mpr ⟨iα,id,hf⟩
    balance [pack.mem_l, (rd_entry_transitive_l trE jE ip).2]
  intro i j g ig
  obtain ⟨iα,jα⟩ := diag.order.bound i j (diag.map_bound_l Z ig)
  obtain_dep ⟨a,X,U,ia,old⟩ := diag.model_l Z iα
  obtain_dep ⟨d,Y,V,jd,new⟩ := diag.model_l Z jα
  obtain ⟨f,if₀⟩ := diag.map_l Z (co_stage_last_l Z.1 diag.order hα linear iα)
  obtain_dep ⟨h,jh⟩ := diag.map_l Z (co_stage_last_l Z.1 diag.order hα linear jα)
  have gm := diag.elementary i j g a X U d Y V ig ia jd old new
  obtain_dep ⟨aE,fE⟩ := owned iα ia if₀
  obtain_dep ⟨dE,hE⟩ := owned jα jd jh
  have xE := (old.1.mem_l M trE aE).1
  have yE := (new.1.mem_l M trE dE).1
  -- 末腿在 W 中相遇便刻画过渡图。其值属于 Y，故由 E 的传递性直接得到内部性。
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 5)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨fun i => [W,f,h].get i,fun _ => f⟩
  refine co_bounded_table_inside_l Z trE src k xE gm.1.1.1 gm.1.1.2.1 φ ρ
    (Fin.cases wE (Fin.cases fE (Fin.cases hE (fun i => Fin.elim0 i)))) ?_
    (fun _ y _ xy => trE Y yE y (gm.1.1.output_mem_of_pairMember xy))
  intro x y _
  apply Iff.trans _ (co_strength_edge_factor_l Z diag ig if₀ jh ia jd lb old new last x y).symm
  simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
  rfl

/-- 从联合表分离出实际模型表，所得集合精确等于原图中的模型表。 -/
theoremₛ co_strength_model_table_inside_l {ω α T N G l J c E R}
    (diag hα linear trE src k aE jE read) : M.mem N E := by
  have close := il_kp_rudimentary_l Z src trE k
  obtain_dep ⟨U,ran⟩ := rd_fun_exists_l kp .range J J J
  have uE := close .range J J J jE jE jE U ran
  obtain_dep ⟨B,bE,coord⟩ := co_pair_bound_l kp close uE
  -- 从 J 的值取第一坐标，只有见证 p、f 需要额外的有界量词。
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 4)
      (.conj (kpair0_m (.bound 1) (.bound 2) .newest) (rd_entry0_m (.bound 3) (.bound 1) (.bound 6))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))) }
  let ρ : Env M 3 := ⟨fun n => [U,B,J].get n,fun _ => J⟩
  have pack {i d} (iα : M.mem i α) (id : Rd_entry_d i d N) :
      ∃ p, M.mem p U ∧ ∃ f, M.mem f B ∧ KPair_d M p d f ∧ Rd_entry_d i p J := by
    obtain_dep ⟨f,hf⟩ := diag.map_l Z (co_stage_last_l Z.1 diag.order hα linear iα)
    obtain_dep ⟨p,ip,pf⟩ := (read i d f).mpr ⟨iα,id,hf⟩
    have pu := (ran p).mpr ⟨i,ip⟩
    exact ⟨p,pu,f,(coord p d f pu pf).2,pf,ip⟩
  refine co_bounded_table_inside_l Z trE src k aE diag.model_function diag.model_domain φ ρ
    (Fin.cases uE (Fin.cases bE (Fin.cases jE (fun i => Fin.elim0 i)))) ?_ ?_
  · intro i d iα
    have sat : φ.toBinarySchema.denote ρ i d ↔
        ∃ p, M.mem p U ∧ ∃ f, M.mem f B ∧ KPair_d M p d f ∧ Rd_entry_d i p J := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
        kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
      rfl
    exact sat.trans ⟨fun ⟨p,_,f,_,pf,ip⟩ => ((read i d f).mp ⟨p,ip,pf⟩).2.1,pack iα⟩
  · intro i d iα id
    obtain_dep ⟨p,pu,f,_,pf,_⟩ := pack iα id
    exact trE B bE d (coord p d f pu pf).1

/-- 全序分枝上的原边域由阶段序数唯一确定，并在加强模型内有界分离得到。 -/
theoremₛ co_strength_order_inside_l ..
    (order : It_order_d α T) (linear trE src k aE) :
    M.mem T E := by
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ .disj (.mem (.bound 1) .newest) (Formula.extensionalEq (.bound 1) .newest)
    delta0 := deltaₛ .disj (.mem ..) (.atom ..) }
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => α⟩
  obtain_dep ⟨B,bE,rel,read⟩ :=
    co_bounded_graph_inside_l Z trE src k aE aE φ ρ (fun i => Fin.elim0 i)
  have eq : B = T := by
    apply rel.eq_of_pairMember_iff Z.1 order.relation
    intro i j
    have sat : φ.toBinarySchema.denote ρ i j ↔ M.mem i j ∨ i = j := by
      simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,
        Formula.satisfies_extensionalEq_iff_eq Z.1]
      rfl
    refine (read i j).trans ⟨?_,fun ij => ⟨(order.bound i j ij).1,(order.bound i j ij).2,
      sat.mpr (or_comm.mp (order.forward i j ij))⟩⟩
    exact fun ⟨hi,hj,h⟩ => (sat.mp h).elim (linear i j hj) (fun eq => eq ▸ order.refl i hi)
  exact eq ▸ bE

end YesMetaZFC.SetTheory.Pmax
