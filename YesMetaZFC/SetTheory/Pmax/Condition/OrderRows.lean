import YesMetaZFC.SetTheory.Pmax.Condition.OrderRangeRecursion

/-! # 在加强模型内同时收集原传递行与原末腿 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Co_trace_row0_d / co_trace_row0_m (W A i C B Y V d h f) in M using K, K.1 :=
  ⟪C ⊆ W ∧ (∀ y ∈ W, y ∈ C ↔ rd_entry0_sat_l(i,y,A)) ∧
    rd_graph_sat_l[.mem] (C,C,C,B) ∧ wc_iso_sat_l(C,B,Y,h) ∧ Co_member0_d(d,Y,V) ∧
    fn0_sat_l(Y,C,f) ∧ ∀ y ∈ Y, ∀ x ∈ C, rd_entry0_sat_l(x,y,h) ↔ rd_entry0_sat_l(y,x,f)⟫

private theorem co_trace_row0_delta_l {n} (W A i C B Y V d h f : Term n) :
    (co_trace_row0_m W A i C B Y V d h f).IsDelta0 := by
  refine .conj (.atom ..) (.conj (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))) ?_)
  refine .conj (rd_graph_delta_l .mem ..) (.conj (wc_iso_delta_l ..) (.conj (co_member0_delta_l ..) ?_))
  exact .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

variable (K : M.Models KP) in
private set_predicate Co_trace_box0_d / co_trace_box0_m (W A i t p) in M using K, K.1 :=
  ⟪p ∈ t ∧ ∃ C ∈ t, ∃ B ∈ t, ∃ Y ∈ t, ∃ V ∈ t, ∃ d ∈ t, ∃ h ∈ t, ∃ f ∈ t,
    kpair0_sat_l(p,d,f) ∧ Co_trace_row0_d(W,A,i,C,B,Y,V,d,h,f)⟫

private theorem co_trace_box0_delta_l {n} (W A i t p : Term n) :
    (co_trace_box0_m W A i t p).IsDelta0 := by
  refine .conj (.mem ..) (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  exact .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (co_trace_row0_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

include Z in
/-- 一个索引的两个坍塌检查给出同一个实际模型码和同一个正向末腿。 -/
private theorem co_trace_row0_unique_l {W A i C B Y V d h f C' B' Y' V' d' h' f' : M.Domain}
    (row : Co_trace_row0_d W A i C B Y V d h f) (other : Co_trace_row0_d W A i C' B' Y' V' d' h' f') :
    d = d' ∧ f = f' := by
  obtain_dep ⟨cs,cut,rel,iso,model,fn,inv⟩ := row
  obtain_dep ⟨ds,cut',rel',iso',model',fn',inv'⟩ := other
  have eq : C = C' := Z.1.eq_of_same_members C C' fun x => ⟨fun xc =>
    (cut' x (cs x xc)).mpr ((cut x (cs x xc)).mp xc),fun xd => (cut x (ds x xd)).mpr ((cut' x (ds x xd)).mp xd)⟩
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
  exact ⟨x,yx,(inv' y yY x xC).mp ((inv y yY x xC).mpr yx)⟩

/-- 有限个已在源内的参数可在源内用一个集合共同收集。 -/
private theorem co_row_box_inside_l {c E R : M.Domain} (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP) {n : Nat}
    (u : Fin n → M.Domain) (owned : ∀ i, M.mem (u i) E) :
    ∃ t, M.mem t E ∧ ∀ i, M.mem (u i) t := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let mem := smem_member_l I src.1 src.2
  induction n with
  | zero =>
    obtain_dep ⟨t,_⟩ := KP.exists_empty k
    exact ⟨t.val,t.property,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨s,sE,contains⟩ := ih (fun i => u i.succ) (fun i => owned i.succ)
    let s₀ : N.Domain := ⟨s,sE⟩
    let x₀ : N.Domain := ⟨u 0,owned 0⟩
    obtain_dep ⟨t,ins⟩ := KP.exists_insert k s₀ x₀
    refine ⟨t.val,t.property,Fin.cases ((mem x₀ t).mp ((ins x₀).mpr (.inr rfl))) fun i => ?_⟩
    let y : N.Domain := ⟨u i.succ,owned i.succ⟩
    exact (mem y t).mp ((ins y).mpr (.inl ((mem y s₀).mpr (contains i))))

/-- 逐行坍塌证书可以在同一加强模型里有界收集。
    结果以 `(i,(d,f))` 记录原模型码 d 与该行到末模型的原箭头 f。 -/
theorem co_strength_joint_rows_l {ω α T N G l b W S A c E R : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T N G) (hα : M.SuccessorOf α l)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (stage : ∀ i, M.mem i α → ∃ d Y V, Rd_entry_d i d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y V)
    (lb : Rd_entry_d l b N) (last : Smem_d I b W S)
    (trE : M.TransitiveSet E) (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (core : (smdl_structure_l I (R := R) src.1.2.1).Models Co_zf_core_d)
    (aE : M.mem α E) (wE : M.mem W E) (AE : M.mem A E)
    (read : ∀ i y, Rd_entry_d i y A ↔ M.mem i α ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f) :
    ∃ J, M.mem J E ∧ M.IsSetFunction I J ∧ M.IsDomainOf I α J ∧
      ∀ i d f, (∃ p, Rd_entry_d i p J ∧ KPair_d M p d f) ↔
        M.mem i α ∧ Rd_entry_d i d N ∧ It_map_d G i l f := by
  have close := il_kp_rudimentary_l Z src trE k
  have arrow i (iα : M.mem i α) : ∃ f, It_map_d G i l f := by
    rcases (hα i).mp iα with il | eq
    · exact diag.map_l Z (linear i l hα.predecessor_mem il)
    · exact diag.map_l Z ((Z.1.eq_of_same_members i l eq).symm ▸ diag.order.refl l hα.predecessor_mem)
  have make i (iα : M.mem i α) :
      ∃ t p d f, M.mem t E ∧ Co_trace_box0_d W A i t p ∧
        Rd_entry_d i d N ∧ It_map_d G i l f ∧ KPair_d M p d f := by
    obtain_dep ⟨d,Y,V,id,trY,sm⟩ := stage i iα
    obtain_dep ⟨f,hf⟩ := arrow i iα
    have tail := diag.elementary i l f d Y V b W S hf id lb sm.1 last.1
    let φ : Delta0UnarySchema 2 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
    let ρ : Env M 2 := ⟨Fin.cases i (fun _ => A),fun _ => i⟩
    obtain_dep ⟨C,cE,cut⟩ := il_delta_separate_l Z src trE k φ ρ
      (Fin.cases (trE α aE i iα) (Fin.cases AE (fun j => Fin.elim0 j))) wE
    have rows y : M.mem y C ↔ M.mem y W ∧ Rd_entry_d i y A :=
      (cut y).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
    have range : M.IsRangeOf I C f := by
      intro y
      constructor
      · intro h
        obtain_dep ⟨_,g,x,hg,xy⟩ := (read i y).mp ((rows y).mp h).2
        exact ⟨x,(diag.map_unique_l Z hg hf) ▸ xy⟩
      · rintro ⟨x,xy⟩
        exact (rows y).mpr ⟨tail.1.1.output_mem_of_pairMember xy,(read i y).mpr ⟨iα,f,x,hf,xy⟩⟩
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
    let u : Fin 8 → M.Domain := fun j => [C,B,Y,V,d,h,f,p].get j
    obtain_dep ⟨t,tE,contains⟩ := co_row_box_inside_l Z src k u
      (Fin.cases cE (Fin.cases bE (Fin.cases yE (Fin.cases vE (Fin.cases dE (Fin.cases hE
        (Fin.cases fE (Fin.cases pE (fun n => Fin.elim0 n)))))))))
    exact_pack ⟨t,p,d,f,tE,⟨contains 7,C,contains 0,B,contains 1,Y,contains 2,V,contains 3,d,contains 4,
      h,contains 5,f,contains 6,pack,cert⟩,id,hf,pack⟩
  have identifies {i t p d f} (iα : M.mem i α) (test : Co_trace_box0_d W A i t p)
      (pack : KPair_d M p d f) : Rd_entry_d i d N ∧ It_map_d G i l f := by
    obtain_dep ⟨t',p',d',f',_,fresh,di,fi,pack'⟩ := make i iα
    obtain_dep ⟨_,C,_,B,_,Y,_,V,_,d₀,_,h,_,f₀,_,pc,cert⟩ := test
    obtain_dep ⟨_,C',_,B',_,Y',_,V',_,d₁,_,h',_,f₁,_,pc',cert'⟩ := fresh
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pack
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc' pack'
    obtain ⟨rfl,rfl⟩ := co_trace_row0_unique_l Z cert cert'
    exact ⟨di,fi⟩
  let ψ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.existsMem .newest (co_trace_box0_m (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (co_trace_box0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases W (fun _ => A),fun _ => A⟩
  have spec i t : ψ.toBinarySchema.denote η i t ↔ ∃ p, M.mem p t ∧ Co_trace_box0_d W A i t p := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,co_trace_box0_sat_l kp]
    rfl
  obtain_dep ⟨D,dE,collect⟩ := il_delta_collect_l Z src trE k ψ η (Fin.cases wE (Fin.cases AE (fun n => Fin.elim0 n))) aE
    (fun i iα => by
      obtain_dep ⟨t,p,_,_,tE,tst,_,_,_⟩ := make i iα
      exact ⟨t,tE,(spec i t).mpr ⟨p,tst.1,tst⟩⟩)
  obtain_dep ⟨U,un⟩ := KP.exists_union kp D
  have uE := close .union D D D dE dE dE U un
  obtain_dep ⟨P,prod⟩ := rd_fun_exists_l kp .prod α U U
  have pE := close .prod α U U aE uE uE P prod
  let δ : Delta0UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (Formula.existsMem (.bound 5)
        (co_trace_box0_m (.bound 7) (.bound 8) (.bound 2) .newest (.bound 1)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (co_trace_box0_delta_l ..)))) }
  let ρ : Env M 5 := ⟨fun j => [α,U,D,W,A].get j,fun _ => A⟩
  have sat v : δ.toUnarySchema.denote ρ v ↔ ∃ i, M.mem i α ∧ ∃ p, M.mem p U ∧ KPair_d M v i p ∧
      ∃ t, M.mem t D ∧ Co_trace_box0_d W A i t p := by
    simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,co_trace_box0_sat_l kp]
    rfl
  obtain_dep ⟨J,jE,cut⟩ := il_delta_separate_l Z src trE k δ ρ
    (Fin.cases aE (Fin.cases uE (Fin.cases dE (Fin.cases wE (Fin.cases AE (fun n => Fin.elim0 n)))))) pE
  have tab i p : Rd_entry_d i p J ↔ M.mem i α ∧ ∃ t, M.mem t D ∧ Co_trace_box0_d W A i t p := by
    constructor
    · rintro ⟨v,vp,vJ⟩
      obtain_dep ⟨i',i'α,p',_,vp',t,ht,test⟩ := (sat v).mp ((cut v).mp vJ).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vp' vp
      exact ⟨i'α,t,ht,test⟩
    · rintro ⟨iα,t,ht,test⟩
      obtain_dep ⟨v,vp⟩ := (I).total i p
      have pU := (un p).mpr ⟨t,ht,test.1⟩
      exact ⟨v,vp,(cut v).mpr ⟨(prod v).mpr ⟨i,p,iα,pU,vp⟩,(sat v).mpr ⟨i,iα,p,pU,vp,t,ht,test⟩⟩⟩
  have pick i (iα : M.mem i α) : ∃ p t, M.mem t D ∧ Co_trace_box0_d W A i t p := by
    obtain_dep ⟨t,ht,ok⟩ := collect i iα
    obtain_dep ⟨p,_,test⟩ := (spec i t).mp ok
    exact ⟨p,t,ht,test⟩
  refine ⟨J,jE,⟨?_,?_⟩,fun i => ⟨?_,?_⟩,fun i d f => ⟨?_,?_⟩⟩
  · intro v vJ
    obtain_dep ⟨i,_,p,_,vp,_⟩ := (sat v).mp ((cut v).mp vJ).2
    exact ⟨i,p,vp⟩
  · intro i p q ip iq
    obtain_dep ⟨iα,_,_,hp⟩ := (tab i p).mp ip
    obtain_dep ⟨_,_,_,hq⟩ := (tab i q).mp iq
    have hp₀ := hp
    have hq₀ := hq
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,d,_,_,_,f,_,pp,_⟩ := hp₀
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,d',_,_,_,f',_,qq,_⟩ := hq₀
    obtain_dep ⟨id,fi⟩ := identifies iα hp pp
    obtain_dep ⟨id',fi'⟩ := identifies iα hq qq
    have ed := diag.model_function.2 i d' d id' id
    have ef := diag.map_unique_l Z fi' fi
    exact kpair_unique_l M Z.1 pp (ed ▸ ef ▸ qq)
  · intro iα
    obtain_dep ⟨p,t,tD,test⟩ := pick i iα
    exact ⟨p,(tab i p).mpr ⟨iα,t,tD,test⟩⟩
  · rintro ⟨p,ip⟩
    exact ((tab i p).mp ip).1
  · rintro ⟨p,ip,h⟩
    obtain_dep ⟨iα,t,_,ok⟩ := (tab i p).mp ip
    exact ⟨iα,identifies iα ok h⟩
  · rintro ⟨iα,id,fi⟩
    obtain_dep ⟨p,t,tD,test⟩ := pick i iα
    have cert := test
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,d',_,_,_,f',_,pack,_⟩ := cert
    obtain_dep ⟨id',fi'⟩ := identifies iα test pack
    exact ⟨p,(tab i p).mpr ⟨iα,t,tD,test⟩,(diag.model_function.2 i d' d id' id) ▸
      (diag.map_unique_l Z fi' fi) ▸ pack⟩

/-- 原过渡箭头由同一末模型内的两条末腿唯一确定。 -/
theorem co_strength_edge_factor_l {ω α T N G i j l a X U d Y V b W S g f h : M.Domain}
    (diag : It_diagram_d I ω α T N G)
    (ig : It_map_d G i j g) (if₀ : It_map_d G i l f) (jh : It_map_d G j l h)
    (ia : Rd_entry_d i a N) (jd : Rd_entry_d j d N) (lb : Rd_entry_d l b N)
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
theorem co_strength_edge_inside_l {ω α T N G l b W S J c E R : M.Domain}
    (diag : It_diagram_d I ω α T N G) (hα : M.SuccessorOf α l)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (lb : Rd_entry_d l b N) (last : Smdl_d I b W S)
    (trE : M.TransitiveSet E) (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (wE : M.mem W E) (jE : M.mem J E)
    (read : ∀ i d f, (∃ p, Rd_entry_d i p J ∧ KPair_d M p d f) ↔
      M.mem i α ∧ Rd_entry_d i d N ∧ It_map_d G i l f) :
    ∀ i j g, It_map_d G i j g → M.mem g E := by
  have arrow i (iα : M.mem i α) : ∃ f, It_map_d G i l f := by
    rcases (hα i).mp iα with il | eq
    · exact diag.map_l Z (linear i l hα.predecessor_mem il)
    · exact diag.map_l Z ((Z.1.eq_of_same_members i l eq).symm ▸ diag.order.refl l hα.predecessor_mem)
  have owned {i d f} (iα : M.mem i α) (id : Rd_entry_d i d N) (hf : It_map_d G i l f) :
      M.mem d E ∧ M.mem f E := by
    obtain_dep ⟨p,ip,pack⟩ := (read i d f).mpr ⟨iα,id,hf⟩
    exact pack.mem_l M trE (rd_entry_transitive_l trE jE ip).2
  intro i j g ig
  obtain ⟨iα,jα⟩ := diag.order.bound i j (diag.map_bound_l Z ig)
  obtain_dep ⟨a,X,U,ia,old⟩ := diag.model_l Z iα
  obtain_dep ⟨d,Y,V,jd,new⟩ := diag.model_l Z jα
  obtain ⟨f,if₀⟩ := arrow i iα
  obtain_dep ⟨h,jh⟩ := arrow j jα
  have gm := diag.elementary i j g a X U d Y V ig ia jd old new
  obtain_dep ⟨aE,fE⟩ := owned iα ia if₀
  obtain_dep ⟨dE,hE⟩ := owned jα jd jh
  have xE := (old.1.mem_l M trE aE).1
  have yE := (new.1.mem_l M trE dE).1
  obtain_dep ⟨P,prod⟩ := rd_fun_exists_l kp .prod X Y X
  have pE := il_kp_rudimentary_l Z src trE k .prod X Y X xE yE xE P prod
  have same := co_strength_edge_factor_l Z diag ig if₀ jh ia jd lb old new last
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (Formula.existsMem (.bound 5)
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 7)) (rd_entry0_m (.bound 1) .newest (.bound 8))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  let ρ : Env M 5 := ⟨fun i => [X,Y,W,f,h].get i,fun _ => f⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ x, M.mem x X ∧ ∃ y, M.mem y Y ∧ KPair_d M p x y ∧
      ∃ z, M.mem z W ∧ Rd_entry_d x z f ∧ Rd_entry_d y z h := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨B,bE,cut⟩ := il_delta_separate_l Z src trE k φ ρ
    (Fin.cases xE (Fin.cases yE (Fin.cases wE (Fin.cases fE (Fin.cases hE (fun i => Fin.elim0 i)))))) pE
  have eq : B = g := Z.1.eq_of_same_members B g fun p => ⟨fun pb => by
    obtain_dep ⟨x,_,y,_,pair,hit⟩ := (sat p).mp ((cut p).mp pb).2
    obtain_dep ⟨q,qp,qg⟩ := (same x y).mpr hit
    exact kpair_unique_l M Z.1 qp pair ▸ qg,fun pg => by
    obtain_dep ⟨x,y,pair⟩ := gm.1.1.1.1 p pg
    have xy : Rd_entry_d x y g := ⟨p,pair,pg⟩
    have xX := gm.1.1.input_mem_of_pairMember xy
    have yY := gm.1.1.output_mem_of_pairMember xy
    exact (cut p).mpr ⟨(prod p).mpr ⟨x,y,xX,yY,pair⟩,(sat p).mpr ⟨x,xX,y,yY,pair,(same x y).mp xy⟩⟩⟩
  exact eq ▸ bE

/-- 从联合表分离出实际模型表，所得集合精确等于原图中的模型表。 -/
theorem co_strength_model_table_inside_l {ω α T N G l J c E R : M.Domain}
    (diag : It_diagram_d I ω α T N G) (hα : M.SuccessorOf α l)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (trE : M.TransitiveSet E) (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (aE : M.mem α E) (jE : M.mem J E)
    (read : ∀ i d f, (∃ p, Rd_entry_d i p J ∧ KPair_d M p d f) ↔
      M.mem i α ∧ Rd_entry_d i d N ∧ It_map_d G i l f) : M.mem N E := by
  have close := il_kp_rudimentary_l Z src trE k
  obtain_dep ⟨U,ran⟩ := rd_fun_exists_l kp .range J J J
  have uE := close .range J J J jE jE jE U ran
  obtain_dep ⟨V,us⟩ := KP.exists_union kp U
  have vE := close .union U U U uE uE uE V us
  obtain_dep ⟨B,vs⟩ := KP.exists_union kp V
  have bE := close .union V V V vE vE vE B vs
  have coord {p d f} (pu : M.mem p U) (pf : KPair_d M p d f) :
      M.mem d B ∧ M.mem f B := by
    have all x (h : x = d ∨ x = f) : M.mem x B := by
      obtain_dep ⟨r,rp,xr⟩ := (kpair_union_l M pf x).mpr h
      exact (vs x).mpr ⟨r,(us r).mpr ⟨p,pu,rp⟩,xr⟩
    exact ⟨all d (.inl rfl),all f (.inr rfl)⟩
  obtain_dep ⟨P,prod⟩ := rd_fun_exists_l kp .prod α B α
  have pE := close .prod α B α aE bE aE P prod
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (Formula.existsMem (.bound 5)
        (Formula.existsMem (.bound 5) (.conj (kpair0_m (.bound 1) (.bound 2) .newest)
          (rd_entry0_m (.bound 3) (.bound 1) (.bound 8)))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))) }
  let ρ : Env M 4 := ⟨fun n => [α,B,U,J].get n,fun _ => J⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ i, M.mem i α ∧ ∃ d, M.mem d B ∧ KPair_d M p i d ∧
      ∃ u, M.mem u U ∧ ∃ f, M.mem f B ∧ KPair_d M u d f ∧ Rd_entry_d i u J := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D,dE,cut⟩ := il_delta_separate_l Z src trE k φ ρ
    (Fin.cases aE (Fin.cases bE (Fin.cases uE (Fin.cases jE (fun i => Fin.elim0 i))))) pE
  have eq : D = N := Z.1.eq_of_same_members D N fun p => ⟨fun pd => by
    obtain_dep ⟨i,_,d,_,code,u,_,f,_,uf,iu⟩ := (sat p).mp ((cut p).mp pd).2
    obtain_dep ⟨q,qid,qn⟩ := ((read i d f).mp ⟨u,iu,uf⟩).2.1
    exact kpair_unique_l M Z.1 qid code ▸ qn,fun pn => by
    obtain_dep ⟨i,d,code⟩ := diag.model_function.1 p pn
    have id : Rd_entry_d i d N := ⟨p,code,pn⟩
    have iα := (diag.model_domain i).mpr ⟨d,id⟩
    have il : Rd_entry_d i l T := by
      rcases (hα i).mp iα with lt | eq
      · exact linear i l hα.predecessor_mem lt
      · exact (Z.1.eq_of_same_members i l eq).symm ▸ diag.order.refl l hα.predecessor_mem
    obtain ⟨f,if₀⟩ := diag.map_l Z il
    obtain_dep ⟨u,iu,uf⟩ := (read i d f).mpr ⟨iα,id,if₀⟩
    have hu := (ran u).mpr ⟨i,iu⟩
    obtain_dep ⟨hd,hf⟩ := coord hu uf
    exact (cut p).mpr ⟨(prod p).mpr ⟨i,d,iα,hd,code⟩,(sat p).mpr ⟨i,iα,d,hd,code,u,hu,f,hf,uf,iu⟩⟩⟩
  exact eq ▸ dE

/-- 全序分枝上的原边域由阶段序数唯一确定，并在加强模型内有界分离得到。 -/
theorem co_strength_order_inside_l {α T c E R : M.Domain}
    (order : It_order_d α T) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (trE : M.TransitiveSet E) (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (aE : M.mem α E) :
    M.mem T E := by
  obtain_dep ⟨P,prod⟩ := rd_fun_exists_l kp .prod α α α
  have pE := il_kp_rudimentary_l Z src trE k .prod α α α aE aE aE P prod
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (.disj (.mem (.bound 1) .newest) (Formula.extensionalEq (.bound 1) .newest))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.disj (.mem ..) (.atom ..)))) }
  let ρ : Env M 1 := ⟨fun _ => α,fun _ => α⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ i, M.mem i α ∧ ∃ j, M.mem j α ∧ KPair_d M p i j ∧
      (M.mem i j ∨ i = j) := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨B,bE,cut⟩ := il_delta_separate_l Z src trE k φ ρ (fun _ => aE) pE
  have eq : B = T := Z.1.eq_of_same_members B T fun p => ⟨fun pb => by
    obtain_dep ⟨i,iα,j,jα,pair,h⟩ := (sat p).mp ((cut p).mp pb).2
    obtain_dep ⟨q,code,qt⟩ := h.elim (linear i j jα) (fun eq => eq ▸ order.refl i iα)
    exact kpair_unique_l M Z.1 code pair ▸ qt,fun pt => by
    obtain_dep ⟨i,j,pair⟩ := order.relation p pt
    have ij : Rd_entry_d i j T := ⟨p,pair,pt⟩
    obtain ⟨iα,jα⟩ := order.bound i j ij
    exact (cut p).mpr ⟨(prod p).mpr ⟨i,j,iα,jα,pair⟩,(sat p).mpr
      ⟨i,iα,j,jα,pair,(order.forward i j ij).elim Or.inr Or.inl⟩⟩⟩
  exact eq ▸ bE

end YesMetaZFC.SetTheory.Pmax
