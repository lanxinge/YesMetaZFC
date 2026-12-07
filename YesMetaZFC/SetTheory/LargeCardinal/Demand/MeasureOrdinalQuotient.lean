import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush
import YesMetaZFC.SetTheory.Ord.OrderType

/-! # 有限支撑上的序数值函数商 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_point_d / rq_point_m (θ f g i) in M :=
  ⟪∃ x ∈ θ, ∃ y ∈ θ, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧ x ∈ y⟫

include Z in
/-- 两个实际序数值函数模同一超滤满足三分律。 -/
private theorem rq_compare_l {D θ U f g : M.Domain} (oθ : M.IsOrdinal θ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (ff : Fn0_d D θ f) (fg : Fn0_d D θ g) :
    Rp_eq_d θ U f g ∨ (∃ A, M.mem A U ∧ ∀ i, M.mem i A → Rq_point_d θ f g i) ∨
      ∃ B, M.mem B U ∧ ∀ i, M.mem i B → Rq_point_d θ g f i := by
  let kp := ZF.modelsKP Z
  have split (f g : M.Domain) : ∃ A B, (∀ i, M.mem i A ↔ M.mem i D ∧ Rq_point_d θ f g i) ∧
      (∀ i, M.mem i B ↔ M.mem i D ∧ ¬ M.mem i A) ∧ (M.mem A U ∨ M.mem B U) := by
    let ρ : Env M 3 := ⟨fun i => [θ,f,g].get i,fun _ => θ⟩
    let ψ : UnarySchema 3 := {code := closedₛ rq_point_m (.bound 1) (.bound 2) (.bound 3) .newest}
    obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z ψ ρ D
    have law i := (sep i).trans (and_congr_right fun _ => readₛ rq_point_sat_l Z.1 (ρ.push i) ..)
    obtain_dep ⟨B,comp⟩ := KP.difference_exists_d kp A D
    obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z D
    exact ⟨A,B,law,comp,FilterZF.maximal_decides_d kp power ultra (fun i h => ((law i).mp h).1) comp⟩
  obtain_dep ⟨A,A',a,b,ab⟩ := split f g
  rcases ab with aU | bU
  · exact .inr (.inl ⟨A,aU,fun i h => ((a i).mp h).2⟩)
  obtain_dep ⟨C,C',c,d,cd⟩ := split g f
  rcases cd with cU | dU
  · exact .inr (.inr ⟨C,cU,fun i h => ((c i).mp h).2⟩)
  obtain_dep ⟨E,eU,eb,ed⟩ := ultra.1.2.2.2 A' C' bU dU
  refine .inl ⟨E,eU,fun i h => ?_⟩
  obtain_dep ⟨iD,na⟩ := (b i).mp (eb i h)
  have nc := ((d i).mp (ed i h)).2
  obtain_dep ⟨x,xθ,ix⟩ := ff.2.1 i iD
  obtain_dep ⟨y,yθ,iy⟩ := fg.2.1 i iD
  rcases oθ.wellOrder.linear.compare x xθ y yθ with e | h | h
  · exact ⟨x,xθ,ix,(Z.1.eq_of_same_members x y e).symm ▸ iy⟩
  · exact (na ((a i).mpr ⟨iD,x,xθ,y,yθ,ix,iy,h⟩)).elim
  · exact (nc ((c i).mpr ⟨iD,y,yθ,x,xθ,iy,ix,h⟩)).elim

structure Rq_ordinal_quotient_d (D θ U G δ q : M.Domain) : Prop where
  space : M.IsFunctionSpace I G D θ
  ordinal : M.IsOrdinal δ
  function : M.IsSetFunctionFromTo I q G δ
  onto : M.IsSetSurjectiveOnto I q G δ
  read : ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
    (a = b ↔ Rp_eq_d θ U f g) ∧
    (M.mem a b ↔ ∃ A, M.mem A U ∧ ∀ i, M.mem i A → Rq_point_d θ f g i)

/-- 可数完备给出真正的集合良序商及其规范序型。
    同一个实际函数图从全部代表读取序型中的值。 -/
theorem rq_ordinal_quotient_l {ω D θ U : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (oθ : M.IsOrdinal θ) (ne : ∃ a, M.mem a θ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : FilterZF.Cc_d ω D U) :
    ∃ G δ q, Rq_ordinal_quotient_d Z D θ U G δ q := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨G,space⟩ := ZF.exists_functionSpace Z I D θ
  obtain ⟨a,aθ⟩ := ne
  obtain_dep ⟨f,ff,_⟩ := ZF.exists_constantFunction Z I (source := D) aθ
  obtain_dep ⟨R,well,rel⟩ := wf_membership_l Z θ
  obtain_dep ⟨c,p,C,T,h⟩ := rp_model_exists_l I Z ultra.1.base_l
    (fun f h => fn0_of_function_l kp ((space f).mp h)) ⟨f,(space f).mpr ff⟩ R
  have wf := rp_wf_l Z hw dc ultra.1 complete (fun _ h => h) well h
  have lt f g : Rp_rel_d I θ U R f g ↔ ∃ A, M.mem A U ∧ ∀ i, M.mem i A → Rq_point_d θ f g i := by
    refine exists_congr fun A => and_congr_right fun _ => ?_
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    refine exists_congr fun x => and_congr_right fun xθ => exists_congr fun y => and_congr_right fun yθ => ?_
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => ((rel x y).mp h).2.2,fun h => (rel x y).mpr ⟨xθ,yθ,h⟩⟩
  have points {f g B E} (fp : Rd_entry_d f B p) (gp : Rd_entry_d g E p) :=
    (h.relation f g B E fp gp).trans (lt f g)
  have rep B (hB : M.mem B C) := (h.map.range B).mp hB
  have linear : M.IsSetCodedLinearOrder I T C := by
    refine ⟨h.code.2.2.1,⟨?_,?_⟩,?_⟩
    · intro B bC bb
      obtain_dep ⟨f,fp⟩ := rep B bC
      obtain_dep ⟨A,aU,desc⟩ := (points fp fp).mp bb
      obtain_dep ⟨i,ia⟩ := ultra.2.1 A aU
      obtain_dep ⟨x,xθ,y,yθ,ix,iy,xy⟩ := desc i ia
      have fn := (space f).mp (h.map.projection.input_mem_of_pairMember fp)
      exact KP.mem_irrefl_d kp x ((fn.1.2 i y x iy ix) ▸ xy)
    · intro B bC E eC F fC be ef
      obtain_dep ⟨f,fp⟩ := rep B bC
      obtain_dep ⟨g,gp⟩ := rep E eC
      obtain ⟨h₀,hp⟩ := rep F fC
      obtain_dep ⟨A,aU,ab⟩ := (points fp gp).mp be
      obtain_dep ⟨B',bU,bc⟩ := (points gp hp).mp ef
      obtain_dep ⟨L,lU,la,lb⟩ := ultra.1.2.2.2 A B' aU bU
      refine (points fp hp).mpr ⟨L,lU,fun i il => ?_⟩
      obtain_dep ⟨x,xθ,y,yθ,ix,iy,xy⟩ := ab i (la i il)
      obtain_dep ⟨z,zθ,t,tθ,iz,it,zt⟩ := bc i (lb i il)
      have fn := (space g).mp (h.map.projection.input_mem_of_pairMember gp)
      have eq := fn.1.2 i z y iz iy
      exact_pack ⟨x,xθ,t,tθ,ix,it,(oθ.mem tθ).transitive y (eq ▸ zt) x xy⟩
    · intro B bC E eC
      obtain_dep ⟨f,fp⟩ := rep B bC
      obtain_dep ⟨g,gp⟩ := rep E eC
      have fn := fn0_of_function_l kp ((space f).mp (h.map.projection.input_mem_of_pairMember fp))
      have gn := fn0_of_function_l kp ((space g).mp (h.map.projection.input_mem_of_pairMember gp))
      rcases rq_compare_l Z oθ ultra fn gn with eq | le | gt
      · have same := (rp_kernel_l I Z.1 ultra.1.base_l h.map fp gp).mpr eq
        exact .inl (fun x => same ▸ Iff.rfl)
      · exact .inr (.inl ((points fp gp).mpr le))
      · exact .inr (.inr ((points gp fp).mpr gt))
  have order : M.IsSetCodedWellOrder I T C := by
    refine ⟨linear,fun A aC nonempty => ?_⟩
    obtain_dep ⟨B,bA,least⟩ := wf A aC nonempty
    refine ⟨B,bA,fun E eA => ?_⟩
    rcases linear.2.2 B (aC B bA) E (aC E eA) with eq | low | high
    · exact .inl eq
    · exact .inr low
    · exact (least E eA high).elim
  obtain_dep ⟨δ,type,_⟩ := ZF.wellOrderType_existsUnique Z I order
  obtain_dep ⟨k,collapse,range⟩ := type
  have kf : M.IsSetFunctionFromTo I k C δ :=
    ⟨collapse.1,collapse.2.1,fun B bC => ((collapse.2.1 B).mp bC).imp fun a h => ⟨(range a).mpr ⟨B,h⟩,h⟩⟩
  obtain_dep ⟨q,qf,graph⟩ := ZF.exists_compositionFunction Z I h.map.projection kf
  refine_pack ⟨G,δ,q,space,Structure.IsWellOrderType.isOrdinal Z I order ⟨k,collapse,range⟩,qf,?_,?_⟩
  · intro a ha
    obtain_dep ⟨B,ba⟩ := (range a).mp ha
    have bC := kf.input_mem_of_pairMember ba
    obtain_dep ⟨f,fp⟩ := rep B bC
    have fG := h.map.projection.input_mem_of_pairMember fp
    exact ⟨f,fG,(graph f a).mpr ⟨fG,B,fp,ba⟩⟩
  intro f g a b fa gb
  obtain_dep ⟨_,B,fp,ba⟩ := (graph f a).mp fa
  obtain_dep ⟨_,E,gp,eb⟩ := (graph g b).mp gb
  have kernel := rp_kernel_l I Z.1 ultra.1.base_l h.map fp gp
  refine ⟨⟨fun e => kernel.mp (collapse.isSetInjective Z I order B E b (e ▸ ba) eb),?_⟩,
    (collapse.relation_iff_mem Z I order ba eb).symm.trans (points fp gp)⟩
  intro e
  have same := kernel.mpr e
  exact kf.1.2 B a b ba (same.symm ▸ eb)

section
variable (b : Bool)

private set_predicate Rq_test_d / rq_test_m (θ f g i) in M :=
  ⟪if b then Rq_point_d(θ,f,g,i)
    else ∃ x ∈ θ, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,x,g)⟫

end

include Z in
/-- 对代表元的相等和严格比较都使用同一个坐标逆像。 -/
private theorem rq_test_pull_l {D E θ U V t f g f' g' : M.Domain}
    (u : FilterZF.IsFilter_d (ℳ := M) D U) (v : FilterZF.IsFilter_d (ℳ := M) E V)
    (push : Ed_push_d E D V t U) (ft : Fn0_d E D t) (ff : Fn0_d D θ f) (fg : Fn0_d D θ g)
    (cf : Cp0_d E D θ t f f') (cg : Cp0_d E D θ t g g') (b : Bool) :
    (∃ A, M.mem A U ∧ ∀ i, M.mem i A → Rq_test_d b θ f g i) ↔
      ∃ B, M.mem B V ∧ ∀ i, M.mem i B → Rq_test_d b θ f' g' i := by
  let ρ : Env M 3 := ⟨fun i => [θ,f,g].get i,fun _ => θ⟩
  let φ : UnarySchema 3 := {code := closedₛ rq_test_m b (.bound 1) (.bound 2) (.bound 3) .newest}
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z φ ρ D
  have ra i := (sep i).trans (and_congr_right fun _ => readₛ rq_test_sat_l b Z.1 (ρ.push i) ..)
  obtain_dep ⟨B,pull⟩ := ed_pull_l Z E t A
  have read {i j} (ij : Rd_entry_d i j t) :
      Rq_test_d b θ f' g' i ↔ Rq_test_d b θ f g j := by
    cases b
    · exact exists_congr fun x => and_congr_right fun _ => and_congr
        (cf.value_l ft ff ij) (cg.value_l ft fg ij)
    · exact exists_congr fun x => and_congr_right fun _ => exists_congr fun y =>
        and_congr_right fun _ => and_congr (cf.value_l ft ff ij) (and_congr (cg.value_l ft fg ij) Iff.rfl)
  have rb i : M.mem i B ↔ M.mem i E ∧ Rq_test_d b θ f' g' i := by
    refine (pull i).trans (and_congr_right fun hi => ⟨?_,?_⟩)
    · rintro ⟨j,jA,ij⟩
      exact (read ij).mpr (((ra j).mp jA).2)
    · intro h
      obtain_dep ⟨j,jD,ij⟩ := ft.2.1 i hi
      exact ⟨j,(ra j).mpr ⟨jD,(read ij).mp h⟩,ij⟩
  have large {X W C : M.Domain} {test : M.Domain → Prop}
      (filter : FilterZF.IsFilter_d (ℳ := M) X W)
      (law : ∀ i, M.mem i C ↔ M.mem i X ∧ test i) :
      (∃ A, M.mem A W ∧ ∀ i, M.mem i A → test i) ↔ M.mem C W := by
    refine ⟨?_,fun h => ⟨C,h,fun i hi => ((law i).mp hi).2⟩⟩
    rintro ⟨A,aU,ha⟩
    exact filter.2.2.1 A C aU (fun i hi => (law i).mpr ⟨filter.1 A aU i hi,ha i hi⟩)
      (fun i hi => ((law i).mp hi).1)
  exact (large u ra).trans ((push.member_l Z.1 (fun i hi => ((ra i).mp hi).1) pull).trans
    (large v rb).symm)

set_predicate Rq_lift_value_d / rq_lift_value_m (E D θ t q r a b) in M :=
  ⟪∃ f g, rd_entry0_sat_l(f,a,q) ∧ rd_entry0_sat_l(g,b,r) ∧ Cp0_d(E,D,θ,t,f,g)⟫

/-- 原坐标图诱导实际序数商的序嵌入。所有代表的图值都由同一条复合律决定。 -/
theorem Rq_ordinal_quotient_d.project_l
    {D E θ U V t G H δ γ q r : M.Domain}
    (h : Rq_ordinal_quotient_d Z D θ U G δ q) (k : Rq_ordinal_quotient_d Z E θ V H γ r)
    (u : FilterZF.IsFilter_d (ℳ := M) D U) (v : FilterZF.IsFilter_d (ℳ := M) E V)
    (push : Ed_push_d E D V t U) (ft : Fn0_d E D t) :
    ∃ j, M.IsSetInjectionFromTo I j δ γ ∧
      (∀ a b, Rd_entry_d a b j ↔ Rq_lift_value_d E D θ t q r a b) ∧
      ∀ a b x y, Rd_entry_d a x j → Rd_entry_d b y j → (M.mem a b ↔ M.mem x y) := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 6 := ⟨fun i => [r,q,t,θ,D,E].get i,fun _ => E⟩
  let φ : BinarySchema 6 := {code := closedₛ (rq_lift_value_m (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat a b : φ.denote ρ a b ↔ Rq_lift_value_d E D θ t q r a b := readₛ rq_lift_value_sat_l Z.1 ..
  have comparison {a b x y} (ax : Rq_lift_value_d E D θ t q r a x) (by₀ : Rq_lift_value_d E D θ t q r b y) :
      (a = b ↔ x = y) ∧ (M.mem a b ↔ M.mem x y) := by
    obtain_dep ⟨f,f',fa,fx,cf⟩ := ax
    obtain_dep ⟨g,g',gb,gy,cg⟩ := by₀
    have ff := fn0_of_function_l kp ((h.space f).mp (h.function.input_mem_of_pairMember fa))
    have fg := fn0_of_function_l kp ((h.space g).mp (h.function.input_mem_of_pairMember gb))
    have old := h.read f g a b fa gb
    have new := k.read f' g' x y fx gy
    exact ⟨old.1.trans ((rq_test_pull_l Z u v push ft ff fg cf cg false).trans new.1.symm),
      old.2.trans ((rq_test_pull_l Z u v push ft ff fg cf cg true).trans new.2.symm)⟩
  obtain_dep ⟨j,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := δ) (target := γ)
    (fun a ha => by
      obtain_dep ⟨f,fG,fa⟩ := h.onto a ha
      have ff := fn0_of_function_l kp ((h.space f).mp fG)
      obtain_dep ⟨f',cp⟩ := cp0_exists_l kp ft ff
      have fH := (k.space f').mpr (fn0_function_l kp cp.1)
      obtain_dep ⟨b,_,fb⟩ := k.function.2.2 f' fH
      exact ⟨b,(sat a b).mpr ⟨f,f',fa,fb,cp⟩⟩)
    (fun a _ x y ax ay => ((comparison ((sat a x).mp ax) ((sat a y).mp ay)).1).mp rfl)
    (fun a b _ ab => by
      obtain_dep ⟨f,g,_,gb,_⟩ := (sat a b).mp ab
      exact k.function.output_mem_of_pairMember gb)
  have law a b : Rd_entry_d a b j ↔ Rq_lift_value_d E D θ t q r a b := by
    refine (graph a b).trans ⟨fun h => (sat a b).mp h.2,?_⟩
    intro h₀
    obtain_dep ⟨f,g,fa,gb,cp⟩ := h₀
    exact ⟨h.function.output_mem_of_pairMember fa,(sat a b).mpr ⟨f,g,fa,gb,cp⟩⟩
  refine ⟨j,⟨fn,fun a b x ax bx => ?_⟩,law,fun a b x y ax by₀ => ?_⟩
  · exact (comparison ((law a x).mp ax) ((law b x).mp bx)).1.mpr rfl
  · exact (comparison ((law a x).mp ax) ((law b y).mp by₀)).2

/-- 同一代表上的坐标复合给出序数商投影的交换律。 -/
theorem rq_lift_comp_l
    {D E F θ t s u U V W G H K α β γ p q r j k : M.Domain}
    (a : Rq_ordinal_quotient_d Z D θ U G α p) (b : Rq_ordinal_quotient_d Z E θ V H β q)
    (c : Rq_ordinal_quotient_d Z F θ W K γ r)
    (ft : Fn0_d E D t) (fs : Fn0_d F E s) (fu : Cp0_d F E D s t u)
    (jk : M.IsSetFunctionFromTo I k β γ)
    (l : ∀ x y, Rd_entry_d x y j ↔ Rq_lift_value_d E D θ t p q x y)
    (m : ∀ x y, Rd_entry_d x y k ↔ Rq_lift_value_d F E θ s q r x y) :
    ∀ x z, Rq_lift_value_d F D θ u p r x z ↔ ∃ y, Rd_entry_d x y j ∧ Rd_entry_d y z k := by
  let kp := ZF.modelsKP Z
  have middle {f x} (fx : Rd_entry_d f x p) :=
    fn0_of_function_l kp ((a.space f).mp (a.function.input_mem_of_pairMember fx))
  intro x z
  constructor
  · rintro ⟨f,h,fx,hz,fh⟩
    have ff := middle fx
    obtain_dep ⟨g,fg⟩ := cp0_exists_l kp ft ff
    obtain_dep ⟨y,_,gy⟩ := b.function.2.2 g ((b.space g).mpr (fn0_function_l kp fg.1))
    obtain_dep ⟨h',gh'⟩ := cp0_exists_l kp fs fg.1
    have same := cp0_unique_l Z.1 fu.1 ff (Cp0_d.assoc_l ft fs fu ff fg gh') fh
    exact ⟨y,(l x y).mpr ⟨f,g,fx,gy,fg⟩,(m y z).mpr ⟨g,h,gy,hz,same ▸ gh'⟩⟩
  · rintro ⟨y,xy,yz⟩
    obtain_dep ⟨f,g,fx,gy,fg⟩ := (l x y).mp xy
    obtain_dep ⟨h,gh⟩ := cp0_exists_l kp fs fg.1
    obtain_dep ⟨z',_,hz⟩ := c.function.2.2 h ((c.space h).mpr (fn0_function_l kp gh.1))
    have yh := (m y z').mpr ⟨g,h,gy,hz,gh⟩
    have same := jk.1.2 y z' z yh yz
    exact ⟨f,h,fx,same ▸ hz,Cp0_d.assoc_l ft fs fu (middle fx) fg gh⟩

end YesMetaZFC.SetTheory.LargeCardinal
