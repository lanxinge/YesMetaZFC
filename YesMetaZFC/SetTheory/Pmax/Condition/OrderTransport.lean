import YesMetaZFC.SetTheory.Pmax.Condition.ConditionOrder
import YesMetaZFC.SetTheory.Pmax.Condition.CollapseHistory
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 沿后一次迭代运输原加强历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 一般加强的任一原关系行沿末腿继承背景内部良基性。
    坍塌后保留该行到原末模型的实际初等箭头及精确分解。 -/
theorem co_strength_row_collapse_l {ω α T Q G z c X R i d B V l e Y S : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (tr : M.TransitiveSet X) (src : Smem_d I c X R)
    (id : Rd_entry_d i d Q) (row : Smdl_d I d B V) (le : Rd_entry_d l e Q) (dst : Smem_d I e Y S)
    (il : Rd_entry_d i l T) :
    ∃ A a W h f g, M.TransitiveSet A ∧ Smem_d I a A W ∧ It_map_d G i l f ∧
      M.IsSetBijectionFromTo I h B A ∧ Smap_d I ω d a B A h ∧ Smap_d I ω a e A Y g ∧ It_comp_d h g f := by
  have zα := (diag.model_domain z).mpr ⟨c,zc⟩
  have iα := (diag.order.bound i l il).1
  obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear zero zα iα
  obtain ⟨f,if₀⟩ := diag.map_l Z il
  have pmap := diag.elementary z i p c X R d B V zp zc id src.1 row
  have fmap := diag.elementary i l f d B V e Y S if₀ id le row dst.1
  have ext := pmap.extensional_l Z hw src.1 row (rf_ext_mem_l I Z.1 tr src)
  have wfY : Wf_rel_d Y S := fun C _ ne => by
    obtain_dep ⟨a,ha,min⟩ := KP.mem_minimal_exists_d kp ne
    exact ⟨a,ha,fun b hb ba => min b hb ((dst.2 b a).mp ba).2.2⟩
  have wf := wf_of_map_l Z wfY (fn0_of_function_l kp fmap.1.1)
    (fun a b x y ab ax by₀ => (fmap.relation_l I Z hw row dst.1 ax by₀).mp ab)
  obtain_dep ⟨A,h,j,a,W,trans,_,bij,sA,hmap,_,inv,jmap⟩ := wc_smaps_l Z hw row wf ext
  obtain_dep ⟨g,gmap,comp⟩ := it_comp_elementary_l Z jmap fmap
  exact_pack ⟨A,a,W,h,f,g,trans,sA,if₀,bij,hmap,gmap,
    ⟨fmap.1.1.1.1,fun x y => ⟨fun xy => by
      obtain_dep ⟨v,_,xv⟩ := hmap.1.1.2.2 x (fmap.1.1.input_mem_of_pairMember xy)
      exact ⟨v,xv,(comp.2 v y).mpr ⟨x,(inv x v).mpr xv,xy⟩⟩,
      fun ⟨v,xv,vy⟩ => by
        obtain_dep ⟨u,vu,uy⟩ := (comp.2 v y).mp vy
        exact (bij.1.2 x u v xv ((inv u v).mp vu)).symm ▸ uy⟩⟩⟩

/-- 用源载体、末载体和源到末行的箭头，在加强模型中分离出下一行的实际末腿像。 -/
theorem co_strength_range_inside_l {ω κ D c R P H J a Y T k b W V s r e E L : M.Domain}
    (hw : M.IsOmega ω) (root : Co_row_d Z ω c D R κ J P)
    (trY : M.TransitiveSet Y) (dst : Smem_d I a Y T) (step : Il_succ_d I ω c D R κ J H a Y T k)
    (trW : M.TransitiveSet W) (last : Smem_d I b W V) (tail : Smap_d I ω a b Y W s)
    (fixed : Rd_entry_d κ κ s) (comp : It_comp_d k s r)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (dE : M.mem D E) (wE : M.mem W E) (rE : M.mem r E) :
    ∃ C, M.mem C E ∧ M.IsRangeOf I C s := by
  have range := co_succ_terminal_range_l Z hw root.transitive root.model root.kp root.kappa_mem
    root.power_mem root.ideal_mem root.limit root.theory root.uniform root.power root.bounded
    root.ideal root.normal trY dst step trW last tail fixed comp
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (.conj
      (Formula.existsMem (.bound 2) (fn0_m (.bound 4) .newest (.bound 1)))
      (Formula.existsMem (.bound 5) (.conj (rd_entry0_m (.bound 1) .newest (.bound 5))
        (rd_entry0_m (.bound 4) (.bound 2) .newest))))
    delta0 := deltaₛ .existsMem _ (.conj (.existsMem _ (fn0_delta_l ..))
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) }
  let ρ : Env M 4 := ⟨fun i => [D,κ,r,W].get i,fun _ => W⟩
  have read y : φ.toUnarySchema.denote ρ y ↔
      ∃ f, M.mem f D ∧ (∃ B, M.mem B D ∧ Fn0_d κ B f) ∧ ∃ F, M.mem F W ∧
        Rd_entry_d f F r ∧ Rd_entry_d κ y F := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      fn0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨C,cE,cut⟩ := il_delta_separate_l Z srcE trE kE φ ρ
    (Fin.cases dE (Fin.cases (trE D dE κ root.kappa_mem) (Fin.cases rE (Fin.cases wE (fun i => Fin.elim0 i))))) wE
  refine ⟨C,cE,fun y => ⟨?_,?_⟩⟩
  · intro cy
    obtain_dep ⟨f,fD,⟨B,bD,fb⟩,F,_,fF,ky⟩ := (read y).mp ((cut y).mp cy).2
    exact (range y).mpr ⟨f,F,⟨fD,B,bD,fb⟩,fF,ky⟩
  · rintro ⟨x,xy⟩
    obtain_dep ⟨f,F,⟨fD,B,bD,fb⟩,fF,ky⟩ := (range y).mp ⟨x,xy⟩
    obtain_dep ⟨_,_,h⟩ := (comp.2 f F).mp fF
    exact (cut y).mpr ⟨tail.1.1.output_mem_of_pairMember xy,
      (read y).mpr ⟨f,fD,⟨B,bD,fb⟩,F,tail.1.1.output_mem_of_pairMember h,fF,ky⟩⟩

/-- 在传递加强模型中重做一个实际良基外延关系的坍塌，集合像和坍塌图都取原值。 -/
private theorem co_owned_collapse_l {e E L C B Y f : M.Domain}
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := L) srcE.1.2.1))
    (cE : M.mem C E) (bE : M.mem B E) (iso : Wc_iso_d C B Y f) :
    M.mem Y E ∧ M.mem f E := by
  let N := smdl_structure_l I (R := L) srcE.1.2.1
  let C₀ : N.Domain := ⟨C,cE⟩
  let B₀ : N.Domain := ⟨B,bE⟩
  let v : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective v := fun _ _ h => Subtype.ext h
  have full := smem_full_l I srcE trE
  have mem := smem_member_l I srcE.1 srcE.2
  have entry := image_entry_iff_l v inj full (KP.exists_pair kE) Z.1
  have wf : Wf_rel_d C₀ B₀ := by
    intro A sub ne
    have sub₀ : M.MemberSubset A.val C := fun x hx => (mem _ C₀).mp
      (sub ⟨x,trE A.val A.property x hx⟩ ((mem _ A).mpr hx))
    obtain_dep ⟨x,hx,min⟩ := iso.well_founded_l kp A.val sub₀ (ne.elim fun y hy => ⟨y.val,(mem y A).mp hy⟩)
    let x₀ : N.Domain := ⟨x,trE A.val A.property x hx⟩
    exact ⟨x₀,(mem x₀ A).mpr hx,fun y hy yx => min y.val ((mem y A).mp hy) ((entry y x₀ B₀).mp yx)⟩
  have ext : Wc_ext_d C₀ B₀ := by
    intro a ha b hb same
    apply inj (iso.extensional_l Z.1 a.val ((mem a C₀).mp ha) b.val ((mem b C₀).mp hb) ?_)
    intro x hx
    let x₀ : N.Domain := ⟨x,trE C cE x hx⟩
    exact (entry x₀ a B₀).symm.trans ((same x₀ ((mem x₀ C₀).mpr hx)).trans (entry x₀ b B₀))
  obtain_dep ⟨D,g,out⟩ := wc_iso_exists_l kE sep wf ext
  let ρ : Env N 4 := ⟨fun i => [C₀,B₀,D,g].get i,fun _ => C₀⟩
  have actual : Wc_iso_d C B D.val g.val :=
    (wc_iso_sat_l Z.1 (image_env_l v ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((smem_delta_image_l I srcE trE (wc_iso_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp
        ((wc_iso_sat_l kE.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr out))
  exact ⟨actual.unique_l Z iso ▸ D.property,actual.graph_unique_l Z iso ▸ g.property⟩

/-- 已在加强模型中的末腿像经内坍塌，精确恢复原传递行和它的实际末腿。 -/
theorem co_strength_range_collapse_l {ω a Y T b W V s e E L C : M.Domain}
    (hw : M.IsOmega ω) (trY : M.TransitiveSet Y) (row : Smem_d I a Y T)
    (last : Smem_d I b W V) (tail : Smap_d I ω a b Y W s)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := L) srcE.1.2.1))
    (cE : M.mem C E) (range : M.IsRangeOf I C s) :
    M.mem Y E ∧ M.mem s E ∧ ∃ B h, M.mem B E ∧ M.mem h E ∧
      Rd_fun_d .mem C C C B ∧ Wc_iso_d C B Y h ∧ ∀ x y, Rd_entry_d y x h ↔ Rd_entry_d x y s := by
  have close := il_kp_rudimentary_l Z srcE trE kE
  obtain_dep ⟨B,rel⟩ := rd_fun_exists_l kp .mem C C C
  have bE := close .mem C C C cE cE cE B rel
  have edge x y : Rd_entry_d x y B ↔ M.mem x C ∧ M.mem y C ∧ M.mem x y := by
    constructor
    · rintro ⟨p,hp,pB⟩
      obtain_dep ⟨v,w,vC,wC,vw,pvw⟩ := (rel p).mp pB
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pvw hp
      exact ⟨vC,wC,vw⟩
    · rintro ⟨xC,yC,xy⟩
      obtain_dep ⟨p,hp⟩ := (I).total x y
      exact ⟨p,hp,(rel p).mpr ⟨x,y,xC,yC,xy,hp⟩⟩
  have fn : M.IsSetFunctionFromTo I s Y C :=
    ⟨tail.1.1.1,tail.1.1.2.1,fun x hx => by
      obtain_dep ⟨y,_,xy⟩ := tail.1.1.2.2 x hx
      exact ⟨y,(range y).mpr ⟨x,xy⟩,xy⟩⟩
  have bij : M.IsSetBijectionFromTo I s Y C :=
    ⟨⟨fn,tail.1.2⟩,fun y hy => ((range y).mp hy).imp fun x xy => ⟨fn.input_mem_of_pairMember xy,xy⟩⟩
  obtain_dep ⟨f,fb,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have iso : Wc_iso_d C B Y f :=
    ⟨trY,fn0_of_function_l kp fb.1.1,fb.2,fun x _ y _ v _ => fb.1.2 x y v,
      fun x xC y yC a _ b _ xa yb => (edge x y).trans
        ((and_iff_right xC).trans ((and_iff_right yC).trans
          (tail.member_l I Z hw row last ((inv x a).mp xa) ((inv y b).mp yb)).symm))⟩
  obtain_dep ⟨yE,fE⟩ := co_owned_collapse_l Z trE srcE kE sep cE bE iso
  obtain_dep ⟨P,pairs⟩ := rd_fun_exists_l kp .prod Y C C
  have pE := close .prod Y C C yE cE cE P pairs
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (rd_entry0_m .newest (.bound 1) (.bound 5))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))) }
  let ρ : Env M 3 := ⟨fun i => [Y,C,f].get i,fun _ => f⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ x, M.mem x Y ∧ ∃ y, M.mem y C ∧ KPair_d M p x y ∧ Rd_entry_d y x f := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨g,gE,cut⟩ := il_delta_separate_l Z srcE trE kE φ ρ
    (Fin.cases yE (Fin.cases cE (Fin.cases fE (fun i => Fin.elim0 i)))) pE
  have eq : g = s := Z.1.eq_of_same_members g s fun p => by
    constructor
    · intro pg
      obtain_dep ⟨x,_,y,_,pxy,yx⟩ := (sat p).mp ((cut p).mp pg).2
      obtain_dep ⟨q,qxy,qs⟩ := (inv y x).mp yx
      exact kpair_unique_l M Z.1 qxy pxy ▸ qs
    · intro ps
      obtain_dep ⟨x,y,pxy⟩ := fn.1.1 p ps
      have xy : Rd_entry_d x y s := ⟨p,pxy,ps⟩
      have xY := fn.input_mem_of_pairMember xy
      have yC := fn.output_mem_of_pairMember xy
      exact (cut p).mpr ⟨(pairs p).mpr ⟨x,y,xY,yC,pxy⟩,
        (sat p).mpr ⟨x,xY,y,yC,pxy,(inv y x).mpr xy⟩⟩
  exact_pack ⟨yE,eq ▸ gE,B,f,bE,fE,rel,iso,fun x y => inv y x⟩

/-- 两个相邻末腿像之间的后继运算只使用末载体和末临界点。
    用于求值的旧临界点是前一像集在末临界点下的截面。 -/
theorem co_strength_image_next_l {ω κ D c R P H J a Y T k b W V s r A B Θ : M.Domain}
    (hw : M.IsOmega ω) (root : Co_row_d Z ω c D R κ J P)
    (trY : M.TransitiveSet Y) (dst : Smem_d I a Y T) (step : Il_succ_d I ω c D R κ J H a Y T k)
    (trW : M.TransitiveSet W) (last : Smem_d I b W V) (tail : Smap_d I ω a b Y W s)
    (fixed : Rd_entry_d κ κ s) (comp : It_comp_d k s r)
    (κΘ : Rd_entry_d κ Θ r) (low : ∀ x, M.mem x κ → Rd_entry_d x x r)
    (before : M.IsRangeOf I A r) (after : M.IsRangeOf I B s) :
    M.mem κ Θ ∧ (∀ x, M.mem x κ ↔ M.mem x A ∧ M.mem x Θ) ∧
      ∀ y, M.mem y B ↔ ∃ F, M.mem F A ∧ Sfun_d W Θ F ∧ Rd_entry_d κ y F := by
  obtain_dep ⟨r₀,rm,c₀⟩ := it_comp_elementary_l Z (step.arrow_l Z).2 tail
  have map := It_comp_d.unique_l Z.1 c₀ comp ▸ rm
  obtain_dep ⟨κ',kκ',lt,_,_,_⟩ := co_succ_seed_l Z hw root.transitive root.model root.kp
    root.kappa_mem root.power_mem root.ideal_mem root.limit root.theory root.power root.bounded
    root.ideal root.normal trY dst step
  obtain_dep ⟨v,κv,vΘ⟩ := (comp.2 κ Θ).mp κΘ
  have veq := (step.arrow_l Z).2.1.1.1.2 κ v κ' κv kκ'
  have ltΘ := (tail.member_l I Z hw dst last fixed (veq ▸ vΘ)).mp lt
  have cut x : M.mem x κ ↔ M.mem x A ∧ M.mem x Θ := by
    constructor
    · intro xκ
      exact ⟨(before x).mpr ⟨x,low x xκ⟩,(map.member_l I Z hw root.model last (low x xκ) κΘ).mp xκ⟩
    · rintro ⟨xA,xΘ⟩
      obtain_dep ⟨u,ux⟩ := (before x).mp xA
      have uκ := (map.member_l I Z hw root.model last ux κΘ).mpr xΘ
      exact (map.1.1.1.2 u u x (low u uκ) ux) ▸ uκ
  let N := smdl_structure_l I (R := R) root.model.1.2.1
  let U := smdl_structure_l I (R := V) last.1.2.1
  have kW := map.native_models_l Z hw root.model.1 last.1 root.kp
  have reflect {f F} (fF : Rd_entry_d f F r) : Sfun_d D κ f ↔ Sfun_d W Θ F := by
    let c : N.Domain := ⟨κ,root.kappa_mem⟩
    let f₀ : N.Domain := ⟨f,map.1.1.input_mem_of_pairMember fF⟩
    let d : U.Domain := ⟨Θ,map.1.1.output_mem_of_pairMember κΘ⟩
    let F₀ : U.Domain := ⟨F,map.1.1.output_mem_of_pairMember fF⟩
    let ρ : Env N 2 := ⟨Fin.cases c (fun _ => f₀),fun _ => f₀⟩
    let η : Env U 2 := ⟨Fin.cases d (fun _ => F₀),fun _ => F₀⟩
    let φ : Formula 1 2 := .existsE (fn0_m (.bound 1) .newest (.bound 2))
    have read₀ : Formula.satisfies ρ φ ↔ ∃ C, Fn0_d c C f₀ := by
      simp only [schema_read, φ,Formula.satisfies_exists_iff,fn0_sat_l root.kp.1]
      rfl
    have read₁ : Formula.satisfies η φ ↔ ∃ C, Fn0_d d C F₀ := by
      simp only [schema_read, φ,Formula.satisfies_exists_iff,fn0_sat_l kW.1]
      rfl
    have first := (rf_fun_native_l I root.model.1.2.1 root.kp.1 c f₀).symm.trans
      (rf_fun_mem_l I Z.1 root.transitive root.model root.kappa_mem)
    have second := (rf_fun_native_l I last.1.2.1 kW.1 d F₀).symm.trans
      (rf_fun_mem_l I Z.1 trW last d.property)
    exact first.symm.trans (read₀.symm.trans
      ((smap_source_l I Z hw root.model.1 last.1 map φ (fn0_m_freeClosed _ _ _ rfl rfl rfl)
        ρ η (Fin.cases κΘ (fun _ => fF))).trans (read₁.trans second)))
  have values := co_succ_terminal_range_l Z hw root.transitive root.model root.kp root.kappa_mem
    root.power_mem root.ideal_mem root.limit root.theory root.uniform root.power root.bounded
    root.ideal root.normal trY dst step trW last tail fixed comp
  refine ⟨ltΘ,cut,fun y => (after y).trans ((values y).trans ⟨?_,?_⟩)⟩
  · rintro ⟨f,F,ff,fF,fy⟩
    exact ⟨F,(before F).mpr ⟨f,fF⟩,(reflect fF).mp ff,fy⟩
  · rintro ⟨F,FA,ff,fy⟩
    obtain_dep ⟨f,fF⟩ := (before F).mp FA
    exact ⟨f,F,(reflect fF).mpr ff,fF,fy⟩

/-- 原图的极限满覆盖精确决定该行到同一末模型的值域。 -/
theorem co_strength_limit_image_l {ω α T Q G i l a Y S b W V s : M.Domain}
    (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ j k, M.mem k α → M.mem j k → Rd_entry_d j k T)
    (limits : Il_input_limits_d Z α Q G) (hi : M.mem i α) (lim : M.IsLimitOrdinal i)
    (ia : Rd_entry_d i a Q) (row : Smdl_d I a Y S)
    (lb : Rd_entry_d l b Q) (last : Smdl_d I b W V) (is : It_map_d G i l s) :
    ∀ y, (∃ v, Rd_entry_d v y s) ↔ ∃ j, M.mem j i ∧ ∃ f x, It_map_d G j l f ∧ Rd_entry_d x y f := by
  have tail := diag.elementary i l s a Y S b W V is ia lb row last
  intro y
  constructor
  · rintro ⟨v,vy⟩
    obtain_dep ⟨j,ji,g,x,jg,xv⟩ := limits i a Y S hi lim ia row v (tail.1.1.input_mem_of_pairMember vy)
    obtain_dep ⟨f,jf⟩ := diag.map_l Z (diag.order.trans j i l (diag.map_bound_l Z jg) (diag.map_bound_l Z is))
    exact_pack ⟨j,ji,f,x,jf,diag.comp j i l g s f jg is jf x v y xv vy⟩
  · rintro ⟨j,ji,f,x,jf,xy⟩
    obtain_dep ⟨g,jg⟩ := diag.map_l Z (linear j i hi ji)
    obtain_dep ⟨d,X,R,jd,source⟩ := diag.model_l Z (diag.order.ordinal.transitive i hi j ji)
    have m := diag.elementary j i g d X R a Y S jg jd ia source row
    have n := diag.elementary j l f d X R b W V jf jd lb source last
    obtain_dep ⟨v,vY,xv⟩ := m.1.1.2.2 x (n.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨y',_,vy⟩ := tail.1.1.2.2 v vY
    exact ⟨v,(n.1.1.1.2 x y' y (diag.comp j i l g s f jg is jf x v y' xv vy) xy) ▸ vy⟩

/-- 在极限阶段，先前末腿像表的值域之并恰为该行的末腿像。
    一旦前缀表在加强模型中，极限像、原传递行和原末腿均在其中。 -/
theorem co_strength_limit_inside_l {ω α T Q G i l a Y S b W V s F e E L : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ j k, M.mem k α → M.mem j k → Rd_entry_d j k T)
    (limits : Il_input_limits_d Z α Q G) (hi : M.mem i α) (lim : M.IsLimitOrdinal i)
    (ia : Rd_entry_d i a Q) (trY : M.TransitiveSet Y) (row : Smem_d I a Y S)
    (lb : Rd_entry_d l b Q) (last : Smem_d I b W V) (is : It_map_d G i l s)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := L) srcE.1.2.1))
    (fE : M.mem F E) (dom : M.IsDomainOf I i F)
    (read : ∀ j D, Rd_entry_d j D F → ∀ f, It_map_d G j l f → M.IsRangeOf I D f) :
    ∃ C, M.mem C E ∧ M.IsRangeOf I C s ∧ M.mem Y E ∧ M.mem s E := by
  have close := il_kp_rudimentary_l Z srcE trE kE
  obtain_dep ⟨B,ran⟩ := rd_fun_exists_l kp .range F F F
  have bE := close .range F F F fE fE fE B ran
  obtain_dep ⟨C,un⟩ := KP.exists_union kp B
  have cE := close .union B B B bE bE bE C un
  have image := co_strength_limit_image_l Z diag linear limits hi lim ia row.1 lb last.1 is
  have range : M.IsRangeOf I C s := by
    intro y
    refine (Iff.trans ?_ (image y).symm)
    constructor
    · intro yC
      obtain_dep ⟨D,dB,yD⟩ := (un y).mp yC
      obtain_dep ⟨j,jD⟩ := (ran D).mp dB
      have ji := (dom j).mpr ⟨D,jD⟩
      obtain_dep ⟨g,jg⟩ := diag.map_l Z (linear j i hi ji)
      obtain_dep ⟨f,jf⟩ := diag.map_l Z (diag.order.trans j i l (diag.map_bound_l Z jg) (diag.map_bound_l Z is))
      obtain_dep ⟨x,xy⟩ := (read j D jD f jf y).mp yD
      exact_pack ⟨j,ji,f,x,jf,xy⟩
    · rintro ⟨j,ji,f,x,jf,xy⟩
      obtain_dep ⟨D,jD⟩ := (dom j).mp ji
      exact (un y).mpr ⟨D,(ran D).mpr ⟨j,jD⟩,(read j D jD f jf y).mpr ⟨x,xy⟩⟩
  obtain_dep ⟨yE,sE,_⟩ := co_strength_range_collapse_l Z hw trY row last
    (diag.elementary i l s a Y S b W V is ia lb row.1 last.1) trE srcE kE sep cE range
  exact ⟨C,cE,range,yE,sE⟩

/-- 完整原史的根坐标由一个内部可数传递支撑固定。将原史送入后一次迭代的末模型，
    从有界检验恢复真实后继与极限，再串接两次理想迹。 -/
theorem co_checked_strength_move_l {ω D c R E d S f W J K J₁ b X R₀ p : M.Domain}
    {v : Fin 29 → M.Domain} (hw : M.IsOmega ω) (trD : M.TransitiveSet D) (trE : M.TransitiveSet E)
    (src : Smem_d I c D R) (dst : Smem_d I d E S) (map : Smap_d I ω c d D E f) (sub : M.MemberSubset E W)
    (inside : ∀ i, M.mem (v i) D) (cert : Co_c1_cert0_d kp v) (wω : v 1 = ω)
    (root : Smdl_d I (v 25) X R₀) (kX : (smdl_structure_l I (R := R₀) root.2.1).Models KP)
    (prod : M.IsCartesianProduct I (v 17) ω ω) (ops : M.IsCartesianProduct I (v 2) ω (v 17))
    (codes : Scode_d I ω (v 3)) (support : M.TransitiveSet (v 28))
    (pins : ∀ i : Fin 9, M.mem (co_fixed_slots_l v i) (v 28)) (pB : M.mem p (v 28))
    (inj : ∃ g, M.mem g D ∧ M.IsSetInjectionFromTo I g (v 28) ω)
    (jJ : Rd_entry_d J K f) (ab : Rd_entry_d (v 27) b f)
    (low : Co_ns_trace0_d (v 24) (v 21) J) (high : Co_ns_trace0_d K E J₁) :
    Kh_counted_in_d W ω p ∧ ∃ j, Rd_entry_d (v 23) j f ∧
      Co_strength_at_root_d Z ω (v 8) (v 25) (v 9) (v 10) (v 26) W J₁ b j := by
  obtain ⟨w,img⟩ := Classical.axiomOfChoice (fun i => by
    obtain_dep ⟨y,_,h⟩ := map.1.1.2.2 (v i) (inside i)
    exact (show ∃ y, Rd_entry_d (v i) y f from ⟨y,h⟩))
  obtain_dep ⟨g,gD,hg⟩ := inj
  have wD : M.mem ω D := wω ▸ inside 1
  obtain_dep ⟨bb,fix,h,hE,hh⟩ := map.countable_fixed_l Z hw trD trE src dst wD (inside 28) support gD hg
  have pin {i : Fin 29} {j : Fin 9} (eq : v i = co_fixed_slots_l v j) : w i = v i :=
    map.1.1.1.2 _ _ _ (img i) (fix _ (eq.symm ▸ pins j))
  have ew : w 1 = ω := (pin (j := 0) rfl).trans wω
  have ep : w 17 = v 17 := pin (j := 1) rfl
  have el : w 2 = v 2 := pin (j := 2) rfl
  have eC : w 3 = v 3 := pin (j := 3) rfl
  have ez : w 8 = v 8 := pin (j := 4) rfl
  have ec : w 25 = v 25 := pin (j := 5) rfl
  have ek : w 9 = v 9 := pin (j := 6) rfl
  have eJ : w 10 = v 10 := pin (j := 7) rfl
  have ea : w 26 = v 26 := pin (j := 8) rfl
  have eb := map.1.1.1.2 _ _ _ (img 27) ab
  let ρ : Env M 29 := ⟨v,fun _ => v 0⟩
  let η : Env M 29 := ⟨w,fun _ => w 0⟩
  let t : Fin 29 → Term 29 := .bound
  have wcert := (co_c1_cert0_sat_l kp η t).mp
    ((smap_delta_l I Z hw trD trE src dst map (co_c1_cert0_m t) (co_c1_cert0_m_freeClosed _ (fun _ => rfl))
      (co_c1_cert0_delta_l t) ρ η img).mp ((co_c1_cert0_sat_l kp ρ t).mpr cert))
  obtain_dep ⟨succ,zr,last,m,edge,_,jJ',par,_⟩ := wcert.2
  have zr' : Rd_entry_d (w 8) (v 25) (w 6) := ec ▸ zr
  have hw' : M.IsOmega (w 1) := ew.symm ▸ hw
  have p' : M.IsCartesianProduct I (w 17) (w 1) (w 1) := by simpa only [ew,ep] using prod
  have l' : M.IsCartesianProduct I (w 2) (w 1) (w 17) := by simpa only [ew,ep,el] using ops
  have C' : Scode_d I (w 1) (w 3) := by simpa only [ew,eC] using codes
  obtain_dep ⟨diag,lin,steps,limits⟩ := wcert.1.read_l Z hw' zr' root kX p' l' C'
  obtain_dep ⟨trY,y⟩ := (co_member0_iff_l kp).mp m
  have jW := sub _ (map.1.1.output_mem_of_pairMember (img 23))
  have yE := map.1.1.output_mem_of_pairMember (img 21)
  let ξ : Env M 3 := ⟨fun i => [v 24,v 21,J].get i,fun _ => J⟩
  let τ : Env M 3 := ⟨fun i => [w 24,w 21,K].get i,fun _ => K⟩
  have low' := (co_ns_trace0_sat_l τ (.bound 0) (.bound 1) (.bound 2)).mp
    ((smap_delta_l I Z hw trD trE src dst map (co_ns_trace0_m (.bound 0) (.bound 1) (.bound 2))
      (co_ns_trace0_m_freeClosed _ _ _ rfl rfl rfl) (co_ns_trace0_delta_l ..) ξ τ
      (Fin.cases (img 24) (Fin.cases (img 21) (Fin.cases jJ (fun i => Fin.elim0 i))))).mp
      ((co_ns_trace0_sat_l ξ (.bound 0) (.bound 1) (.bound 2)).mpr low))
  have trace : Co_ns_trace0_d (w 24) (w 21) J₁ :=
    ⟨fun a ha => let h := low'.1 a ha; ⟨h.1,(high.1 a h.2).2⟩,
      fun a ay aJ => low'.2 a ay (high.2 a (trE _ yE _ ay) aJ)⟩
  refine_pack ⟨⟨v 28,sub _ (map.1.1.output_mem_of_pairMember bb),h,sub _ hE,support,pB,
    fn0_of_function_l kp hh.1,fun x _ y _ n _ xn yn => hh.2 x y n xn yn⟩,
    w 23,img 23,w 4,w 5,w 6,w 7,w 11,w 18,w 20,w 21,w 22,w 24,succ,ew ▸ diag,lin,ez ▸ zr',?_,limits,
    last,trY,y,ez ▸ it_map0_iff_l.mp edge,jW,sub _ yE,ea ▸ eb ▸ par,eJ ▸ jJ',trace⟩
  exact ew ▸ ez ▸ ek ▸ eJ ▸ steps

end YesMetaZFC.SetTheory.Pmax
