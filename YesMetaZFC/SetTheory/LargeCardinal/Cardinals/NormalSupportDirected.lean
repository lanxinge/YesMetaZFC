import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportComponent
import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative

/-! # 原商中各有限支撑分量的实际定向图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_support_subset_d / nm_support_subset_m (q A B) in M :=
  ⟪∀ x, x ∈ B ↔ ∃ t, Nm_supported_d(A,t) ∧ esp_entry(t,x,q)⟫

theorem nm_support_subset_l {A R E q C T s : M.Domain} (quot : Nm_quotient_d Z A R E q C T) :
    ∃ H, Nm_support_subset_d q s H := by
  let η : Env M 2 := ⟨Fin.cases s (fun _ => q),fun _ => q⟩
  let ψ : UnarySchema 2 := {code := closedₛ .existsE (.conj
    (nm_supported_m (.bound 2) .newest) (rd_entry0_m .newest (.bound 1) (.bound 3)))}
  obtain_dep ⟨H,sep⟩ := ZF.separation_exists_d Z ψ η C
  refine ⟨H,fun x => (sep x).trans ?_⟩
  have read : ψ.denote η x ↔ ∃ t, Nm_supported_d s t ∧ Rd_entry_d t x q := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,nm_supported_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  exact ⟨fun h => read.mp h.2,fun ⟨t,ht,tx⟩ => ⟨(quot.projection.function.bound_l tx).2,read.mpr ⟨t,ht,tx⟩⟩⟩

private theorem nm_support_subset_mono_l {q A B H K : M.Domain}
    (h : Nm_support_subset_d q A H) (k : Nm_support_subset_d q B K) (sub : M.MemberSubset A B) : M.MemberSubset H K := by
  intro x hx
  obtain_dep ⟨t,⟨f,s,ts,covers⟩,tx⟩ := (h x).mp hx
  exact (k x).mpr ⟨t,⟨f,s,ts,fun i a ia => sub a (covers i a ia)⟩,tx⟩

noncomputable def Nm_finite_system_d (ω ℓ q C T J L B p F V e : M.Domain) : Prop :=
      Di_system_d J L B p F V ∧ Di_limit_d B p F V e C T ∧
      (∀ H, M.mem H J ↔ ∃ s, Finite_d I ω s ∧ M.MemberSubset s ℓ ∧ Nm_support_subset_d q s H) ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i J ∧ M.mem j J ∧ M.MemberSubset i j) ∧
      (∀ i x, (∃ a, Rd_entry_d a i p ∧ Rd_entry_d a x e) ↔ M.mem i J ∧ M.mem x i) ∧
      (∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a x e → Rd_entry_d b y e →
        (Rd_entry_d a b F ↔ Rd_entry_d i j L ∧ x = y)) ∧
      ∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a x e → Rd_entry_d b y e →
        (Rd_entry_d a b V ↔ i = j ∧ Rd_entry_d x y T)

noncomputable def Nm_finite_limit_d (ω ℓ q C T : M.Domain) : Prop :=
  ∃ J L B p F V e, Nm_finite_system_d Z ω ℓ q C T J L B p F V e

noncomputable def Nm_finite_elem_d (ω ℓ q C T : M.Domain) : Prop :=
  ∃ J L B p F V e, Nm_finite_system_d Z ω ℓ q C T J L B p F V e ∧ Di_elementary_d I ω L B p F V

/-- 所有内部有限支撑的像形成实际定向集合族。沿原商投影连接各分量，
所得定向图的直接极限就是原商，适用于任意序数长度。 -/
theorem nm_support_finite_limit_l {ω ℓ G A R E q C T : M.Domain} (hw : M.IsOmega ω)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t) (quot : Nm_quotient_d Z A R E q C T) :
    Nm_finite_limit_d Z ω ℓ q C T := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet Z ℓ
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let φ : UnarySchema 1 := {code := closedₛ finite_m kpair_convention_l (.bound 1) .newest}
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z φ ρ P
  have small s : M.mem s D ↔ Finite_d I ω s ∧ M.MemberSubset s ℓ :=
    (sep s).trans ((and_congr (hP s) (readₛ finite_sat_l I Z.1 ..)).trans and_comm)
  let η : Env M 1 := ⟨fun _ => q,fun _ => q⟩
  let ψ : BinarySchema 1 := {code := closedₛ nm_support_subset_m (.bound 2) (.bound 1) .newest}
  have read s H : ψ.denote η s H ↔ Nm_support_subset_d q s H := readₛ nm_support_subset_sat_l Z.1 ..
  have has s : ∃ H, Nm_support_subset_d q s H := nm_support_subset_l Z quot
  obtain_dep ⟨J,family⟩ := ZF.exists_functionalImageOn Z ψ η D
    (fun s _ => (has s).imp fun H h => (read s H).mpr h) (fun s _ i j hi hj =>
      Z.1.eq_of_same_members i j fun x => (((read s i).mp hi) x).trans (((read s j).mp hj) x).symm)
  have support H : M.mem H J ↔ ∃ s, Finite_d I ω s ∧ M.MemberSubset s ℓ ∧ Nm_support_subset_d q s H :=
    (family H).trans (exists_congr fun s => (and_congr (small s) (read s H)).trans and_assoc)
  have bounds i (hi : M.mem i J) : M.MemberSubset i C := by
    obtain_dep ⟨s,_,_,read⟩ := (support i).mp hi
    intro x hx
    obtain_dep ⟨t,_,tx⟩ := (read x).mp hx
    exact (quot.projection.function.bound_l tx).2
  have directed i j (hi : M.mem i J) (hj : M.mem j J) : ∃ k, M.mem k J ∧ M.MemberSubset i k ∧ M.MemberSubset j k := by
    obtain_dep ⟨s,fs,sl,si⟩ := (support i).mp hi
    obtain_dep ⟨t,ft,tl,tj⟩ := (support j).mp hj
    obtain_dep ⟨u,un⟩ := KP.exists_unionOfTwo kp s t
    obtain_dep ⟨k,uk⟩ := has u
    exact ⟨k,(support k).mpr ⟨u,ZF.finite_union_l I Z hw fs ft un,fun x hx => ((un x).mp hx).elim (sl x) (tl x),uk⟩,
      nm_support_subset_mono_l si uk (fun a ha => (un a).mpr (Or.inl ha)),
      nm_support_subset_mono_l tj uk (fun a ha => (un a).mpr (Or.inr ha))⟩
  obtain_dep ⟨L,B,p,F,V,_,_,_,_,sys,_,_,_,_,order,tags,_,e,fe,tag,move,rel,_⟩ := di_union_l Z bounds directed quot.wf
  have stage i x : (∃ a, Rd_entry_d a i p ∧ Rd_entry_d a x e) ↔ M.mem i J ∧ M.mem x i := by
    constructor
    · rintro ⟨a,ai,ax⟩
      obtain_dep ⟨j,hj,y,hy,ay⟩ := (tags a).mp (sys.index.bound_l ai).1
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ay (tag a i x ai ax)
      exact ⟨hj,hy⟩
    · rintro ⟨hi,hx⟩
      obtain_dep ⟨a,ax⟩ := (I).total i x
      have ha := (tags a).mpr ⟨i,hi,x,hx,ax⟩
      obtain_dep ⟨j,_,aj⟩ := sys.index.2.1 a ha
      obtain_dep ⟨y,_,ay⟩ := fe.2.1 a ha
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ax (tag a j y aj ay)
      exact ⟨a,aj,ay⟩
  have coverage x : M.mem x C ↔ ∃ a, Rd_entry_d a x e := by
    refine ⟨?_,fun ⟨a,ax⟩ => (fe.bound_l ax).2⟩
    intro hx
    obtain_dep ⟨t,tx⟩ := (quot.projection.range x).mp hx
    have term := (terms t).mp (quot.projection.function.bound_l tx).1
    have ⟨f,v,_,tv,_⟩ := term
    obtain_dep ⟨s,fs,sl,ran⟩ := nm_term_support_l Z hw term tv
    obtain_dep ⟨i,read⟩ := has s
    obtain_dep ⟨a,_,ax⟩ := (stage i x).mpr ⟨(support i).mpr ⟨s,fs,sl,read⟩,
      (read x).mpr ⟨t,⟨f,v,tv,fun i a ia => (ran a).mpr ⟨i,ia⟩⟩,tx⟩⟩
    exact ⟨a,ax⟩
  exact_pack ⟨J,L,B,p,F,V,e,sys,di_cone_limit_l sys fe coverage move rel quot.relation.2 quot.relation.1,
    support,order,stage,move,rel⟩

/-- 同一极限像上的两张单射给出分量间的精确比较双射。 -/
theorem nm_stage_iso_l
    {ω J L B p F V e C T H d Y K c' C' T' j : M.Domain} (hw : M.IsOmega ω)
    (sys : Di_system_d J L B p F V) (lim : Di_limit_d B p F V e C T)
    (stage : Di_stage_d I B p V H d Y K) (model : Smdl_d I c' C' T')
    (inj : M.IsSetInjectionFromTo I j C' C)
    (atoms : ∀ a b c d, Rd_entry_d a c j → Rd_entry_d b d j → (Rd_entry_d a b T' ↔ Rd_entry_d c d T))
    (range : ∀ x, (∃ a, Rd_entry_d a x j) ↔ ∃ b, Rd_entry_d b H p ∧ Rd_entry_d b x e) :
    ∃ i, M.IsSetBijectionFromTo I i C' Y ∧ Smap_d I ω c' d C' Y i ∧
      ∀ a b x, Rd_entry_d a b i → Rd_entry_d b x e → Rd_entry_d a x j := by
  obtain_dep ⟨k,ik,proj,rel⟩ := di_projection_l Z sys lim stage
  have same x : (∃ a, Rd_entry_d a x j) ↔ ∃ a, Rd_entry_d a x k := by
    refine (range x).trans ?_
    exact exists_congr fun a => ⟨fun ⟨ah,ax⟩ => (proj a x).mpr ⟨(stage.2.1 a).mpr ⟨(sys.index.bound_l ah).1,ah⟩,ax⟩,
      fun ax => ⟨((stage.2.1 a).mp ((proj a x).mp ax).1).2,((proj a x).mp ax).2⟩⟩
  let ρ : Env M 2 := (⟨fun _ => j,fun _ => j⟩ : Env M 1).push k
  let φ : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 3)))}
  have sat a b : φ.denote ρ a b ↔ ∃ x, Rd_entry_d a x j ∧ Rd_entry_d b x k := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨i,fi,tab⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := C') (target := Y) (by
    intro a ha
    obtain_dep ⟨x,_,ax⟩ := inj.1.2.2 a ha
    obtain_dep ⟨b,bx⟩ := (same x).mp ⟨a,ax⟩
    exact ⟨b,(sat a b).mpr ⟨x,ax,bx⟩⟩) (by
    intro a _ b c ab ac
    obtain_dep ⟨x,ax,bx⟩ := (sat a b).mp ab
    obtain_dep ⟨y,ay,cy⟩ := (sat a c).mp ac
    exact ik.2 b c x bx ((inj.1.1.2 a x y ax ay).symm ▸ cy))
    (fun a b _ ab => ik.1.input_mem_of_pairMember ((sat a b).mp ab).choose_spec.2)
  have table a b : Rd_entry_d a b i ↔ ∃ x, Rd_entry_d a x j ∧ Rd_entry_d b x k :=
    (tab a b).trans ⟨fun h => (sat a b).mp h.2,fun h =>
      ⟨inj.1.input_mem_of_pairMember h.choose_spec.1,(sat a b).mpr h⟩⟩
  have bi : M.IsSetBijectionFromTo I i C' Y := ⟨⟨fi,fun a b y ay by₀ => by
    obtain_dep ⟨u,au,yu⟩ := (table a y).mp ay
    obtain_dep ⟨v,bv,yv⟩ := (table b y).mp by₀
    exact inj.2 a b u au ((ik.1.1.2 y u v yu yv).symm ▸ bv)⟩,fun b hb => by
    obtain_dep ⟨x,_,bx⟩ := ik.1.2.2 b hb
    obtain_dep ⟨a,ax⟩ := (same x).mpr ⟨b,bx⟩
    exact ⟨a,inj.1.input_mem_of_pairMember ax,(table a b).mpr ⟨x,ax,bx⟩⟩⟩
  have elem := smap_of_iso_l I Z hw model stage.1 bi (fun a b x y ax by₀ => by
    obtain_dep ⟨u,au,xu⟩ := (table a x).mp ax
    obtain_dep ⟨v,bv,yv⟩ := (table b y).mp by₀
    exact (atoms a b u v au bv).trans (rel x y u v xu yv).symm)
  refine ⟨i,bi,elem,fun a b x ab bx => ?_⟩
  obtain_dep ⟨y,ay,by₀⟩ := (table a b).mp ab
  have eq := ik.1.1.2 b y x by₀ ((proj b x).mpr ⟨fi.output_mem_of_pairMember ab,bx⟩)
  exact eq ▸ ay

/-- 定向图的实际分量与给定支撑上的有限幂约化幂同构。
用两张图在原商中的同一像确定这张同构。 -/
theorem nm_support_stage_model_l
    {ω κ ℓ U S G X R c A E q C T E₀ R₀ A₀ J L B p F V e H d Y K b : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (source : Smem_d I c X R) (hb : M.mem b X)
    (terms : ∀ t, M.mem t A₀ ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u R₀ ↔ M.mem t A₀ ∧ M.mem u A₀ ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (diag : ∀ x y, Rd_entry_d x y E₀ ↔ M.mem x X ∧ x = y)
    (eqv : ∀ t u, Rd_entry_d t u E ↔ M.mem t A₀ ∧ M.mem u A₀ ∧ Nm_cmp_d Z U E₀ t u)
    (quot : Nm_quotient_d Z A₀ R₀ E q C T) (finite : Finite_d I ω A) (aℓ : M.MemberSubset A ℓ)
    (hH : M.mem H J) (read : Nm_support_subset_d q A H)
    (sys : Di_system_d J L B p F V) (lim : Di_limit_d B p F V e C T)
    (row : ∀ i x, (∃ a, Rd_entry_d a i p ∧ Rd_entry_d a x e) ↔ M.mem i J ∧ M.mem x i)
    (stage : Di_stage_d I B p V H d Y K) :
    ∃ n f D W G' c' p' C' T' j i, M.mem n ω ∧ M.IsSetBijectionFromTo I f n A ∧
      M.IsIncreasingOrdinalSequence I f n ∧ (∀ s, M.mem s D ↔ Fn0_d n κ s) ∧ Nm_power_d Z n D U W ∧
      M.IsFunctionSpace I G' D X ∧ Rp_model_d I D X W R c' G' p' C' T' ∧
      M.IsSetInjectionFromTo I j C' C ∧ (∀ a x, Rd_entry_d a x j ↔ Nm_component_graph_d κ A f D p' q a x) ∧
      M.IsSetBijectionFromTo I i C' Y ∧ Smap_d I ω c' d C' Y i ∧
      ∀ a b x, Rd_entry_d a b i → Rd_entry_d b x e → Rd_entry_d a x j := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨n,f,hn,fb,inc⟩ := nm_support_order_l Z hw hℓ finite aℓ
  obtain_dep ⟨D,hd⟩ := ZF.exists_functionSpace Z I n κ
  have full s := (hd s).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  obtain_dep ⟨W,pow⟩ := nm_power_exists_l Z (n := n) (D := D) (U := U)
  have ultra := nm_power_ultra_l Z hw hκ wκ measure hn full pow
  obtain_dep ⟨G',ff⟩ := ZF.exists_functionSpace Z I D X
  obtain_dep ⟨g,fg,_⟩ := ZF.exists_constantFunction Z I (source := D) hb
  obtain_dep ⟨c',p',C',T',model⟩ := rp_model_exists_l I Z ultra.1.base_l
    (fun f hf => fn0_of_function_l kp ((ff f).mp hf)) ⟨g,(ff g).mpr fg⟩ R
  obtain_dep ⟨j,inj,chart,atoms,range⟩ := nm_component_embedding_l Z hw hκ wκ hℓ measure space funs
    hn fb inc aℓ full pow hb ff model terms edge diag eqv source.2 quot
  obtain_dep ⟨i,bi,elem,move⟩ := nm_stage_iso_l Z hw sys lim stage model.code inj atoms
    (fun x => (range x).trans ((exists_congr fun _ => and_comm).trans ((read x).symm.trans
      ((and_iff_right hH).symm.trans (row H x).symm))))
  exact_pack ⟨n,f,D,W,G',c',p',C',T',j,i,hn,fb,inc,full,pow,ff,model,inj,chart,bi,elem,move⟩

/-- 在预先指定的有限坐标图上，真实有限幂到原商的代表映射是完整初等的。
这允许后继处使用同一张旧坐标图及其加末坐标的扩张。 -/
theorem nm_component_cone_l
    {ω κ ℓ U S G X R c A E q C T E₀ R₀ A₀ n f D W G' c' p' C' T' d : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (source : Smem_d I c X R) (hn : M.mem n ω) (bf : M.IsSetBijectionFromTo I f n A)
    (inc : M.IsIncreasingOrdinalSequence I f n) (aℓ : M.MemberSubset A ℓ)
    (full : ∀ s, M.mem s D ↔ Fn0_d n κ s) (pow : Nm_power_d Z n D U W)
    (ff : M.IsFunctionSpace I G' D X) (model : Rp_model_d I D X W R c' G' p' C' T')
    (terms : ∀ t, M.mem t A₀ ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u R₀ ↔ M.mem t A₀ ∧ M.mem u A₀ ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (diag : ∀ x y, Rd_entry_d x y E₀ ↔ M.mem x X ∧ x = y)
    (eqv : ∀ t u, Rd_entry_d t u E ↔ M.mem t A₀ ∧ M.mem u A₀ ∧ Nm_cmp_d Z U E₀ t u)
    (quot : Nm_quotient_d Z A₀ R₀ E q C T) (target : Smdl_d I d C T) (finite : Nm_finite_elem_d Z ω ℓ q C T) :
    ∃ j, Smap_d I ω c' d C' C j ∧
      (∀ a x, Rd_entry_d a x j ↔ Nm_component_graph_d κ A f D p' q a x) ∧
      ∀ x, (∃ a, Rd_entry_d a x j) ↔ ∃ t, Rd_entry_d t x q ∧ Nm_supported_d A t := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨J,L,B,p,F,V,e,⟨sys,lim,carriers,_,row,_,_⟩,elm⟩ := finite
  obtain_dep ⟨H,read⟩ := nm_support_subset_l Z quot (s := A)
  obtain_dep ⟨b,hb⟩ := source.1.2.1
  obtain_dep ⟨j,inj,chart,atoms,range⟩ := nm_component_embedding_l Z hw hκ wκ hℓ measure space funs
    hn bf inc aℓ full pow hb ff model terms edge diag eqv source.2 quot
  obtain_dep ⟨v,iv⟩ := ZF.exists_inverseBijection Z I bf
  have hH := (carriers H).mpr ⟨A,⟨n,hn,v,iv.1⟩,aℓ,read⟩
  have same x := (range x).trans ((exists_congr fun _ => and_comm).trans (read x).symm)
  obtain_dep ⟨a,ha⟩ := model.code.2.1
  obtain_dep ⟨x,_,ax⟩ := inj.1.2.2 a ha
  obtain_dep ⟨b,bH,_⟩ := (row H x).mpr ⟨hH,(same x).mp ⟨a,ax⟩⟩
  obtain_dep ⟨c₀,Y,K,stage⟩ := di_stage_exists_l Z sys bH
  obtain_dep ⟨i,_,ei,move⟩ := nm_stage_iso_l Z hw sys lim stage model.code inj atoms
    (fun x => (same x).trans ((and_iff_right hH).symm.trans (row H x).symm))
  obtain_dep ⟨k,ek,table⟩ := di_elementary_limit_l Z hw sys lim elm stage target
  obtain_dep ⟨l,el,comp⟩ := smap_comp_l I Z ei ek
  have eq : l = j := (fn0_of_function_l kp el.1.1).ext_l Z.1 (fn0_of_function_l kp inj.1) (fun a ha => by
    obtain_dep ⟨x,_,ax⟩ := el.1.1.2.2 a ha
    obtain_dep ⟨_,b,ab,bx⟩ := (comp a x).mp ax
    exact ⟨x,ax,move a b x ab ((table b x).mp bx).2⟩)
  exact ⟨j,eq ▸ el,chart,range⟩

/-- 同一有限支撑定向图上的原过渡是完整初等的。
按支撑包含验证交换，再把一般分量包含分解到两支撑的并上。 -/
theorem nm_support_finite_elementary_l (hZFC : M.Models ZFC)
    {ω κ ℓ U S G X R c A E q C T E₀ R₀ J L B p F V e b : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (source : Smem_d I c X R) (hb : M.mem b X)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u R₀ ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (diag : ∀ x y, Rd_entry_d x y E₀ ↔ M.mem x X ∧ x = y)
    (eqv : ∀ t u, Rd_entry_d t u E ↔ M.mem t A ∧ M.mem u A ∧ Nm_cmp_d Z U E₀ t u)
    (quot : Nm_quotient_d Z A R₀ E q C T)
    (sys : Di_system_d J L B p F V) (lim : Di_limit_d B p F V e C T)
    (supports : ∀ H, M.mem H J ↔ ∃ s, Finite_d I ω s ∧ M.MemberSubset s ℓ ∧ Nm_support_subset_d q s H)
    (order : ∀ i j, Rd_entry_d i j L ↔ M.mem i J ∧ M.mem j J ∧ M.MemberSubset i j)
    (row : ∀ i x, (∃ a, Rd_entry_d a i p ∧ Rd_entry_d a x e) ↔ M.mem i J ∧ M.mem x i)
    (move : ∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a x e → Rd_entry_d b y e →
      (Rd_entry_d a b F ↔ Rd_entry_d i j L ∧ x = y)) : Di_elementary_d I ω L B p F V := by
  let kp := ZF.modelsKP Z
  have function {i j c d Y Z₀ R S : M.Domain} (s : Di_stage_d I B p V i c Y R) (t : Di_stage_d I B p V j d Z₀ S)
      (le : Rd_entry_d i j L) : ∃ f, M.IsSetFunctionFromTo I f Y Z₀ ∧
        ∀ a b, Rd_entry_d a b f ↔ M.mem a Y ∧ M.mem b Z₀ ∧ Rd_entry_d a b F := by
    let ρ : Env M 2 := ⟨Fin.cases F (fun _ => Z₀),fun _ => F⟩
    let φ : BinarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 2))}
    have read a b : φ.denote ρ a b ↔ M.mem b Z₀ ∧ Rd_entry_d a b F := by
      simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨f,ff,spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := Y) (target := Z₀) (by
      intro a ha
      obtain_dep ⟨b,bj,ab⟩ := sys.total a i j ((s.2.1 a).mp ha).2 le
      exact ⟨b,(read a b).mpr ⟨(t.2.1 b).mpr ⟨(sys.index.bound_l bj).1,bj⟩,ab⟩⟩) (by
      intro a _ b c ab ac
      obtain_dep ⟨hb,ab⟩ := (read a b).mp ab
      obtain_dep ⟨hc,ac⟩ := (read a c).mp ac
      exact sys.unique a b c j ((t.2.1 b).mp hb).2 ((t.2.1 c).mp hc).2 ab ac)
      (fun a b _ h => ((read a b).mp h).1)
    exact ⟨f,ff,fun a b => (spec a b).trans (and_congr_right fun _ => read a b)⟩
  have inclusion {A₀ A₁ H₀ H₁ c₀ c₁ X₀ X₁ S₀ S₁ : M.Domain}
      (fin₀ : Finite_d I ω A₀) (fin₁ : Finite_d I ω A₁) (sub : M.MemberSubset A₀ A₁)
      (sub₀ : M.MemberSubset A₀ ℓ) (sub₁ : M.MemberSubset A₁ ℓ)
      (h₀ : M.mem H₀ J) (h₁ : M.mem H₁ J) (read₀ : Nm_support_subset_d q A₀ H₀) (read₁ : Nm_support_subset_d q A₁ H₁)
      (stage₀ : Di_stage_d I B p V H₀ c₀ X₀ S₀) (stage₁ : Di_stage_d I B p V H₁ c₁ X₁ S₁) :
      ∃ f, Smap_d I ω c₀ c₁ X₀ X₁ f ∧
        ∀ a b, Rd_entry_d a b f ↔ M.mem a X₀ ∧ M.mem b X₁ ∧ Rd_entry_d a b F := by
    obtain_dep ⟨n,a,D,P,H,c',p',Y,R',i,k,hn,ba,ia,hd,hP,hH,old,ii,ai,bk,ek,ck⟩ :=
      nm_support_stage_model_l Z hw hκ wκ hℓ measure space funs source hb terms edge diag eqv quot fin₀ sub₀ h₀ read₀ sys lim row stage₀
    obtain_dep ⟨m,a',D',P',H',d',q',Y',T',j,k',hm,bb,ib,he,hQ,hJ,new,ij,aj,bk',ek',ck'⟩ :=
      nm_support_stage_model_l Z hw hκ wκ hℓ measure space funs source hb terms edge diag eqv quot fin₁ sub₁ h₁ read₁ sys lim row stage₁
    obtain ⟨Q₀,pow₀⟩ := ZF.exists_powerSet Z D
    obtain ⟨Q₁,pow₁⟩ := ZF.exists_powerSet Z D'
    obtain_dep ⟨u,eu,cu⟩ := nm_component_transition_l Z hZFC hw hκ wκ measure hn hm hℓ ba bb ia ib sub sub₁ hd he
      pow₀ pow₁ hP hQ source.1 hH hJ old new space funs terms quot.projection.function ai aj ij.1.1
    obtain_dep ⟨v,bv,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I bk
    have ev := smap_of_iso_l I Z hw stage₀.1 old.code bv (fun a b x y ax by₀ =>
      (ek.relation_l I Z hw old.code stage₀.1 ((inv a x).mp ax) ((inv b y).mp by₀)).symm)
    obtain_dep ⟨w,ew,cw⟩ := smap_comp_l I Z ev eu
    obtain_dep ⟨f,ef,cf⟩ := smap_comp_l I Z ew ek'
    have le := (order H₀ H₁).mpr ⟨h₀,h₁,nm_support_subset_mono_l read₀ read₁ sub⟩
    have forward {x y : M.Domain} (xy : Rd_entry_d x y f) : M.mem x X₀ ∧ M.mem y X₁ ∧ Rd_entry_d x y F := by
      obtain_dep ⟨hx,b,xb,by₀⟩ := (cf x y).mp xy
      obtain_dep ⟨_,a,xa,ab⟩ := (cw x b).mp xb
      have hy := ef.1.1.output_mem_of_pairMember xy
      obtain_dep ⟨z,_,xz⟩ := lim.projection.2.1 x ((stage₀.2.1 x).mp hx).1
      obtain_dep ⟨r,_,yr⟩ := lim.projection.2.1 y ((stage₁.2.1 y).mp hy).1
      have eq := cu a b z r ab (ck a x z ((inv x a).mp xa) xz) (ck' b y r by₀ yr)
      exact ⟨hx,hy,(move x y H₀ H₁ z r ((stage₀.2.1 x).mp hx).2 ((stage₁.2.1 y).mp hy).2 xz yr).mpr ⟨le,eq⟩⟩
    refine ⟨f,ef,fun x y => ⟨forward,fun ⟨hx,hy,xy⟩ => ?_⟩⟩
    obtain_dep ⟨z,hz,xz⟩ := ef.1.1.2.2 x hx
    exact sys.unique x z y H₁ ((stage₁.2.1 z).mp hz).2 ((stage₁.2.1 y).mp hy).2 (forward xz).2.2 xy ▸ xz
  intro H₀ H₁ c₀ X₀ S₀ c₁ X₁ S₁ stage₀ stage₁ le
  obtain_dep ⟨h₀,h₁,_⟩ := (order H₀ H₁).mp le
  obtain_dep ⟨A₀,fin₀,a₀,read₀⟩ := (supports H₀).mp h₀
  obtain_dep ⟨A₁,fin₁,a₁,read₁⟩ := (supports H₁).mp h₁
  obtain ⟨A₂,union⟩ := KP.exists_unionOfTwo kp A₀ A₁
  have fin₂ := ZF.finite_union_l I Z hw fin₀ fin₁ union
  have a₂ : M.MemberSubset A₂ ℓ := fun a ha => ((union a).mp ha).elim (a₀ a) (a₁ a)
  have sub₀ : M.MemberSubset A₀ A₂ := fun a ha => (union a).mpr (Or.inl ha)
  have sub₁ : M.MemberSubset A₁ A₂ := fun a ha => (union a).mpr (Or.inr ha)
  obtain ⟨H₂,read₂⟩ := nm_support_subset_l Z quot (s := A₂)
  have h₂ := (supports H₂).mpr ⟨A₂,fin₂,a₂,read₂⟩
  obtain_dep ⟨x,hx⟩ := stage₀.1.2.1
  obtain_dep ⟨v,_,xv⟩ := lim.projection.2.1 x ((stage₀.2.1 x).mp hx).1
  have vH := ((row H₀ v).mp ⟨x,((stage₀.2.1 x).mp hx).2,xv⟩).2
  obtain_dep ⟨z,z₂,_⟩ := (row H₂ v).mpr ⟨h₂,nm_support_subset_mono_l read₀ read₂ sub₀ v vH⟩
  obtain_dep ⟨c₂,X₂,S₂,stage₂⟩ := di_stage_exists_l Z sys z₂
  obtain_dep ⟨g,eg,rg⟩ := inclusion fin₀ fin₂ sub₀ a₀ a₂ h₀ h₂ read₀ read₂ stage₀ stage₂
  obtain_dep ⟨j,ej,rj⟩ := inclusion fin₁ fin₂ sub₁ a₁ a₂ h₁ h₂ read₁ read₂ stage₁ stage₂
  obtain_dep ⟨f,ff,rf⟩ := function stage₀ stage₁ le
  exact ⟨f,smap_factor_l I Z eg ej ff (fun x y z xy yz => (rg x z).mpr
    ⟨((rf x y).mp xy).1,((rj y z).mp yz).2.1,sys.comp x y z ((rf x y).mp xy).2.2 ((rj y z).mp yz).2.2⟩),rf⟩

end YesMetaZFC.SetTheory.LargeCardinal
