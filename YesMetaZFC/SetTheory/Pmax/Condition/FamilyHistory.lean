import YesMetaZFC.SetTheory.Pmax.Hull.FamilyCollapse
import YesMetaZFC.SetTheory.Pmax.Condition.CollapseHistory
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPrecipForce
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationGeneric

/-! # 原条件、准备偏序和参数树族的同一次同步坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 准备偏序的量词只遍历原条件域，坍塌后由同一个回嵌逐条读取序关系。 -/
private theorem co_order_pull_l {ω D C c R a T j Q U Q' U' : M.Domain}
    (hw : M.IsOmega ω) (td : M.TransitiveSet D) (tc : M.TransitiveSet C)
    (src : Smem_d I c D R) (dst : Smem_d I a C T) (map : Smap_d I ω c a D C j)
    (qq : Rd_entry_d Q Q' j) (rr : Rd_entry_d U U' j) (order : Cond_order_d M Q' U' Q') :
    Cond_order_d M Q U Q := by
  have point x (hx : M.mem x Q) : ∃ y, M.mem y Q' ∧ Rd_entry_d x y j := by
    obtain_dep ⟨y,_,xy⟩ := map.1.1.2.2 x (td Q (map.1.1.input_mem_of_pairMember qq) x hx)
    exact ⟨y,(map.member_l I Z hw src dst xy qq).mp hx,xy⟩
  have edge {x y a b} (xa : Rd_entry_d x a j) (yb : Rd_entry_d y b j) :
      Rd_entry_d x y U ↔ Rd_entry_d a b U' :=
    map.entry_l Z hw td tc src dst xa yb rr
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain_dep ⟨a,ha,xa⟩ := point x hx
    exact (edge xa xa).mpr (order.refl a ha)
  · intro x y z hx hy hz xy yz
    obtain_dep ⟨a,ha,xa⟩ := point x hx
    obtain_dep ⟨b,hb,yb⟩ := point y hy
    obtain_dep ⟨c,hc,zc⟩ := point z hz
    exact (edge xa zc).mpr (order.trans a b c ha hb hc ((edge xa yb).mp xy) ((edge yb zc).mp yz))
  · intro x hx xQ
    obtain_dep ⟨a,ha,xa⟩ := point x hx
    exact map.1.2 x Q Q' (order.zero a ha ((edge xa qq).mp xQ) ▸ xa) qq

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 实际原史、准备偏序和树限制图以同一个大小坍塌为索引。 -/
structure Co_family_history_d (ω Ω χ C a θ K b W P Q F B μ η X R c κ J r z : M.Domain) where
  S : M.Domain
  shells : Mh_family_capture_d CM ω χ C a θ K b W P Q F B S μ
  q : M.Domain
  t : M.Domain
  p : M.Domain
  q' : M.Domain
  t' : M.Domain
  p' : M.Domain
  pow : M.Domain
  ns : M.Domain
  ground_order : Cond_order_d M q' t' q'
  concrete : Co_levy_ma_order_d I ω Ω η q' t'
  cut_order : Co_cut_order_d I ω q' t' q'
  size_order : M.Equinumerous I q' η
  power : M.IsPowerSetOf pow Ω
  power_mem : M.mem pow C
  ground_ns : Ns_ideal_d Ω ns
  budget : Co_precip_power_budget_d I Ω χ q'
  order : Cond_order_d M q t q
  seed_mem : M.mem p q
  q_image : Rd_entry_d q q' shells.j
  t_image : Rd_entry_d t t' shells.j
  p_image : Rd_entry_d p p' shells.j
  q_image_big : Rd_entry_d q q' shells.l
  t_image_big : Rd_entry_d t t' shells.l
  p_image_big : Rd_entry_d p p' shells.l
  archive : M.Domain
  v : Fin 29 → M.Domain
  archive_mem : M.mem archive shells.D
  inside : ∀ i, M.mem (v i) shells.D
  record : Rt_tuple_d v archive
  cert : Co_c1_cert0_d kp v
  omega : v 1 = ω
  init : v 8 = z ∧ v 9 = κ ∧ v 10 = J ∧ v 25 = c ∧ v 26 = r
  height_image : Rd_entry_d (v 18) Ω shells.j
  height_image_big : Rd_entry_d (v 18) Ω shells.l
  ns_image : Rd_entry_d (v 19) ns shells.j
  original : M.Domain
  original_code : Rt_tuple_d (fun i : Fin 3 => [X,J,r].get i) original
  original_in : M.mem original (v 28)
  original_tr : M.TransitiveSet (v 28)
  original_count : ∃ f, M.mem f shells.D ∧ M.IsSetInjectionFromTo I f (v 28) ω
  support : ∀ i : Fin 9, M.mem (co_fixed_slots_l v i) (v 28)
  program : M.IsCartesianProduct I (v 17) ω ω ∧ M.IsCartesianProduct I (v 2) ω (v 17) ∧ Scode_d I ω (v 3)
  diagram : It_diagram_d I ω (v 4) (v 5) (v 6) (v 7)
  linear : ∀ i k, M.mem k (v 4) → M.mem i k → Rd_entry_d i k (v 5)
  steps : Il_input_successors_d Z ω (v 4) (v 6) (v 7) z κ J (v 11)
  limits : Il_input_limits_d Z (v 4) (v 6) (v 7)
  last_map : It_map_d (v 7) z (v 18) (v 23)
  last_elementary : Smap_d I ω c (v 20) X (v 21) (v 23)
  last_trace : Co_ns_trace0_d (v 24) (v 21) (v 19)
  L : M.Domain
  J₀ : M.Domain
  L_mem : M.mem L shells.N
  J₀_mem : M.mem J₀ shells.N
  table_prod : M.IsCartesianProduct I L ω ω
  table_fn : M.IsSetFunctionFromTo I J₀ L ω
  table : ∀ i j k, Kq_pair_d L J₀ i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k
  tall : M.MemberSubset Ω shells.N
  filter : M.Domain
  accepted : M.mem p filter
  generic_small : Generic_d (smdl_structure_l I (R := shells.R₀) shells.src₀.1.2.1)
    ⟨q,shells.map₀.1.1.input_mem_of_pairMember q_image⟩
    ⟨t,shells.map₀.1.1.input_mem_of_pairMember t_image⟩
    ⟨q,shells.map₀.1.1.input_mem_of_pairMember q_image⟩ (fun x => M.mem x.val filter)
  generic_big : Generic_d (smdl_structure_l I (R := shells.R₁) shells.src₁.1.2.1)
    ⟨q,shells.map₁.1.1.input_mem_of_pairMember q_image_big⟩
    ⟨t,shells.map₁.1.1.input_mem_of_pairMember t_image_big⟩
    ⟨q,shells.map₁.1.1.input_mem_of_pairMember q_image_big⟩ (fun x => M.mem x.val filter)

/-- 先构造原史和真实准备，再把它们及编码表作为有限种子送入原测度扩壳。
    准备滤子同时对这一次得到的大小坍塌泛型。 -/
theorem co_family_history_l {ω Ω χ C a V θ K b U Θ H d E W P Q F B μ σ ν k Uₜ η Pη
    X R c κ J P₀ r z Tₑ Dₑ Fω Jω : M.Domain}
    (certify : ∀ {NS}, Co_c1_seed_d CM ω Ω z c X κ J r NS C → M.Domain → Prop)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hη : Woodin_d I η)
    (reg : M.IsRegularCardinal I χ) (hC : H_d I χ C) (dst₀ : Smem_d I a C V)
    (powη : M.IsPowerSetOf Pη η) (smallη : M.CardinalLess I Pη χ)
    (rΘ : M.IsRegularCardinal I Θ) (wΘ : M.mem ω Θ) (hH : H_d I Θ H) (dst : Smem_d I d H E)
    (lim : M.IsLimitOrdinal θ) (χθ : M.mem χ θ) (hK : H_d I θ K) (dst₁ : Smem_d I b K U)
    (kH : M.mem K H) (cK : M.mem C K) (qK : M.mem Q K) (pH : M.mem P H) (bK : M.mem B K)
    (family : M.MemberSubset W K) (smallW : M.CardinalLessOrEqual I W ω)
    (uH : M.MemberSubset Uₜ H) (smallU : M.CardinalLessOrEqual I Uₜ ω)
    (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω Q F) (reals : Baire_d I ω B)
    (trees : ∀ T, M.mem T W → Tree_d F T) (pool : Rq_complete_pool_d ω P σ Uₜ)
    (repr : ∀ T, M.mem T W → ∀ x, Tp_projection_d I ω ω Q F T x → Td_measured_projection_d ω P Q T Uₜ x)
    (inf : M.IsInfiniteCardinal I ω μ) (μσ : M.mem μ σ) (νσ : M.mem ν σ)
    (smallB : M.CardinalLessOrEqual I B μ) (smallC : M.IsSetInjectionFromTo I k C ν)
    (te : M.mem Tₑ W) (seqω : Fseq_space_d I ω ω Fω) (cntω : M.CardinalLessOrEqual I Fω ω)
    (np : Npair_d I ω Jω) (ext : ∀ x, M.mem x Dₑ ↔ Tp_projection_d I ω ω Q F Tₑ x)
    (no : ¬ An_d I ω Fω B Jω Dₑ)
    (root : Co_row_d Z ω c X R κ J P₀)
    (seed : ∀ {NS Pow}, Ns_ideal_d Ω NS → M.mem Ω χ → M.IsPowerSetOf Pow Ω → M.mem Pow C →
      ∃ (s : Co_c1_seed_d CM ω Ω z c X κ J r NS C) (e : M.Domain), M.mem e C ∧ certify s e) :
    ∃ (h : Co_family_history_d CM ω Ω χ C a θ K b W P Q F B μ η X R c κ J r z)
      (s : Co_c1_seed_d CM ω Ω z c X κ J r h.ns C) (e e₀ : M.Domain),
      certify s e ∧ Rd_entry_d e₀ e h.shells.j ∧
      (∀ i, Rd_entry_d (h.v i) (s.v i) h.shells.j) ∧ (∀ x, M.mem x X → Rd_entry_d x x h.shells.j) := by
  obtain_dep ⟨wχ,Ωχ,q',t',p',pow,ns,ord,top,size,qC,tC,cut,concrete,px,pC,nS,nC,budget⟩ :=
    co_woodin_ma_hchi_data_l CM hw hΩ hη reg hC powη smallη
  have trC := ZF.h_transitive_l I Z hC
  have trK := ZF.h_transitive_l I Z hK
  have trH := ZF.h_transitive_l I Z hH
  have cH := trH K kH C cK
  have wC := ZF.h_ordinal_l I Z reg.isLimitOrdinal hC wχ
  have ΩC := ZF.h_ordinal_l I Z reg.isLimitOrdinal hC Ωχ
  obtain_dep ⟨s,e,eC,ce⟩ := seed nS Ωχ px pC
  obtain_dep ⟨p₀,p₀v,p₀code⟩ := s.original
  obtain_dep ⟨u,uC,inj⟩ := s.count
  obtain_dep ⟨L,J₀,LC,JC,prod₀,fn,table⟩ := kq_pair_hmem_l Z hw reg.isLimitOrdinal wχ hC
  let hs : Fin 8 → M.Domain := fun i => [s.p,q',t',p',Ω,L,J₀,e].get i
  have memC : ∀ i, M.mem (hs i) C := Fin.cases s.inside (Fin.cases qC (Fin.cases tC
    (Fin.cases (trC q' qC p' top.1) (Fin.cases ΩC (Fin.cases LC (Fin.cases JC (Fin.cases eC fun i => Fin.elim0 i)))))))
  obtain_dep ⟨S,finite,read⟩ := ZF.finite_params_l I Z hw hs
  have sub : M.MemberSubset S H := fun x hx => by
    obtain ⟨i,rfl⟩ := (read x).mp hx
    exact trH C cH _ (memC i)
  obtain ⟨h⟩ := mh_family_collapse_l CM hw rΘ wΘ hH dst dst₀ reg.isLimitOrdinal hC dst₁ lim χθ hK
    kH cK wC qK pH bK sub (ZF.finite_countable_l I Z hw finite) family smallW uH smallU pair words reals
    trees pool repr inf μσ νσ smallB smallC
  have move {y} (hy : M.mem y S) (yc : M.mem y C) :
      ∃ x, Rd_entry_d x y h.j ∧ Rd_entry_d x y h.l := by
    obtain_dep ⟨x,_,xf⟩ := h.iso₀.function.2.1 y ((h.cut₀ y).mpr ⟨h.seed y hy,yc⟩)
    obtain_dep ⟨p,hp,mem⟩ := xf
    exact ⟨x,(h.inv₀ y x).mpr ⟨p,hp,mem⟩,(h.inv₁ y x).mpr ⟨p,hp,h.extends_map p mem⟩⟩
  have mark (i : Fin 8) : M.mem (hs i) S := (read _).mpr ⟨i,rfl⟩
  obtain_dep ⟨a₀,aj,_⟩ := move (mark 0) s.inside
  obtain_dep ⟨q,qj,ql⟩ := move (mark 1) qC
  obtain_dep ⟨t,tj,tl⟩ := move (mark 2) tC
  obtain_dep ⟨p,pj,pl⟩ := move (mark 3) (memC 3)
  obtain_dep ⟨e₀,ej,_⟩ := move (mark 7) eC
  have tc := co_order_pull_l CM hw h.trD trC h.src₀ dst₀ h.map₀ qj tj ord
  have pq : M.mem p q := (h.map₀.member_l I Z hw h.src₀ dst₀ pj qj).mpr top.1
  obtain_dep ⟨v',code,images,cert',pins,eq,count,diag,line,steps,last,trlast,mLast,jLast,κj,Jj,rj,endMap,trace,_,fixed⟩ :=
    co_condition_history_collapse_l Z hw reg.isLimitOrdinal hC h.trD
      (h.map₀.1.1.input_mem_of_pairMember h.omega₀) h.src₀ dst₀ h.map₀ aj s.code s.cert s.omega s.root root.model.1 root.kp
      s.prod s.ops s.codes s.support s.pins uC inj (s.height.symm ▸ Ωχ) (s.height.symm ▸ px) pC (s.height.symm ▸ s.ns.symm ▸ nS)
  have big {x y} (xy : Rd_entry_d x y h.j) : Rd_entry_d x y h.l := by
    obtain_dep ⟨p,hp,mem⟩ := (h.inv₀ y x).mp xy
    exact (h.inv₁ y x).mpr ⟨p,hp,h.extends_map p mem⟩
  have wa : M.mem a₀ h.D := h.map₀.1.1.input_mem_of_pairMember aj
  have wq : M.mem q h.D := h.map₀.1.1.input_mem_of_pairMember qj
  have wt : M.mem t h.D := h.map₀.1.1.input_mem_of_pairMember tj
  have κj' : Rd_entry_d (v' 18) Ω h.j := s.height ▸ images 18
  have ⟨lN,jN,_,_⟩ := h.tables L J₀ (mark 5) (mark 6) prod₀ fn
  have tall := h.height Ω Fω Jω Dₑ Tₑ hΩ te seqω cntω np ext no
  obtain_dep ⟨g,pg,_,gD,gN⟩ := co_preparation_generic_l Z hw (ZFC.dc_l I CM hw) reg.isLimitOrdinal hC
    dst₁ trK h.src₁ h.trN h.map₁ ((h.inv₁ C h.D).mpr h.cut_entry) h.src₀ h.trD
    h.kpD h.kpN h.count wq wt tc pq
  have pin i : M.mem (co_fixed_slots_l v' i) (v' 28) := by
    rw [pins i,eq]
    exact s.pins i
  have program : M.IsCartesianProduct I (v' 17) ω ω ∧ M.IsCartesianProduct I (v' 2) ω (v' 17) ∧ Scode_d I ω (v' 3) := by
    have ep : v' 17 = s.v 17 := pins 1
    have el : v' 2 = s.v 2 := pins 2
    have ec : v' 3 = s.v 3 := pins 3
    rw [ep,el,ec]
    exact ⟨s.prod,s.ops,s.codes⟩
  have xS : M.mem X (s.v 28) := Rt_tuple_d.members_l (k := 2) p₀code s.support p₀v 0
  have steps' : Il_input_successors_d Z ω (v' 4) (v' 6) (v' 7) z κ J (v' 11) := by
    simpa only [s.zero,s.kappa,s.ideal] using steps
  exact_pack ⟨⟨S,h,q,t,p,q',t',p',pow,ns,ord,concrete,cut,size,px,pC,nS,budget,tc,pq,qj,tj,pj,ql,tl,pl,
    a₀,v',wa,Rt_tuple_d.members_l (k := 28) code h.trD wa,code,cert',(pins 0).trans s.omega,
    ⟨(pins 4).trans s.zero,(pins 6).trans s.kappa,(pins 7).trans s.ideal,(pins 5).trans s.root,(pins 8).trans s.param⟩,
    κj',big κj',s.ns ▸ images 19,p₀,p₀code,eq.symm ▸ p₀v,eq.symm ▸ s.support,count,pin,program,
    diag,line,steps',last,s.zero ▸ jLast,endMap,co_ns_trace0_iff_l.mpr trace,
    L,J₀,lN,jN,prod₀,fn,table,tall,g,pg,gD,gN⟩,s,e,e₀,ce,ej,images,fun x hx => fixed x (s.support X xS x hx)⟩

end YesMetaZFC.SetTheory.Pmax
