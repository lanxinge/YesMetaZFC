import YesMetaZFC.SetTheory.Pmax.Condition.OrderTables
import YesMetaZFC.SetTheory.Pmax.Condition.OrderSuccessorCheck

/-! # 原传递历史的有界后继与极限检查 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Co_history_succ_eval0_d / co_history_succ_eval0_m (B α N G H z κ J) in M using (Extensional M) :=
  ⟪∀ i ∈ α, ∀ k ∈ i, KP.succ0_sat_l(i,k) →
    ∃ c ∈ B, ∃ X ∈ B, ∃ R ∈ B, ∃ d ∈ B, ∃ Y ∈ B, ∃ S ∈ B,
    ∃ p ∈ B, ∃ f ∈ B, ∃ a ∈ B, ∃ K ∈ B, ∃ U ∈ B,
      rd_entry0_sat_l(k,c,N) ∧ Co_member0_d(c,X,R) ∧ rd_entry0_sat_l(i,d,N) ∧ Co_member0_d(d,Y,S) ∧
      It_map0_d(G,z,k,p) ∧ It_map0_d(G,k,i,f) ∧ rd_entry0_sat_l(κ,a,p) ∧ rd_entry0_sat_l(J,K,p) ∧
      rd_entry0_sat_l(i,U,H) ∧ (∃ q ∈ X, Il_pos_generic_d(X,R,a,K,q,U)) ∧ Co_succ_graph0_d(X,R,Y,a,U,f)⟫

theorem co_history_succ_eval0_delta_l {n} (B α N G H z κ J : Term n) :
    (co_history_succ_eval0_m B α N G H z κ J).IsDelta0 := by
  refine .forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..) ?_))
  iterate 11 apply Formula.IsDelta0.existsMem
  refine .conj (rd_entry0_delta_l ..) (.conj (co_member0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (co_member0_delta_l ..) (.conj (it_map0_delta_l ..) (.conj (it_map0_delta_l ..) ?_)))))
  exact .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (.existsMem _ (il_pos_generic_delta_l ..)) (co_succ_graph0_delta_l ..))))

set_predicate Co_history_members0_d / co_history_members0_m (B α N) in M using (Extensional M) :=
  ⟪∀ i ∈ α, ∀ c ∈ B, rd_entry0_sat_l(i,c,N) →
    ∃ X ∈ B, ∃ R ∈ B, Co_member0_d(c,X,R) ∧ X ⊆ B⟫

theorem co_history_members0_delta_l {n} (B α N : Term n) :
    (co_history_members0_m B α N).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (co_member0_delta_l ..) (.atom ..))))))

set_predicate Co_history_atoms0_d / co_history_atoms0_m (B α N G) in M using (Extensional M) :=
  ⟪∀ i ∈ α, ∀ j ∈ α, ∀ c ∈ B, ∀ X ∈ B, ∀ R ∈ B, ∀ d ∈ B, ∀ Y ∈ B, ∀ S ∈ B, ∀ f ∈ B,
    rd_entry0_sat_l(i,c,N) → Co_member0_d(c,X,R) → rd_entry0_sat_l(j,d,N) → Co_member0_d(d,Y,S) →
    It_map0_d(G,i,j,f) → Fn0_d(X,Y,f) ∧
      ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x',y',f) →
        (Formula.satisfies_extensionalEq_iff_eq(x,x') ↔ Formula.satisfies_extensionalEq_iff_eq(y,y')) ∧
        (x ∈ x' ↔ y ∈ y')⟫

theorem co_history_atoms0_delta_l {n} (B α N G : Term n) :
    (co_history_atoms0_m B α N G).IsDelta0 := by
  iterate 9 apply Formula.IsDelta0.forallMem
  refine .imp (rd_entry0_delta_l ..) (.imp (co_member0_delta_l ..) (.imp (rd_entry0_delta_l ..)
    (.imp (co_member0_delta_l ..) (.imp (it_map0_delta_l ..) (.conj (fn0_delta_l ..) ?_)))))
  iterate 4 apply Formula.IsDelta0.forallMem
  exact .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
    (.conj (.iff (.atom ..) (.atom ..)) (.iff (.mem ..) (.mem ..))))

set_predicate Co_history_filters0_d / co_history_filters0_m (B α H) in M using (Extensional M) :=
  ⟪(∀ p ∈ H, ∃ i ∈ α, ∃ U ∈ B, kpair0_sat_l(p,i,U) ∧ ∃ k ∈ i, KP.succ0_sat_l(i,k)) ∧
    ∀ i ∈ α, ∀ U ∈ B, ∀ V ∈ B, rd_entry0_sat_l(i,U,H) → rd_entry0_sat_l(i,V,H) →
      Formula.satisfies_extensionalEq_iff_eq(U,V)⟫

theorem co_history_filters0_delta_l {n} (B α H : Term n) :
    (co_history_filters0_m B α H).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (KP.succ0_delta_l ..))))))
    (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.atom ..))))))

theorem Co_history_filters0_d.function_l (K : M.Models KP) {B α H : M.Domain}
    (h : Co_history_filters0_d B α H) : M.IsSetFunction (kp_pair_l K) H := by
  refine ⟨fun p hp => ?_,fun i U V iu iv => ?_⟩
  · obtain_dep ⟨i,_,U,_,tag,_⟩ := h.1 p hp
    exact ⟨i,U,tag⟩
  · obtain_dep ⟨p,tag,hp⟩ := iu
    obtain_dep ⟨q,tag',hq⟩ := iv
    obtain_dep ⟨j,jα,A,aB,pa,_⟩ := h.1 p hp
    obtain_dep ⟨k,_,C,cB,qc,_⟩ := h.1 q hq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pa
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag' qc
    exact h.2 i jα U aB V cB ⟨p,tag,hp⟩ ⟨q,tag',hq⟩

theorem Co_history_filters0_d.index_l {B α H i U : M.Domain}
    (h : Co_history_filters0_d B α H) (iu : Rd_entry_d i U H) : M.mem i α ∧ ∃ k, M.SuccessorOf i k := by
  obtain_dep ⟨p,tag,pH⟩ := iu
  obtain_dep ⟨j,jα,V,_,tag',k,_,sk⟩ := h.1 p pH
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  exact ⟨jα,k,sk⟩

variable (K : M.Models KP) in
set_predicate Co_history_eval0_d / co_history_eval0_m (B α T N G H z κ J) in M using K, K.1 :=
  ⟪Il_history_core0_d(B,α,T,N,G) ∧ Co_history_members0_d(B,α,N) ∧ Co_history_atoms0_d(B,α,N,G) ∧
    Co_history_filters0_d(B,α,H) ∧ Co_history_succ_eval0_d(B,α,N,G,H,z,κ,J) ∧ Il_input_limits0_d(α,N,G)⟫

theorem co_history_eval0_delta_l {n} (B α T N G H z κ J : Term n) :
    (co_history_eval0_m B α T N G H z κ J).IsDelta0 :=
  .conj (il_history_core0_delta_l ..) (.conj (co_history_members0_delta_l ..)
    (.conj (co_history_atoms0_delta_l ..) (.conj (co_history_filters0_delta_l ..)
      (.conj (co_history_succ_eval0_delta_l ..) (il_input_limits0_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 用同一个实际集合界定历史检查中的行、箭头、滤子及其所需的坐标。 -/
theorem co_history_eval_bound_l {ω α T N G H z c X R κ J P B : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T N G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (empty : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c N) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ d Y S, Rd_entry_d i d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y S)
    (steps : Il_input_successors_d Z ω α N G z κ J H) (lim : Il_input_limits_d Z α N G)
    (filterIndex : ∀ i U, Rd_entry_d i U H → M.mem i α ∧ ∃ k, M.SuccessorOf i k)
    (dB : ∀ {i d}, Rd_entry_d i d N → M.mem d B)
    (charts : ∀ {i d Y S}, Rd_entry_d i d N → Smdl_d I d Y S →
      M.mem Y B ∧ M.mem S B ∧ M.MemberSubset Y B)
    (fB : ∀ {i j f}, It_map_d G i j f → M.mem f B)
    (uB : ∀ {i U}, Rd_entry_d i U H → M.mem U B) :
    Co_history_eval0_d B α T N G H z κ J := by
  have zα := (diag.model_domain z).mpr ⟨c,zc⟩
  have core : Il_history_core0_d B α T N G := by
    have qf : M.IsSetFunctionFromTo I N α B :=
      ⟨diag.model_function,diag.model_domain,fun i iα => ((diag.model_domain i).mp iα).imp fun d id => ⟨dB id,id⟩⟩
    have gf : M.IsSetFunctionFromTo I G T B := ⟨diag.map_function,diag.map_domain,fun p pt => by
      obtain_dep ⟨i,j,ij⟩ := diag.order.relation p pt
      obtain_dep ⟨f,pf⟩ := (diag.map_domain p).mp pt
      exact ⟨f,fB (show It_map_d G i j f from ⟨p,ij,pf⟩),pf⟩⟩
    refine_pack ⟨(il_linear0_iff_l Z.1).mpr ⟨diag.order,linear⟩,fn0_of_function_l kp qf,fn0_of_function_l kp gf,
      ?_,?_,?_⟩
    · intro i _ d _ id
      obtain_dep ⟨Y,S,m⟩ := diag.models i d id
      obtain_dep ⟨yB,sB,_⟩ := charts id m
      exact ⟨Y,yB,S,sB,(smdl0_iff_l kp).mpr m⟩
    · exact fun i _ f _ m x _ y _ xy => diag.identity i f (it_map0_iff_l.mp m) x y xy
    · exact fun i _ j _ l _ f _ g _ h _ ij jl il x _ y _ v _ xy yv =>
        diag.comp i j l f g h (it_map0_iff_l.mp ij) (it_map0_iff_l.mp jl) (it_map0_iff_l.mp il) x y v xy yv
  have members : Co_history_members0_d B α N := by
    intro i iα d _ id
    obtain_dep ⟨a,Y,S,ia,trY,sy⟩ := stage i iα
    have eq := diag.model_function.2 i a d ia id
    subst a
    obtain_dep ⟨yB,sB,sub⟩ := charts id sy.1
    exact_pack ⟨Y,yB,S,sB,(co_member0_iff_l kp).mpr ⟨trY,sy⟩,sub⟩
  have atoms : Co_history_atoms0_d B α N G := by
    intro i _ j _ c _ X _ R _ d _ Y _ S _ f _ ic old jd new hf
    obtain_dep ⟨_,mx⟩ := (co_member0_iff_l kp).mp old
    obtain_dep ⟨_,my⟩ := (co_member0_iff_l kp).mp new
    have map := diag.elementary i j f c X R d Y S (it_map0_iff_l.mp hf) ic jd mx.1 my.1
    refine ⟨fn0_of_function_l kp map.1.1,fun x _ a _ y _ b _ xy ab => ⟨?_,map.member_l I Z hw mx my xy ab⟩⟩
    exact ⟨fun eq => map.1.1.1.2 a y b (eq ▸ xy) ab,fun eq => map.1.2 x a b (eq ▸ xy) ab⟩
  have filters : Co_history_filters0_d B α H := by
    refine ⟨?_,fun i _ U _ V _ => steps.1.2 i U V⟩
    intro p hp
    obtain_dep ⟨i,U,tag⟩ := steps.1.1 p hp
    obtain_dep ⟨iα,k,sk⟩ := filterIndex i U ⟨p,tag,hp⟩
    exact_pack ⟨i,iα,U,uB ⟨p,tag,hp⟩,tag,k,sk.predecessor_mem,sk⟩
  refine_pack ⟨core,members,atoms,filters,?_,(il_input_limits0_iff_l Z).mpr lim⟩
  intro i iα t ti si
  have tα := diag.order.ordinal.transitive i iα t ti
  obtain_dep ⟨a,Y,S,ta,trY,sy⟩ := stage t tα
  obtain_dep ⟨b,W,V,ib,trW,sw⟩ := stage i iα
  obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear empty zα tα
  obtain_dep ⟨f,tf⟩ := diag.map_l Z (linear t i iα ti)
  obtain_dep ⟨ζ,K,P',kζ,jK,_,row⟩ := root.image_l Z hw trY sy
    (diag.elementary z t p c X R a Y S zp zc ta root.model.1 sy.1)
  obtain_dep ⟨U,iu,step⟩ := steps.2 i t iα si
  obtain_dep ⟨gen,eval⟩ := co_succ_graph_of_step_l Z hw row trW sw
    (step p ζ K a Y S b W V f zp kζ jK ta sy.1 ib sw.1 tf)
  obtain_dep ⟨yB,sB,yb⟩ := charts ta sy.1
  obtain_dep ⟨wB,vB,_⟩ := charts ib sw.1
  exact_pack ⟨a,dB ta,Y,yB,S,sB,b,dB ib,W,wB,V,vB,p,fB zp,f,fB tf,ζ,yb ζ row.kappa_mem,K,yb K row.ideal_mem,
    U,uB iu,ta,(co_member0_iff_l kp).mpr ⟨trY,sy⟩,ib,
    (co_member0_iff_l kp).mpr ⟨trW,sw⟩,it_map0_iff_l.mpr zp,it_map0_iff_l.mpr tf,
    kζ,jK,iu,gen,eval⟩

/-- 在加强模型内用有限次原集合运算构造共同历史检查界。 -/
theorem co_history_eval_archive_l {ω α T N G H z c X R κ J P e E L : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T N G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (empty : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c N) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ d Y S, Rd_entry_d i d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y S)
    (steps : Il_input_successors_d Z ω α N G z κ J H) (lim : Il_input_limits_d Z α N G)
    (filterIndex : ∀ i U, Rd_entry_d i U H → M.mem i α ∧ ∃ k, M.SuccessorOf i k)
    (trE : M.TransitiveSet E) (src : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) src.1.2.1).Models KP)
    (nE : M.mem N E) (gE : M.mem G E) (hE : M.mem H E) :
    ∃ B, M.mem B E ∧ Co_history_eval0_d B α T N G H z κ J := by
  have close := il_kp_rudimentary_l Z src trE kE
  have range {f} (fE : M.mem f E) : ∃ C, M.mem C E ∧ M.IsRangeOf I C f := by
    obtain_dep ⟨C,h⟩ := rd_fun_exists_l kp .range f f f
    exact ⟨C,close .range f f f fE fE fE C h,h⟩
  have union {A} (aE : M.mem A E) : ∃ C, M.mem C E ∧ M.IsUnionOf C A := by
    obtain_dep ⟨C,h⟩ := KP.exists_union kp A
    exact ⟨C,close .union A A A aE aE aE C h,h⟩
  have join {A B} (aE : M.mem A E) (bE : M.mem B E) :
      ∃ C, M.mem C E ∧ M.MemberSubset A C ∧ M.MemberSubset B C := by
    obtain_dep ⟨P,pair⟩ := KP.exists_pair kp A B
    obtain_dep ⟨C,cE,u⟩ := union (close .pair A B A aE bE aE P pair)
    exact ⟨C,cE,fun x xa => (u x).mpr ⟨A,(pair A).mpr (.inl rfl),xa⟩,
      fun x xb => (u x).mpr ⟨B,(pair B).mpr (.inr rfl),xb⟩⟩
  obtain_dep ⟨D,dE,rd⟩ := range nE
  obtain_dep ⟨F,fE,rf⟩ := range gE
  obtain_dep ⟨U,uE,ru⟩ := range hE
  obtain_dep ⟨V,vE,uv⟩ := union dE
  obtain_dep ⟨W,wE,uw⟩ := union vE
  obtain_dep ⟨A,aE,ua⟩ := union wE
  obtain_dep ⟨C₀,c₀E,dc₀,wc₀⟩ := join dE wE
  obtain_dep ⟨C₁,c₁E,ac₁,fc₁⟩ := join aE fE
  obtain_dep ⟨C₂,c₂E,c₀c₂,c₁c₂⟩ := join c₀E c₁E
  obtain_dep ⟨B,bE,c₂b,ub⟩ := join c₂E uE
  have dB {i d} (id : Rd_entry_d i d N) : M.mem d B := c₂b d (c₀c₂ d (dc₀ d ((rd d).mpr ⟨i,id⟩)))
  have charts {i d Y S} (id : Rd_entry_d i d N) (m : Smdl_d I d Y S) :
      M.mem Y B ∧ M.mem S B ∧ M.MemberSubset Y B := by
    have dd := (rd d).mpr ⟨i,id⟩
    have pair x (hx : x = Y ∨ x = S) : M.mem x W := by
      obtain_dep ⟨v,vd,xv⟩ := (kpair_union_l M m.1 x).mpr hx
      exact (uw x).mpr ⟨v,(uv v).mpr ⟨d,dd,vd⟩,xv⟩
    have yw := pair Y (.inl rfl)
    exact ⟨c₂b Y (c₀c₂ Y (wc₀ Y yw)),c₂b S (c₀c₂ S (wc₀ S (pair S (.inr rfl)))),
      fun x xy => c₂b x (c₁c₂ x (ac₁ x ((ua x).mpr ⟨Y,yw,xy⟩)))⟩
  have fB {i j f} (ij : It_map_d G i j f) : M.mem f B := by
    obtain_dep ⟨r,_,rf₀⟩ := ij
    exact c₂b f (c₁c₂ f (fc₁ f ((rf f).mpr ⟨r,rf₀⟩)))
  exact ⟨B,bE,co_history_eval_bound_l Z hw diag linear empty zc root stage steps lim filterIndex
    dB charts fB (fun {i U} iu => ub U ((ru U).mpr ⟨i,iu⟩))⟩

end YesMetaZFC.SetTheory.Pmax
