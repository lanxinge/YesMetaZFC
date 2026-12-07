import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable
import YesMetaZFC.SetTheory.Pmax.Condition.OrderHistoryCheck

/-! # 加强模型内部的逐行可数性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Co_succ_count0_d / co_succ_count0_m (p X Y κ j) in M using (Extensional M) :=
  ⟪∃ f ∈ X, ∃ y ∈ Y, kpair0_sat_l(p,f,y) ∧ Co_succ_eval0_d(X,Y,κ,j,f,y)⟫

private theorem co_succ_count0_delta_l {n} (p X Y κ j : Term n) : (co_succ_count0_m p X Y κ j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (co_succ_eval0_delta_l ..)))

private set_predicate Co_row_inj0_d / co_row_inj0_m (B N ω i e) in M using (Extensional M) :=
  ⟪∃ c ∈ B, ∃ X ∈ B, ∃ R ∈ B,
    rd_entry0_sat_l(i,c,N) ∧ kpair0_sat_l(c,X,R) ∧ Co_inj0_d(X,ω,e)⟫

private theorem co_row_inj0_delta_l {n} (B N ω i e : Term n) : (co_row_inj0_m B N ω i e).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (kpair0_delta_l ..) (co_inj0_delta_l ..)))))

set_predicate Co_history_counted0_d / co_history_counted0_m (B N ω δ) in M using (Extensional M) :=
  ⟪∀ i ∈ δ, ∃ e, Co_row_inj0_d(B,N,ω,i,e)⟫

/-- 从原模型表读取指定行的计数图。 -/
theorem Co_history_counted0_d.read_l (K : M.Models KP) {B N ω δ α i c X R : M.Domain}
    (h : Co_history_counted0_d B N ω δ) (fn : Fn0_d α B N)
    (hi : M.mem i δ) (ic : Rd_entry_d i c N) (chart : KPair_d M c X R) :
    ∃ e, Co_inj0_d X ω e := by
  obtain_dep ⟨e,c',_,X',_,R',_,ic',chart',inj⟩ := h i hi
  have eq := (fn0_function_l K fn).1.2 i c' c ic' ic
  subst c'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M chart chart'
  exact ⟨e,inj⟩

private set_predicate Co_row_pick0_d / co_row_pick0_m (p i V B N ω) in M using (Extensional M) :=
  ⟪∃ k ∈ i, ∃ e ∈ V, kpair0_sat_l(p,k,e) ∧ Co_row_inj0_d(B,N,ω,k,e)⟫

private theorem co_row_pick0_delta_l {n} (p i V B N ω : Term n) : (co_row_pick0_m p i V B N ω).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (co_row_inj0_delta_l ..)))

private set_predicate Co_limit_count0_d / co_limit_count0_m (p Y i ν U B V G g H) in M using (Extensional M) :=
  ⟪∃ n ∈ U, ∃ y ∈ Y, kpair0_sat_l(p,n,y) ∧
    ∃ k ∈ i, ∃ e ∈ V, ∃ f ∈ B, ∃ x ∈ B, ∃ a ∈ ν, ∃ b ∈ ν,
      kpair0_sat_l(n,a,b) ∧ rd_entry0_sat_l(k,a,g) ∧ rd_entry0_sat_l(k,e,H) ∧
      It_map0_d(G,k,i,f) ∧ rd_entry0_sat_l(x,b,e) ∧ rd_entry0_sat_l(x,y,f)⟫

private theorem co_limit_count0_delta_l {n} (p Y i ν U B V G g H : Term n) :
    (co_limit_count0_m p Y i ν U B V G g H).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) ?_))
  iterate 6 apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (it_map0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "K₀" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K₀

/-- 后继计数只用实际代表的满覆盖。原行的计数图和求值图都在加强模型内。 -/
private theorem co_succ_count_inside_l {c E L ω X Y κ j H R e : M.Domain}
    (src : Smem_d I c E L) (tr : M.TransitiveSet E)
    (K : (smdl_structure_l I (R := L) src.1.2.1).Models KP) (ord : M.IsOrdinal ω)
    (wE : M.mem ω E) (xE : M.mem X E) (yE : M.mem Y E) (kE : M.mem κ E) (jE : M.mem j E)
    (eE : M.mem e E) (size : M.IsSetInjectionFromTo I e X ω) (step : Co_succ_graph0_d X R Y κ H j) :
    ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f Y ω := by
  obtain_dep ⟨P,hP⟩ := rd_fun_exists_l K₀ .prod X Y Y
  have pE := il_kp_rudimentary_l Z src tr K .prod X Y Y xE yE yE P hP
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ co_succ_count0_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    delta0 := deltaₛ co_succ_count0_delta_l .. }
  let ρ : Env M 4 := ⟨fun i => [X,Y,κ,j].get i,fun _ => X⟩
  obtain_dep ⟨D,dE,cut⟩ := il_delta_separate_l Z src tr K φ ρ
    (Fin.cases xE (Fin.cases yE (Fin.cases kE (Fin.cases jE (fun i => Fin.elim0 i))))) pE
  have pair p : M.mem p D ↔ Co_succ_count0_d p X Y κ j := by
    have sat : φ.toUnarySchema.denote ρ p ↔ Co_succ_count0_d p X Y κ j := readₛ co_succ_count0_sat_l Z.1 ..
    exact (cut p).trans ((and_congr_right fun _ => sat).trans ⟨And.right,
      fun h => ⟨(hP p).mpr (by obtain_dep ⟨f,fx,y,yy,tag,_⟩ := h; exact ⟨f,y,fx,yy,tag⟩),h⟩⟩)
  have read f y : Rd_entry_d f y D ↔ Co_succ_eval0_d X Y κ j f y := by
    constructor
    · rintro ⟨p,tag,hp⟩
      obtain_dep ⟨g,_,z,_,tag',h⟩ := (pair p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact h
    · intro h
      obtain_dep ⟨p,tag⟩ := (I).total f y
      exact ⟨p,tag,(pair p).mpr ⟨f,h.1.1,y,h.2.1,tag,h⟩⟩
  refine co_relation_image_inside_l Z src tr K wE xE yE dE eE ord size
    (fun y yy => (step.2.2.1 y yy).imp fun f h => ⟨h.1,(read f y).mpr h.2⟩) ?_
  intro f y z _ _ _ fy fz
  have fy := (read f y).mp fy
  have fz := (read f z).mp fz
  have eq v (fv : Co_succ_eval0_d X Y κ j f v) :=
    (step.2.2.2.1 f fy.1.1 f fv.1.1 y fy.2.1 v fv.2.1 fy fv).1
  exact (eq z fz).mpr ((eq y fy).mp rfl)

/-- 极限计数使用同一模型内收集的旧计数图。先逐阶段选图，再把阶段编号与行内编号配对。 -/
theorem co_limit_count_inside_l {c E L ω ν U C α T N G B i d Y R g : M.Domain}
    (src : Smem_d I c E L) (tr : M.TransitiveSet E)
    (K : (smdl_structure_l I (R := L) src.1.2.1).Models KP) (alg : Sc_algebra_d E)
    (ord : M.IsOrdinal ν) (wE : M.mem ω E) (vE : M.mem ν E) (wν : M.MemberSubset ω ν)
    (uE : M.mem U E) (cE : M.mem C E)
    (prod : M.IsCartesianProduct I U ν ν) (num : M.IsSetInjectionFromTo I C U ν)
    (iE : M.mem i E) (nE : M.mem N E) (gE : M.mem G E) (bE : M.mem B E) (yE : M.mem Y E)
    (g₀E : M.mem g E) (small : M.IsSetInjectionFromTo I g i ν)
    (diag : It_diagram_d I ω α T N G) (nBound : Fn0_d α B N) (fBound : Fn0_d T B G)
    (members : Co_history_members0_d B α N)
    (iα : M.mem i α) (ht : M.IsLimitOrdinal i) (id : Rd_entry_d i d N) (dst : Smem_d I d Y R)
    (lim : Il_input_limits_d Z α N G)
    (prior : ∀ k a X S, M.mem k i → Rd_entry_d k a N → Smdl_d I a X S →
      ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f X ω) :
    ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f Y ν := by
  have close := il_kp_rudimentary_l Z src tr K
  have charts {k a X S} (kα : M.mem k α) (ka : Rd_entry_d k a N) (old : Smdl_d I a X S) :
      M.mem X B ∧ M.mem S B ∧ M.MemberSubset X B := by
    obtain_dep ⟨D,dB,V,vB,m,sub⟩ := members k kα a (nBound.bound_l ka).2 ka
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I old ((co_member0_iff_l K₀).mp m).2.1
    exact ⟨dB,vB,sub⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ co_row_inj0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ co_row_inj0_delta_l .. }
  let ρ : Env M 3 := ⟨fun j => [B,N,ω].get j,fun _ => B⟩
  have sat k e : φ.toBinarySchema.denote ρ k e ↔ Co_row_inj0_d B N ω k e := readₛ co_row_inj0_sat_l Z.1 ..
  obtain_dep ⟨V,VE,hs⟩ := il_delta_collect_l Z src tr K φ ρ
    (Fin.cases bE (Fin.cases nE (Fin.cases wE (fun x => Fin.elim0 x)))) iE (by
    intro k ki
    have h := diag.order.ordinal.transitive i iα k ki
    obtain_dep ⟨a,X,S,ka,sm⟩ := diag.model_l Z h
    obtain_dep ⟨xB,sB,_⟩ := charts h ka sm
    obtain_dep ⟨e,eE,count⟩ := prior k a X S ki ka sm
    exact ⟨e,eE,(sat k e).mpr ⟨a,(nBound.bound_l ka).2,X,xB,S,sB,ka,sm.1,(co_inj0_iff_l K₀).mpr count⟩⟩)
  obtain_dep ⟨P,hP⟩ := rd_fun_exists_l K₀ .prod i V V
  have pE := close .prod i V V iE VE VE P hP
  let ψ : Delta0UnarySchema 5 := {
    code := closedₛ co_row_pick0_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    delta0 := deltaₛ co_row_pick0_delta_l .. }
  let η : Env M 5 := ⟨fun j => [i,V,B,N,ω].get j,fun _ => B⟩
  obtain_dep ⟨Q,qE,cut⟩ := il_delta_separate_l Z src tr K ψ η
    (Fin.cases iE (Fin.cases VE (Fin.cases bE (Fin.cases nE (Fin.cases wE (fun j => Fin.elim0 j)))))) pE
  have q p : M.mem p Q ↔ Co_row_pick0_d p i V B N ω := by
    have h : ψ.toUnarySchema.denote η p ↔ Co_row_pick0_d p i V B N ω := readₛ co_row_pick0_sat_l Z.1 ..
    exact (cut p).trans ((and_congr_right fun _ => h).trans ⟨And.right,fun t => by
      obtain_dep ⟨j,ji,e,eV,tag,_⟩ := show Co_row_pick0_d p i V B N ω from t
      exact ⟨(hP p).mpr ⟨j,e,ji,eV,tag⟩,t⟩⟩)
  obtain_dep ⟨H,hE,hf,sub⟩ := alg.choice i V Q iE VE qE (by
    intro j ji
    obtain_dep ⟨e,eV,he⟩ := hs j ji
    obtain_dep ⟨p,tag⟩ := (I).total j e
    exact ⟨e,eV,p,tag,(q p).mpr ⟨j,ji,e,eV,tag,(sat j e).mp he⟩⟩)
  have read {k a X S e} (ka : Rd_entry_d k a N) (sm : Smdl_d I a X S) (ke : Rd_entry_d k e H) :
      M.IsSetInjectionFromTo I e X ω := by
    obtain_dep ⟨p,tag,hp⟩ := ke
    obtain_dep ⟨j,_,e',_,tag',a',_,X',_,S',_,ja,h,k₀⟩ := (q p).mp (sub p hp)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    have aeq := diag.model_function.2 k a' a ja ka
    subst a'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h sm.1
    exact (co_inj0_iff_l K₀).mp k₀
  obtain_dep ⟨A,hA⟩ := rd_fun_exists_l K₀ .prod U Y Y
  have aE := close .prod U Y Y uE yE yE A hA
  let χ : Delta0UnarySchema 9 := {
    code := closedₛ co_limit_count0_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
    delta0 := deltaₛ co_limit_count0_delta_l .. }
  let ξ : Env M 9 := ⟨fun j => [Y,i,ν,U,B,V,G,g,H].get j,fun _ => B⟩
  obtain_dep ⟨F,fE,cut'⟩ := il_delta_separate_l Z src tr K χ ξ
    (Fin.cases yE (Fin.cases iE (Fin.cases vE (Fin.cases uE (Fin.cases bE (Fin.cases VE
      (Fin.cases gE (Fin.cases g₀E (Fin.cases hE (fun j => Fin.elim0 j)))))))))) aE
  have f p : M.mem p F ↔ Co_limit_count0_d p Y i ν U B V G g H := by
    have h : χ.toUnarySchema.denote ξ p ↔ Co_limit_count0_d p Y i ν U B V G g H := readₛ co_limit_count0_sat_l Z.1 ..
    exact (cut' p).trans ((and_congr_right fun _ => h).trans ⟨And.right,
      fun t => by
        obtain_dep ⟨n,nU,y,yY,tag,_⟩ := show Co_limit_count0_d p Y i ν U B V G g H from t
        exact ⟨(hA p).mpr ⟨n,y,nU,yY,tag⟩,t⟩⟩)
  have edge {k l t} (h : It_map_d G k l t) : M.mem t B := by
    obtain_dep ⟨p,_,pt⟩ := h
    exact (fBound.bound_l pt).2
  refine co_relation_image_inside_l Z src tr K vE uE yE fE cE ord num (fun y yY => ?_) ?_
  · obtain_dep ⟨k,ki,t,x,kt,xy⟩ := lim i d Y R iα ht id dst.1 y yY
    have h := diag.order.ordinal.transitive i iα k ki
    obtain_dep ⟨a,X,S,ka,sm⟩ := diag.model_l Z h
    have xX := (diag.elementary k i t a X S d Y R kt ka id sm dst.1).1.1.input_mem_of_pairMember xy
    obtain_dep ⟨e,eV,ke⟩ := hf.2.1 k ki
    obtain_dep ⟨b,bw,xb⟩ := (read ka sm ke).1.2.2 x xX
    obtain_dep ⟨a',aw,ka'⟩ := small.1.2.2 k ki
    obtain_dep ⟨n,nn⟩ := (I).total a' b
    obtain_dep ⟨p,tag⟩ := (I).total n y
    have nU := (prod n).mpr ⟨a',aw,b,wν b bw,nn⟩
    exact ⟨n,nU,p,tag,(f p).mpr ⟨n,nU,y,yY,tag,k,ki,e,eV,t,edge kt,x,(charts h ka sm).2.2 x xX,
      a',aw,b,wν b bw,nn,ka',ke,it_map0_iff_l.mpr kt,xb,xy⟩⟩
  · rintro n y z _ _ _ ⟨p,np,hp⟩ ⟨q,nq,hq⟩
    obtain_dep ⟨n',_,y',_,np',k,ki,e,_,t,_,x,_,a,_,b,_,tag,ka,ke,kt,xb,xy⟩ := (f p).mp hp
    obtain_dep ⟨n'',_,z',_,nq',l,_,e',_,t',_,x',_,a',_,b',_,tag',la,le,lt,xb',xz⟩ := (f q).mp hq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M np np'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M nq nq'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    have kl := small.2 k l a ka la
    subst l
    have ee := hf.2.2 k ki e (hf.bound_l ke).2 e' (hf.bound_l le).2 ke le
    subst e'
    have et := diag.map_unique_l Z (it_map0_iff_l.mp kt) (it_map0_iff_l.mp lt)
    subst t'
    obtain_dep ⟨a',X,S,ka',sm⟩ := diag.model_l Z (diag.order.ordinal.transitive i iα k ki)
    have xx := (read ka' sm ke).2 x x' b xb xb'
    subst x'
    exact (diag.elementary k i t a' X S d Y R (it_map0_iff_l.mp kt) ka' id sm dst.1).1.1.1.2 x y z xy xz

/-- 完整历史档案在同一个传递模型内时，任何可数阶段的行都在该模型内可数。 -/
theorem co_history_rows_counted_l {c E L ω U C α T N G H B z κ J c₀ X₀ R₀ e Θ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (src : Smem_d I c E L) (tr : M.TransitiveSet E)
    (K : (smdl_structure_l I (R := L) src.1.2.1).Models KP) (alg : Sc_algebra_d E)
    (wE : M.mem ω E) (uE : M.mem U E) (cE : M.mem C E)
    (prod : M.IsCartesianProduct I U ω ω) (num : M.IsSetInjectionFromTo I C U ω)
    (aE : M.mem α E) (nE : M.mem N E) (gE : M.mem G E) (bE : M.mem B E)
    (diag : It_diagram_d I ω α T N G) (cert : Co_history_eval0_d B α T N G H z κ J)
    (zc : Rd_entry_d z c₀ N) (root : Smdl_d I c₀ X₀ R₀)
    (eE : M.mem e E) (count : M.IsSetInjectionFromTo I e X₀ ω)
    (oΘ : M.IsOrdinal Θ)
    (small : ∀ i, M.mem i Θ → ∃ g, M.mem g E ∧ M.IsSetInjectionFromTo I g i ω) :
    ∀ i d Y R, M.mem i α → M.mem i Θ → Rd_entry_d i d N → Smdl_d I d Y R →
      ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f Y ω := by
  obtain_dep ⟨⟨_,nB,gB,_,_,_⟩,members,_,_,succ,limits⟩ := cert
  intro i
  induction i using wf.induction with
  | h i prior =>
    intro d Y R iα iΘ id dst
    have oi := diag.order.ordinal.mem iα
    obtain_dep ⟨D,dB,V,vB,ym,_⟩ := members i iα d (nB.bound_l id).2 id
    obtain_dep ⟨trY,my⟩ := (co_member0_iff_l K₀).mp ym
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I dst my.1
    have yE := tr B bE Y dB
    rcases oi.classify Z.1 with empty | ⟨k,_,sk⟩ | lim
    · have eq := Z.1.eq_of_same_members i z (fun x => iff_of_false (empty x) (zero x))
      subst i
      have cd := diag.model_function.2 z c₀ d zc id
      subst d
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I root dst
      exact ⟨e,eE,count⟩
    · have ki := sk.predecessor_mem
      obtain_dep ⟨a,_,X,xB,S,_,d',_,Y',_,R',_,p,_,j,jB,h,hB,J',_,U,_,ka,chart,id',dst',_,_,_,_,_,_,step⟩ := succ i iα k ki sk
      obtain_dep ⟨_,ms⟩ := (co_member0_iff_l K₀).mp chart
      have eq := diag.model_function.2 i d' d id' id
      subst d'
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I dst ((co_member0_iff_l K₀).mp dst').2.1
      obtain_dep ⟨f,fE,ff⟩ := prior k ki a X S (diag.order.ordinal.transitive i iα k ki) (oΘ.transitive i iΘ k ki) ka ms.1
      exact co_succ_count_inside_l Z src tr K (hw.isOrdinal K₀) wE (tr B bE X xB) yE (tr B bE h hB)
        (tr B bE j jB) fE ff step
    · obtain_dep ⟨g,gE',size⟩ := small i iΘ
      exact co_limit_count_inside_l Z src tr K alg (hw.isOrdinal K₀) wE wE (fun _ h => h) uE cE prod num (tr α aE i iα)
        nE gE bE yE gE' size diag nB gB members iα lim id my ((il_input_limits0_iff_l Z).mp limits)
        (fun k a X S ki => prior k ki a X S (diag.order.ordinal.transitive i iα k ki) (oΘ.transitive i iΘ k ki))

/-- 将实际行内计数图写成一条原生断言。目标可据同一张模型表逐行读取。 -/
theorem co_history_counted_native_l {c E L B N ω δ : M.Domain} (src : Smem_d I c E L) (tr : M.TransitiveSet E)
    (K : (smdl_structure_l I (R := L) src.1.2.1).Models KP)
    (bE : M.mem B E) (nE : M.mem N E) (wE : M.mem ω E) (dE : M.mem δ E)
    (counts : ∀ i, M.mem i δ → ∃ e c X R, M.mem e E ∧ M.mem c B ∧ M.mem X B ∧ M.mem R B ∧
      Rd_entry_d i c N ∧ KPair_d M c X R ∧ M.IsSetInjectionFromTo I e X ω) :
    Co_history_counted0_d (M := smdl_structure_l I (R := L) src.1.2.1) ⟨B,bE⟩ ⟨N,nE⟩ ⟨ω,wE⟩ ⟨δ,dE⟩ := by
  let M₀ := smdl_structure_l I (R := L) src.1.2.1
  intro i hi
  obtain_dep ⟨e,c,X,R,eE,cb,xb,rb,ic,cp,inj⟩ := counts i.val ((smem_member_l I src.1 src.2 i ⟨δ,dE⟩).mp hi)
  let ρ : Env M₀ 5 := ⟨fun j => [⟨B,bE⟩,⟨N,nE⟩,⟨ω,wE⟩,i,⟨e,eE⟩].get j,fun _ => i⟩
  let φ := co_row_inj0_m (.bound (0 : Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have sat : Formula.satisfies (image_env_l (Subtype.val : M₀.Domain → M.Domain) ρ) φ ↔ Co_row_inj0_d B N ω i.val e :=
    co_row_inj0_sat_l Z.1 ..
  exact ⟨⟨e,eE⟩,(co_row_inj0_sat_l K.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((smem_delta_image_l I src tr (co_row_inj0_delta_l ..) ρ).mpr
      (sat.mpr ⟨c,cb,X,xb,R,rb,ic,cp,(co_inj0_iff_l K₀).mpr inj⟩))⟩

end YesMetaZFC.SetTheory.Pmax
