import YesMetaZFC.SetTheory.Stationary.FullOmegaFine
import YesMetaZFC.SetTheory.Stationary.FullGenericNormal
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! # 可数点条件坍缩其支撑

在该条件上逐点选取支撑迹到 ω 的单射。细性与正规性使每个地面元素在泛型中取得一个
固定的自然数像。两个像可在共同加强的同一个点验证，因而这些像在扩张中组成实际单射。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate Ft_count_color_d / ft_count_color_m (A X F x t n) in M :=
  ⟪∃ a ∈ A, ∃ f, Sp_inter_d(X, t, a) ∧
    rd_entry0_sat_l(a, f, F) ∧ rd_entry0_sat_l(x, n, f)⟫

private set_predicate Ft_count_mark_d / ft_count_mark_m (A X F q x n) in M :=
  ⟪Ft_le_d(q, A) ∧ (∀ t ∈ q, Ft_count_color_d(A, X, F, x, t, n))⟫

private set_predicate Ft_count_label_d / ft_count_label_m (A X F q v) in M :=
  ⟪∃ x n, kpair0_sat_l(v, x, n) ∧ Ft_count_mark_d(A, X, F, q, x, n)⟫

private set_predicate Ft_count_pick_d / ft_count_pick_m (H D L ω x n) in M :=
  ⟪n ∈ ω ∧ (∃ q ∈ H, ∃ v ∈ D, kpair0_sat_l(v, x, n) ∧ rd_entry0_sat_l(q, v, L))⟫

variable (h : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l h
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem ft_count_injection_choice_l {ω A X : M.Domain} (union : M.IsUnionOf X A)
    (small : ∀ a, M.mem a A → M.CardinalLessOrEqual I a ω) :
    ∃ S F, M.IsSetFunctionFromTo I F A S ∧ ∀ a f, Rd_entry_d a f F → M.IsSetInjectionFromTo I f a ω := by
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I X ω
  obtain_dep ⟨S,power⟩ := ZF.exists_powerSet Z P
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let φ : BinarySchema 1 := { code := closedₛ Formula.isInjectionFromTo kpair_convention_l .newest (.bound 1) (.bound 2) }
  have read a f : φ.denote ρ a f ↔ M.IsSetInjectionFromTo I f a ω :=
    readₛ Formula.satisfies_isInjectionFromTo_iff I Z.1 ..
  obtain_dep ⟨F,fn,choice⟩ := ZFC.uniformize_formula_l I h φ ρ (X := A) (Y := S) (by
    intro a ha
    obtain_dep ⟨f,fi⟩ := small a ha
    refine ⟨f,(power f).mpr (fun p hp => ?_),(read a f).mpr fi⟩
    obtain_dep ⟨x,n,pair⟩ := fi.1.1.1 p hp
    have edge : Rd_entry_d x n f := ⟨p,pair,hp⟩
    exact (prod p).mpr ⟨x,(union x).mpr ⟨a,ha,fi.1.input_mem_of_pairMember edge⟩,
      n,fi.1.output_mem_of_pairMember edge,pair⟩)
  exact ⟨S,F,fn,fun a f edge => (read a f).mp (choice a f edge)⟩

private theorem ft_count_mark_refine_l {ω δ V A X S F x q : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I δ V) (union : M.IsUnionOf X A) (wX : M.MemberSubset ω X) (xX : M.mem x X)
    (fn : M.IsSetFunctionFromTo I F A S) (choice : ∀ a f, Rd_entry_d a f F → M.IsSetInjectionFromTo I f a ω)
    (cond : Ft_cond_d I ω V q) (qA : Ft_le_d q A) :
    ∃ T n, Ft_cond_d I ω V T ∧ M.MemberSubset T q ∧ Ft_le_d T q ∧ M.mem n ω ∧
      Ft_count_mark_d A X F T x n := by
  obtain_dep ⟨qV,Y,P,uy,stat⟩ := cond
  have sub := (ft_le_read_l Z.1 uy union qA).1
  obtain_dep ⟨B,bstat,hB⟩ := fs_omega_fine_l Z hw stat (fun n hn => sub n (wX n hn))
  obtain_dep ⟨C,cstat,hC⟩ := fs_fine_l I Z hw bstat (sub x xX)
  have cq : M.MemberSubset C q := fun t ht => ((hB t).mp ((hC t).mp ht).1).1
  let φ : BinarySchema 4 := {
    code := closedₛ ft_count_color_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  let ρ : Env M 4 := ⟨fun i => [A,X,F,x].get i,fun _ => A⟩
  have read t n : φ.denote ρ t n ↔ Ft_count_color_d A X F x t n := readₛ ft_count_color_sat_l Z.1 ..
  have color {t n} (hv : Ft_count_color_d A X F x t n) : M.mem n ω := by
    obtain_dep ⟨a,_,f,_,af,xn⟩ := hv
    exact (choice a f af).1.output_mem_of_pairMember xn
  obtain_dep ⟨K,hK,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := C) (target := Y) (by
    intro t ht
    obtain_dep ⟨a,ha,cap⟩ := (ft_le_read_l Z.1 uy union qA).2 t (cq t ht)
    obtain_dep ⟨f,_,af⟩ := fn.2.2 a ha
    obtain_dep ⟨n,_,xn⟩ := (choice a f af).1.2.2 x ((cap x).mpr ⟨((hC t).mp ht).2,xX⟩)
    exact ⟨n,(read t n).mpr ⟨a,ha,f,cap,af,xn⟩⟩) (by
      intro t _ n n' hn hn'
      obtain_dep ⟨a,_,f,cap,af,xn⟩ := (read t n).mp hn
      obtain_dep ⟨a',_,f',cap',af',xn'⟩ := (read t n').mp hn'
      obtain rfl := cap.unique_l Z.1 cap'
      obtain rfl := fn.1.2 a f f' af af'
      exact (choice a f af).1.1.2 x n n' xn xn') (fun t n _ hy => sub n (wX n (color ((read t n).mp hy))))
  obtain_dep ⟨n,T,_,tstat,hT⟩ := fs_normal_l I h hw cstat hK (fun t n tn => by
    obtain_dep ⟨ht,hn⟩ := (graph t n).mp tn
    exact ((hB t).mp ((hC t).mp ht).1).2 n (color ((read t n).mp hn)))
  have tq : M.MemberSubset T q := fun t ht => cq t ((hT t).mp ht).1
  obtain_dep ⟨tcond,tq'⟩ := ft_stationary_refine_l I Z hw rank ⟨qV,Y,P,uy,stat⟩ uy tq tstat
  have reads t (ht : M.mem t T) := (read t n).mp ((graph t n).mp ((hT t).mp ht).2).2
  obtain_dep ⟨t,ht⟩ := tstat.2.2.1
  exact_pack ⟨T,n,tcond,tq,tq',color (reads t ht),
    ft_le_trans_l Z.1 tq' qA,reads⟩

/-- 泛型命中一个可数点条件时，其支撑在实际塔扩张中可数。 -/
theorem ft_countable_condition_l {ω δ V Q R A X : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I δ V) (carrier : Ft_refines_d I ω V Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
    (O : Cond_order_d M Q R Q) {G : M.Domain → Prop} (gen : Generic_d M Q R Q G)
    (ga : G A) (union : M.IsUnionOf X A) (wX : M.MemberSubset ω X)
    (small : ∀ a, M.mem a A → M.CardinalLessOrEqual I a ω)
    (e : M.Domain → (extension_l M Z Q R Q G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z Q R Q G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M Q R Q G a (e a)) :
    let E := extension_l M Z Q R Q G
    E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))) (e X) (e ω) := by
  let E := extension_l M Z Q R Q G
  let z := preserves_zf_l O Z gen
  let J := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨S,F,fn,choice⟩ := ft_count_injection_choice_l h union small
  have choose x (hx : M.mem x X) : ∃ q n, G q ∧ M.mem n ω ∧ Ft_count_mark_d A X F q x n := by
    let ρ : Env M 5 := ⟨fun i => [A,X,F,x,ω].get i,fun _ => A⟩
    let φ : UnarySchema 5 := {
      code := closedₛ Formula.existsMem (.bound 5) (ft_count_mark_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) (.bound 5) .newest) }
    have read q : φ.denote ρ q ↔ ∃ n, M.mem n ω ∧ Ft_count_mark_d A X F q x n := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,ft_count_mark_sat_l Z.1]
      rfl
    obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z φ ρ Q
    obtain_dep ⟨q,gq,qd⟩ := gen.meets A ga D (by
      intro p hp
      obtain_dep ⟨T,n,tc,sub,Tp,hn,mark⟩ := ft_count_mark_refine_l h hw rank union wX hx
        fn choice (carrier.valid p hp.1) ((order p A).mp hp.2.2).2.2
      have tQ := carrier.subset p T hp.1 sub tc
      exact ⟨T,⟨tQ,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ tQ),(order T p).mpr ⟨tQ,hp.1,Tp⟩⟩,
        (sep T).mpr ⟨tQ,(read T).mpr ⟨n,hn,mark⟩⟩⟩)
    obtain_dep ⟨n,hn,mark⟩ := (read q).mp ((sep q).mp qd).2
    exact ⟨q,n,gq,hn,mark⟩
  have joint {p q x y n n'} (gp : G p) (gq : G q) (px : Ft_count_mark_d A X F p x n)
      (qy : Ft_count_mark_d A X F q y n') :
      ∃ a f, M.IsSetInjectionFromTo I f a ω ∧ Rd_entry_d x n f ∧ Rd_entry_d y n' f := by
    obtain_dep ⟨T,gT,tp,tq⟩ := gen.directed p q gp gq
    obtain_dep ⟨_,Yt,_,ut,st⟩ := carrier.valid T (gen.proper T gT).1
    obtain_dep ⟨_,Yp,_,up,_⟩ := carrier.valid p (gen.proper p gp).1
    obtain_dep ⟨_,Yq,_,uq,_⟩ := carrier.valid q (gen.proper q gq).1
    obtain_dep ⟨t,ht⟩ := st.2.2.1
    obtain_dep ⟨v,hv,cv⟩ := (ft_le_read_l Z.1 ut up ((order T p).mp tp).2.2).2 t ht
    obtain_dep ⟨w,hw',cw⟩ := (ft_le_read_l Z.1 ut uq ((order T q).mp tq).2.2).2 t ht
    obtain_dep ⟨a,_,f,ca,af,xf⟩ := px.2 v hv
    obtain_dep ⟨a',_,f',ca',af',yf⟩ := qy.2 w hw'
    have sa := (ft_le_read_l Z.1 up union px.1).1
    have sa' := (ft_le_read_l Z.1 uq union qy.1).1
    obtain rfl := Sp_inter_d.unique_l Z.1 (Sp_inter_d.comp_l sa cv ca) (Sp_inter_d.comp_l sa' cw ca')
    obtain rfl := fn.1.2 a f f' af af'
    exact ⟨a,f,choice a f af,xf,yf⟩
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I X ω
  obtain_dep ⟨W,w⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) Q D
  let φ : BinarySchema 3 := { code := closedₛ ft_count_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  let σ : Env M 3 := ⟨fun i => [A,X,F].get i,fun _ => A⟩
  have sat q v : φ.denote σ q v ↔ ∃ x n, KPair_d M v x n ∧ Ft_count_mark_d A X F q x n := by
    simp only [φ,ft_count_label_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,ft_count_mark_sat_l Z.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨L,_,law⟩ := ZF.exists_setRelationOn_of_denote Z I φ σ W
  obtain_dep ⟨H,hit,_⟩ := gen.value_set_l Z O e ground
  let ψ : BinarySchema 4 := { code := closedₛ ft_count_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  let τ : Env E 4 := ⟨fun i => [H,e D,e L,e ω].get i,fun _ => H⟩
  have spec x n : ψ.denote τ x n ↔ E.mem n (e ω) ∧
      ∃ q, E.mem q H ∧ ∃ v, E.mem v (e D) ∧ KPair_d E v x n ∧ Rd_entry_d q v (e L) := by
    simp only [ψ,ft_count_pick_m,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff,kpair0_sat_l z.1,rd_entry0_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  have read x n (hx : M.mem x X) (hn : M.mem n ω) :
      ψ.denote τ (e x) (e n) ↔ ∃ q, G q ∧ Ft_count_mark_d A X F q x n := by
    have em {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
    have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) z.1
    obtain_dep ⟨v,pair⟩ := (I).total x n
    constructor
    · intro h
      obtain_dep ⟨_,q,hq,v',hv',pair',entry⟩ := (spec _ _).mp h
      obtain ⟨q₀,gq,rfl⟩ := (hit q).mp hq
      obtain rfl := kpair_unique_l E z.1 pair' (image_kpair_l e ef pair)
      obtain_dep ⟨u,m,p,mark⟩ := (sat _ _).mp ((law _ _).mp ((ee _ _ _).mpr entry)).2.2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M p pair
      exact ⟨q₀,gq,mark⟩
    · rintro ⟨q,gq,mark⟩
      have vD := (prod v).mpr ⟨x,hx,n,hn,pair⟩
      have qL := (law q v).mpr ⟨(w q).mpr (Or.inl (gen.proper q gq).1),
        (w v).mpr (Or.inr vD),(sat q v).mpr ⟨x,n,pair,mark⟩⟩
      exact (spec _ _).mpr ⟨em.mpr hn,e q,(hit _).mpr ⟨q,gq,rfl⟩,e v,em.mpr vD,
        image_kpair_l e ef pair,(ee _ _ _).mp qL⟩
  obtain_dep ⟨f,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote z J ψ τ (source := e X) (target := e ω) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (ef X x).mp hx
    obtain_dep ⟨q,n,gq,hn,m⟩ := choose a ha
    exact ⟨e n,(read a n ha hn).mpr ⟨q,gq,m⟩⟩) (by
      intro x hx n n' hn hn'
      obtain ⟨a,ha,rfl⟩ := (ef X x).mp hx
      obtain ⟨m,hm,rfl⟩ := (ef ω n).mp ((spec _ _).mp hn).1
      obtain ⟨m',hm',rfl⟩ := (ef ω n').mp ((spec _ _).mp hn').1
      obtain_dep ⟨p,gp,pm⟩ := (read a m ha hm).mp hn
      obtain_dep ⟨q,gq,qm⟩ := (read a m' ha hm').mp hn'
      obtain_dep ⟨_,F,inj,fa,fa'⟩ := joint gp gq pm qm
      exact congrArg e (inj.1.1.2 a m m' fa fa')) (fun x n _ h => ((spec x n).mp h).1)
  refine ⟨f,ff,fun x y n xn yn => ?_⟩
  obtain ⟨a,ha,rfl⟩ := (ef X x).mp (ff.input_mem_of_pairMember xn)
  obtain ⟨b,hb,rfl⟩ := (ef X y).mp (ff.input_mem_of_pairMember yn)
  obtain ⟨m,hm,rfl⟩ := (ef ω n).mp (ff.output_mem_of_pairMember xn)
  obtain_dep ⟨p,gp,pm⟩ := (read a m ha hm).mp ((graph _ _).mp xn).2
  obtain_dep ⟨q,gq,qm⟩ := (read b m hb hm).mp ((graph _ _).mp yn).2
  obtain_dep ⟨_,F,inj,fa,fb⟩ := joint gp gq pm qm
  exact congrArg e (inj.2 a b m fa fb)

end YesMetaZFC.SetTheory.Stationary
