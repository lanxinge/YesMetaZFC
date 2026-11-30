import YesMetaZFC.SetTheory.Stationary.CountableLimitSeed
import YesMetaZFC.SetTheory.Stationary.FullPartition

/-! # 可数点塔的自然数闭包与旧序数坍缩 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate Ct_color_d / ct_color_m (A X F x t n) in M :=
  ⟪∃ a ∈ A, ∃ f, Sp_inter_d(X, t, a) ∧
    rd_entry0_sat_l(a, f, F) ∧ rd_entry0_sat_l(x, n, f)⟫

private set_predicate Ct_mark_d / ct_mark_m (A X F q x n) in M :=
  ⟪Ft_le_d(q, A) ∧ (∀ t ∈ q, Ct_color_d(A, X, F, x, t, n))⟫

private set_predicate Ct_label_d / ct_label_m (A X F q v) in M :=
  ⟪∃ x n, kpair0_sat_l(v, x, n) ∧ Ct_mark_d(A, X, F, q, x, n)⟫

private set_predicate Ct_pick_d / ct_pick_m (H D L ω x n) in M :=
  ⟪n ∈ ω ∧ (∃ q ∈ H, ∃ v ∈ D, kpair0_sat_l(v, x, n) ∧ rd_entry0_sat_l(q, v, L))⟫

variable (h : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l h
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private theorem ct_injection_choice_l {ω V Q A X : M.Domain} (carrier : Ct_carrier_d I ω V Q)
    (aQ : M.mem A Q) (union : M.IsUnionOf X A) :
    ∃ S F, M.IsSetFunctionFromTo I F A S ∧ ∀ a f, Rd_entry_d a f F → M.IsSetInjectionFromTo I f a ω := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I X ω
  obtain ⟨S,power⟩ := ZF.exists_powerSet Z P
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let φ : BinarySchema 1 := { code := closedₛ Formula.isInjectionFromTo kpair_convention_l .newest (.bound 1) (.bound 2) }
  have read a f : φ.denote ρ a f ↔ M.IsSetInjectionFromTo I f a ω :=
    readₛ Formula.satisfies_isInjectionFromTo_iff I Z.1 ..
  obtain ⟨F,fn,choice⟩ := ZFC.uniformize_formula_l I h φ ρ (X := A) (Y := S) (by
    intro a ha
    obtain ⟨f,fi⟩ := ((carrier A).mp aQ).2 a ha
    refine ⟨f,(power f).mpr (fun p hp => ?_),(read a f).mpr fi⟩
    obtain ⟨x,n,pair⟩ := fi.1.1.1 p hp
    have edge : Rd_entry_d x n f := ⟨p,pair,hp⟩
    exact (prod p).mpr ⟨x,(union x).mpr ⟨a,ha,fi.1.input_mem_of_pairMember edge⟩,
      n,fi.1.output_mem_of_pairMember edge,pair⟩)
  exact ⟨S,F,fn,fun a f edge => (read a f).mp (choice a f edge)⟩

private theorem ct_mark_refine_l {ω δ V A X S F x q : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I δ V) (union : M.IsUnionOf X A) (wX : M.MemberSubset ω X) (xX : M.mem x X)
    (fn : M.IsSetFunctionFromTo I F A S) (choice : ∀ a f, Rd_entry_d a f F → M.IsSetInjectionFromTo I f a ω)
    (cond : Ct_cond_d I ω V q) (qA : Ft_le_d q A) :
    ∃ T n, Ct_cond_d I ω V T ∧ Ft_le_d T q ∧ M.mem n ω ∧ Ct_mark_d A X F T x n := by
  obtain ⟨⟨qV,Y,P,uy,stat⟩,small⟩ := cond
  have sub := (ft_le_read_l Z.1 uy union qA).1
  obtain ⟨B,bstat,hB⟩ := ct_omega_fine_l Z hw stat (fun n hn => sub n (wX n hn))
  obtain ⟨C,cstat,hC⟩ := fs_fine_l I Z hw bstat (sub x xX)
  have cq : M.MemberSubset C q := fun t ht => ((hB t).mp ((hC t).mp ht).1).1
  let φ : BinarySchema 4 := {
    code := closedₛ ct_color_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  let ρ : Env M 4 := ⟨fun i => [A,X,F,x].get i,fun _ => A⟩
  have read t n : φ.denote ρ t n ↔ Ct_color_d A X F x t n := readₛ ct_color_sat_l Z.1 ..
  have color {t n} (hv : Ct_color_d A X F x t n) : M.mem n ω := by
    obtain ⟨a,_,f,_,af,xn⟩ := hv
    exact (choice a f af).1.output_mem_of_pairMember xn
  obtain ⟨K,hK,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := C) (target := Y) (by
    intro t ht
    obtain ⟨a,ha,cap⟩ := (ft_le_read_l Z.1 uy union qA).2 t (cq t ht)
    obtain ⟨f,_,af⟩ := fn.2.2 a ha
    obtain ⟨n,_,xn⟩ := (choice a f af).1.2.2 x ((cap x).mpr ⟨((hC t).mp ht).2,xX⟩)
    exact ⟨n,(read t n).mpr ⟨a,ha,f,cap,af,xn⟩⟩) (by
      intro t _ n n' hn hn'
      obtain ⟨a,_,f,cap,af,xn⟩ := (read t n).mp hn
      obtain ⟨a',_,f',cap',af',xn'⟩ := (read t n').mp hn'
      obtain rfl := cap.unique_l Z.1 cap'
      obtain rfl := fn.1.2 a f f' af af'
      exact (choice a f af).1.1.2 x n n' xn xn') (fun t n _ hy => sub n (wX n (color ((read t n).mp hy))))
  obtain ⟨n,T,_,tstat,hT⟩ := fs_normal_l I h hw cstat hK (fun t n tn => by
    obtain ⟨ht,hn⟩ := (graph t n).mp tn
    exact ((hB t).mp ((hC t).mp ht).1).2 n (color ((read t n).mp hn)))
  have tq : M.MemberSubset T q := fun t ht => cq t ((hT t).mp ht).1
  obtain ⟨tcond,tq'⟩ := ft_stationary_refine_l I Z hw rank ⟨qV,Y,P,uy,stat⟩ uy tq tstat
  have reads t (ht : M.mem t T) := (read t n).mp ((graph t n).mp ((hT t).mp ht).2).2
  obtain ⟨t,ht⟩ := tstat.2.2.1
  exact ⟨T,n,⟨tcond,fun t ht => small t (tq t ht)⟩,tq',color (reads t ht),
    ft_le_trans_l Z.1 tq' qA,reads⟩

/-- 严格低于塔高的地面序数在实际低塔扩张里可数。
    每个旧元素的自然数像由泛型接受的回归常值纤维给出。 -/
theorem ct_old_ordinal_count_l {ω δ V Q R α : M.Domain} (hw : M.IsOmega ω) (hω : M.mem ω δ)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (hα : M.mem α δ)
    (carrier : Ct_carrier_d I ω V Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
    {G : M.Domain → Prop} (gen : Generic_d M Q R Q G)
    (e : M.Domain → (extension_l M Z Q R Q G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z Q R Q G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M Q R Q G a (e a)) :
    let E := extension_l M Z Q R Q G
    E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l (ct_order_l Z carrier order) Z gen)))
      (e α) (e ω) := by
  let O := ct_order_l Z carrier order
  let E := extension_l M Z Q R Q G
  let z := preserves_zf_l O Z gen
  let J := kp_pair_l (ZF.modelsKP z)
  have aw := ZF.v_ordinal_mem_l I Z rank hα
  have ww := ZF.v_ordinal_mem_l I Z rank hω
  obtain ⟨Y,yV,ay,wy⟩ := v_joint_bound_l I rank aw ww
  obtain ⟨A,X,gA,union,cover⟩ := ct_generic_support_l h hw lim rank carrier order gen yV
  have wX := fun n hn => cover n (wy n hn)
  obtain ⟨S,F,fn,choice⟩ := ct_injection_choice_l h carrier (gen.proper A gA).1 union
  have choose x (hx : M.mem x α) : ∃ q n, G q ∧ M.mem n ω ∧ Ct_mark_d A X F q x n := by
    let ρ : Env M 5 := ⟨fun i => [A,X,F,x,ω].get i,fun _ => A⟩
    let φ : UnarySchema 5 := {
      code := closedₛ Formula.existsMem (.bound 5) (ct_mark_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) (.bound 5) .newest) }
    have read q : φ.denote ρ q ↔ ∃ n, M.mem n ω ∧ Ct_mark_d A X F q x n := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,ct_mark_sat_l Z.1]
      rfl
    obtain ⟨D,sep⟩ := ZF.separation_exists_d Z φ ρ Q
    obtain ⟨q,gq,qd⟩ := gen.meets A gA D (by
      intro p hp
      obtain ⟨T,n,tc,Tp,hn,mark⟩ := ct_mark_refine_l h hw rank union wX (cover x (ay x hx))
        fn choice ((carrier p).mp hp.1) ((order p A).mp hp.2.2).2.2
      have tQ := (carrier T).mpr tc
      exact ⟨T,⟨tQ,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ tQ),(order T p).mpr ⟨tQ,hp.1,Tp⟩⟩,
        (sep T).mpr ⟨tQ,(read T).mpr ⟨n,hn,mark⟩⟩⟩)
    obtain ⟨n,hn,mark⟩ := (read q).mp ((sep q).mp qd).2
    exact ⟨q,n,gq,hn,mark⟩
  have joint {p q x y n n'} (gp : G p) (gq : G q) (px : Ct_mark_d A X F p x n)
      (qy : Ct_mark_d A X F q y n') :
      ∃ a f, M.IsSetInjectionFromTo I f a ω ∧ Rd_entry_d x n f ∧ Rd_entry_d y n' f := by
    obtain ⟨T,gT,tp,tq⟩ := gen.directed p q gp gq
    obtain ⟨⟨_,Yt,_,ut,st⟩,_⟩ := (carrier T).mp (gen.proper T gT).1
    obtain ⟨⟨_,Yp,_,up,_⟩,_⟩ := (carrier p).mp (gen.proper p gp).1
    obtain ⟨⟨_,Yq,_,uq,_⟩,_⟩ := (carrier q).mp (gen.proper q gq).1
    obtain ⟨t,ht⟩ := st.2.2.1
    obtain ⟨v,hv,cv⟩ := (ft_le_read_l Z.1 ut up ((order T p).mp tp).2.2).2 t ht
    obtain ⟨w,hw',cw⟩ := (ft_le_read_l Z.1 ut uq ((order T q).mp tq).2.2).2 t ht
    obtain ⟨a,_,f,ca,af,xf⟩ := px.2 v hv
    obtain ⟨a',_,f',ca',af',yf⟩ := qy.2 w hw'
    have sa := (ft_le_read_l Z.1 up union px.1).1
    have sa' := (ft_le_read_l Z.1 uq union qy.1).1
    obtain rfl := Sp_inter_d.unique_l Z.1 (Sp_inter_d.comp_l sa cv ca) (Sp_inter_d.comp_l sa' cw ca')
    obtain rfl := fn.1.2 a f f' af af'
    exact ⟨a,f,choice a f af,xf,yf⟩
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I α ω
  obtain ⟨W,w⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) Q D
  let φ : BinarySchema 3 := { code := closedₛ ct_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  let σ : Env M 3 := ⟨fun i => [A,X,F].get i,fun _ => A⟩
  have sat q v : φ.denote σ q v ↔ ∃ x n, KPair_d M v x n ∧ Ct_mark_d A X F q x n := by
    simp only [φ,ct_label_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,ct_mark_sat_l Z.1,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨L,_,law⟩ := ZF.exists_setRelationOn_of_denote Z I φ σ W
  obtain ⟨H,hit,_⟩ := gen.value_set_l Z O e ground
  let ψ : BinarySchema 4 := { code := closedₛ ct_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  let τ : Env E 4 := ⟨fun i => [H,e D,e L,e ω].get i,fun _ => H⟩
  have spec x n : ψ.denote τ x n ↔ E.mem n (e ω) ∧
      ∃ q, E.mem q H ∧ ∃ v, E.mem v (e D) ∧ KPair_d E v x n ∧ Rd_entry_d q v (e L) := by
    simp only [ψ,ct_pick_m,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff,kpair0_sat_l z.1,rd_entry0_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  have read x n (hx : M.mem x α) (hn : M.mem n ω) :
      ψ.denote τ (e x) (e n) ↔ ∃ q, G q ∧ Ct_mark_d A X F q x n := by
    have em {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
    have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) z.1
    obtain ⟨v,pair⟩ := (I).total x n
    constructor
    · intro h
      obtain ⟨_,q,hq,v',hv',pair',entry⟩ := (spec _ _).mp h
      obtain ⟨q₀,gq,rfl⟩ := (hit q).mp hq
      obtain rfl := kpair_unique_l E z.1 pair' (image_kpair_l e ef pair)
      obtain ⟨u,m,p,mark⟩ := (sat _ _).mp ((law _ _).mp ((ee _ _ _).mpr entry)).2.2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M p pair
      exact ⟨q₀,gq,mark⟩
    · rintro ⟨q,gq,mark⟩
      have vD := (prod v).mpr ⟨x,hx,n,hn,pair⟩
      have qL := (law q v).mpr ⟨(w q).mpr (Or.inl (gen.proper q gq).1),
        (w v).mpr (Or.inr vD),(sat q v).mpr ⟨x,n,pair,mark⟩⟩
      exact (spec _ _).mpr ⟨em.mpr hn,e q,(hit _).mpr ⟨q,gq,rfl⟩,e v,em.mpr vD,
        image_kpair_l e ef pair,(ee _ _ _).mp qL⟩
  obtain ⟨f,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote z J ψ τ (source := e α) (target := e ω) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (ef α x).mp hx
    obtain ⟨q,n,gq,hn,m⟩ := choose a ha
    exact ⟨e n,(read a n ha hn).mpr ⟨q,gq,m⟩⟩) (by
      intro x hx n n' hn hn'
      obtain ⟨a,ha,rfl⟩ := (ef α x).mp hx
      obtain ⟨m,hm,rfl⟩ := (ef ω n).mp ((spec _ _).mp hn).1
      obtain ⟨m',hm',rfl⟩ := (ef ω n').mp ((spec _ _).mp hn').1
      obtain ⟨p,gp,pm⟩ := (read a m ha hm).mp hn
      obtain ⟨q,gq,qm⟩ := (read a m' ha hm').mp hn'
      obtain ⟨_,F,inj,fa,fa'⟩ := joint gp gq pm qm
      exact congrArg e (inj.1.1.2 a m m' fa fa')) (fun x n _ h => ((spec x n).mp h).1)
  refine ⟨f,ff,fun x y n xn yn => ?_⟩
  obtain ⟨a,ha,rfl⟩ := (ef α x).mp (ff.input_mem_of_pairMember xn)
  obtain ⟨b,hb,rfl⟩ := (ef α y).mp (ff.input_mem_of_pairMember yn)
  obtain ⟨m,hm,rfl⟩ := (ef ω n).mp (ff.output_mem_of_pairMember xn)
  obtain ⟨p,gp,pm⟩ := (read a m ha hm).mp ((graph _ _).mp xn).2
  obtain ⟨q,gq,qm⟩ := (read b m hb hm).mp ((graph _ _).mp yn).2
  obtain ⟨_,F,inj,fa,fb⟩ := joint gp gq pm qm
  exact congrArg e (inj.2 a b m fa fb)

end YesMetaZFC.SetTheory.Stationary

