import YesMetaZFC.SetTheory.Pmax.Closure.NameLimitStep
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # 从名称运行初段取得包含指定旧根的实际共尾子链 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Cl_prefix_select_d / cl_prefix_select_m (ω β z t C T d E) in M :=
  ⟪Fn0_d(ω,β,d) ∧ Fn0_d(ω,T,E) ∧ rd_entry0_sat_l(z,t,d) ∧
    (∀ j ∈ ω, ∀ i ∈ j, ∀ a ∈ β, ∀ b ∈ β,
      rd_entry0_sat_l(i,a,d) → rd_entry0_sat_l(j,b,d) → a ∈ b) ∧
    (∀ a ∈ β, ∃ i ∈ ω, ∃ b ∈ β, rd_entry0_sat_l(i,b,d) ∧ a ∈ b) ∧
    (∀ i ∈ ω, ∃ a ∈ β, ∃ p ∈ T, rd_entry0_sat_l(i,a,d) ∧
      rd_entry0_sat_l(a,p,C) ∧ rd_entry0_sat_l(i,p,E))⟫

private theorem cl_prefix_select_delta_l {n} (ω β z t C T d E : Term n) :
    (cl_prefix_select_m ω β z t C T d E).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))))))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))))
      (.forallMem _ (.existsMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))))

private noncomputable def cl_prefix_select_body_l : Formula 1 8 :=
  cl_prefix_select_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 2) (.bound 1) .newest

private theorem cl_prefix_select_closed_l : cl_prefix_select_body_l.FreeClosed :=
  cl_prefix_select_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

private noncomputable def cl_prefix_select_form_l : Kh_form_m 5 :=
  .existsE (.existsE (.existsE (Kh_form_m.of_formula_l cl_prefix_select_body_l cl_prefix_select_closed_l)))

private theorem cl_prefix_select_truth_l (ext : Extensional M) {P : M.Domain → Prop} (A : M.Domain)
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) (v : Fin 5 → M.Domain) (own : ∀ j, P (v j)) :
    Kh_truth_d A P cl_prefix_select_form_l v ↔
      ∃ T, P T ∧ ∃ d, P d ∧ ∃ E, P E ∧ Cl_prefix_select_d (v 0) (v 1) (v 2) (v 3) (v 4) T d E := by
  change (∃ T, P T ∧ ∃ d, P d ∧ ∃ E, P E ∧
    Kh_truth_d A P (Kh_form_m.of_formula_l cl_prefix_select_body_l cl_prefix_select_closed_l)
      (Fin.cases E (Fin.cases d (Fin.cases T v)))) ↔ _
  refine exists_congr fun T => and_congr_right fun t => exists_congr fun d => and_congr_right fun h =>
    exists_congr fun E => and_congr_right fun e => ?_
  let w : Fin 8 → M.Domain := Fin.cases E (Fin.cases d (Fin.cases T v))
  let ρ : Env M 8 := ⟨w,fun _ => E⟩
  exact (kh_delta0_truth_l ext A tr cl_prefix_select_body_l cl_prefix_select_closed_l
    (cl_prefix_select_delta_l ..) w (Fin.cases e (Fin.cases h (Fin.cases t own))) e).trans
      (cl_prefix_select_sat_l ext ρ (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 2)
        (.bound 1) .newest)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 任意指定的旧阶段成为子链首项。索引图和条件图同时在原准备行内遗传可数。 -/
theorem Co_prepared_q_d.name_prefix_chain_l {ω Ω A z X p₀ u x β t C H : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    (limβ : M.IsLimitOrdinal β) (tβ : M.mem t β) (βκ : M.mem β Q.k.val)
    (cH : Kh_counted_in_d Q.D ω C) (cf : M.IsSetFunction I C) (cd : M.IsDomainOf I β C) :
    ∃ d E, Kh_counted_in_d Q.D ω d ∧ Kh_counted_in_d Q.D ω E ∧
      M.IsSetFunctionFromTo I d ω β ∧ M.IsSetFunction I E ∧ M.IsDomainOf I ω E ∧ Rd_entry_d z t d ∧
      (∀ i j a b, M.mem i j → Rd_entry_d i a d → Rd_entry_d j b d → M.mem a b) ∧
      (∀ a, M.mem a β → ∃ i b, Rd_entry_d i b d ∧ M.mem a b) ∧
      ∀ i p, Rd_entry_d i p E ↔ ∃ a, Rd_entry_d i a d ∧ Rd_entry_d a p C := by
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  have oz := Z.1.eq_of_same_members o z fun y => iff_of_false (empty y) (zero y)
  subst o
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have limΩ := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨q,code⟩ := Q.code
  let P := Q.condition_l CM (p := q) code
  have kΩ := co_critical_countable_l Z hΩ Q.transitive Q.count
    (cl_condition_height_l Z P).2.2.1 Q.k.property
  have βΩ := hΩ.1.transitive Q.k.val kΩ β βκ
  have βH := co_below_height_counted_l CM P βκ
  have zΩ := hΩ.1.transitive ω wΩ z ow
  have elem := Q.root_hc_l CM hw zΩ zero
  have ωH : Kh_counted_in_d Q.D ω ω := by
    have wk := (smem_member_l I Q.src.1 Q.src.2 Q.w Q.k).mp
      (cl_omega_below_hartogs_l Q.kpD Q.omega Q.height)
    have wκ : M.mem ω Q.k.val := Eq.mp (congrArg (fun t => M.mem t Q.k.val) Q.omega_eq) wk
    exact co_below_height_counted_l CM P wκ
  let v : Fin 5 → M.Domain := fun j => [ω,β,z,t,C].get j
  have own : ∀ j, Kh_counted_in_d Q.D ω (v j) :=
    Fin.cases ωH (Fin.cases βH (Fin.cases (ωH.transitive_l ow) (Fin.cases (βH.transitive_l tβ)
      (Fin.cases cH (fun j => j.elim0)))))
  have hc {a} (ha : Kh_counted_in_d Q.D ω a) : Hmem_d I Ω a := by
    obtain_dep ⟨T,_,f,_,cov⟩ := ha
    exact (kc_cover_hmem_l Z hΩ wΩ).mp ⟨T,f,cov⟩
  obtain_dep ⟨T,_,f,_,cover⟩ := cH
  have hT := (kh_cover_members_l Z hw limΩ wΩ hH cover).1
  have cf' : M.IsSetFunctionFromTo I C β T := ⟨cf,cd,fun i iβ => by
    obtain_dep ⟨p,r,tag,rC⟩ := (cd i).mp iβ
    obtain_dep ⟨s,sr,ps⟩ := (kpair_union_l M tag p).mpr (.inr rfl)
    have tr := cover.1
    exact ⟨p,tr s (tr r (tr C cover.2.1 r rC) s sr) p ps,⟨r,tag,rC⟩⟩⟩
  have cofβ : M.IsCofinalSubset β β := ⟨limβ,fun _ h => h,fun a =>
    ⟨limβ.2.2 a,fun ⟨b,hb,ab⟩ => limβ.1.transitive b hb a ab⟩⟩
  obtain_dep ⟨d,df,dc,dz⟩ := ZF.cc_strict_cofinal_from_l I Z hw cofβ ((hΩ.2 β limβ.1).mp βΩ) tβ
  obtain_dep ⟨E,ef,er⟩ := ZF.exists_compositionFunction Z I df cf'
  have hdf := kq_function_hmem_l Z hw limΩ wΩ hH (ZF.h_ordinal_l I Z limΩ hH wΩ)
    (ZF.h_ordinal_l I Z limΩ hH βΩ) df
  have hef := kq_function_hmem_l Z hw limΩ wΩ hH (ZF.h_ordinal_l I Z limΩ hH wΩ) hT ef
  obtain_dep ⟨B,br⟩ := rd_fun_exists_l K .range d d d
  have ub := (dc.range_isCofinalSubset Z.1 br).2.2
  have spec : Cl_prefix_select_d ω β z t C T d E := by
    refine_pack ⟨fn0_of_function_l K df,fn0_of_function_l K ef,dz z zero,?_,?_,?_⟩
    · intro j jw i ij a _ b _ ia jb
      exact dc.isIncreasing.2 i (df.input_mem_of_pairMember ia) j jw ij a b ia jb
    · intro a aβ
      obtain_dep ⟨b,bB,ab⟩ := (ub a).mp aβ
      obtain_dep ⟨i,ib⟩ := (br b).mp bB
      exact_pack ⟨i,df.input_mem_of_pairMember ib,b,df.output_mem_of_pairMember ib,ib,ab⟩
    · intro i iw
      obtain_dep ⟨a,aβ,ia⟩ := df.2.2 i iw
      obtain_dep ⟨p,pT,ap⟩ := cf'.2.2 a aβ
      exact_pack ⟨a,aβ,p,pT,ia,ap,(er i p).mpr ⟨iw,a,ia,ap⟩⟩
  have trH := ZF.h_transitive_l I Z hH
  have tr : ∀ a, Hmem_d I Ω a → ∀ b, M.mem b a → Hmem_d I Ω b :=
    fun a ha b hb => (hH b).mp (trH a ((hH a).mpr ha) b hb)
  have ambient := (cl_prefix_select_truth_l Z.1 A tr v (fun j => hc (own j))).mpr
    ⟨T,(hH _).mp hT,d,(hH _).mp hdf,E,(hH _).mp hef,spec⟩
  obtain_dep ⟨T,_,d,dh,E,eh,df',ef',zt,inc,cof,read⟩ :=
    (cl_prefix_select_truth_l Z.1 Q.A₀ (fun _ h _ m => h.transitive_l m) v own).mp
      ((elem 5 cl_prefix_select_form_l v own).mpr ambient)
  let df := fn0_function_l K df'
  let ef := fn0_function_l K ef'
  refine_pack ⟨d,E,dh,eh,df,ef.1,ef.2.1,zt,?_,?_,?_⟩
  · intro i j a b ij ia jb
    exact inc j (df.input_mem_of_pairMember jb) i ij a (df.output_mem_of_pairMember ia)
      b (df.output_mem_of_pairMember jb) ia jb
  · intro a aβ
    obtain_dep ⟨i,_,b,_,ib,ab⟩ := cof a aβ
    exact ⟨i,b,ib,ab⟩
  · intro i p
    constructor
    · intro ip
      obtain_dep ⟨a,_,r,_,ia,ar,ir⟩ := read i (ef.input_mem_of_pairMember ip)
      exact ⟨a,ia,(ef.1.2 i r p ir ip) ▸ ar⟩
    · rintro ⟨a,ia,ap⟩
      obtain_dep ⟨b,_,r,_,ib,br,ir⟩ := read i (df.input_mem_of_pairMember ia)
      have eq := df.1.2 i b a ib ia
      exact (cf.2 a r p (eq ▸ br) ap) ▸ ir

/- 两份并集用同一组实际根坐标检查，反射后逐成员识别。 -/
variable (k : M.Models KP) in
private set_predicate Cl_prefix_coord_d / cl_prefix_coord_m (ω E T i h a) in M using k, k.1 :=
  ⟪∃ p ∈ T, ∃ D ∈ T, ∃ J ∈ T, rd_entry0_sat_l(i,p,E) ∧ rt_tuple0_sat_l(consₛ(D,consₛ(J,constₛ(1,a))),p)
    ∧ Cl_upper_height_d(D,ω,h)⟫

private theorem cl_prefix_coord_delta_l {n} (ω E T i h a : Term n) :
    (cl_prefix_coord_m ω E T i h a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rt_tuple0_delta_l ..) (cl_height0_delta_l ..)))))

variable (k : M.Models KP) in
private set_predicate Cl_prefix_unions_d / cl_prefix_unions_m (ω E T δ b) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(δ) ∧ (∀ i ∈ ω, ∃ h ∈ δ, ∃ a ∈ T, Cl_prefix_coord_d(ω,E,T,i,h,a) ∧ a ⊆ b) ∧
    (∀ x ∈ δ, ∃ i ∈ ω, ∃ h ∈ δ, ∃ a ∈ T, Cl_prefix_coord_d(ω,E,T,i,h,a) ∧ x ∈ h) ∧
    (∀ x ∈ b, ∃ i ∈ ω, ∃ h ∈ δ, ∃ a ∈ T, Cl_prefix_coord_d(ω,E,T,i,h,a) ∧ x ∈ a)⟫

private theorem cl_prefix_unions_delta_l {n} (ω E T δ b : Term n) :
    (cl_prefix_unions_m ω E T δ b).IsDelta0 :=
  .conj (KP.ord0_delta_l _) <|
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (cl_prefix_coord_delta_l ..) (.atom ..)))))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (cl_prefix_coord_delta_l ..) (.mem ..))))))
      (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (cl_prefix_coord_delta_l ..) (.mem ..)))))))

private noncomputable def cl_prefix_unions_body_l : Formula 1 5 :=
  cl_prefix_unions_m (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest

private theorem cl_prefix_unions_closed_l : cl_prefix_unions_body_l.FreeClosed :=
  cl_prefix_unions_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

private noncomputable def cl_prefix_unions_form_l : Kh_form_m 2 :=
  .existsE (.existsE (.existsE (Kh_form_m.of_formula_l cl_prefix_unions_body_l cl_prefix_unions_closed_l)))

private theorem cl_prefix_unions_truth_l (k : M.Models KP) {P : M.Domain → Prop} (A : M.Domain)
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) (v : Fin 2 → M.Domain) (own : ∀ j, P (v j)) :
    Kh_truth_d A P cl_prefix_unions_form_l v ↔
      ∃ T, P T ∧ ∃ δ, P δ ∧ ∃ b, P b ∧ Cl_prefix_unions_d (v 0) (v 1) T δ b := by
  change (∃ T, P T ∧ ∃ δ, P δ ∧ ∃ b, P b ∧
    Kh_truth_d A P (Kh_form_m.of_formula_l cl_prefix_unions_body_l cl_prefix_unions_closed_l)
      (Fin.cases b (Fin.cases δ (Fin.cases T v)))) ↔ _
  refine exists_congr fun T => and_congr_right fun t => exists_congr fun δ => and_congr_right fun h =>
    exists_congr fun b => and_congr_right fun a => ?_
  let w : Fin 5 → M.Domain := Fin.cases b (Fin.cases δ (Fin.cases T v))
  let ρ : Env M 5 := ⟨w,fun _ => b⟩
  exact (kh_delta0_truth_l k.1 A tr cl_prefix_unions_body_l cl_prefix_unions_closed_l
    (cl_prefix_unions_delta_l ..) w (Fin.cases a (Fin.cases h (Fin.cases t own))) a).trans
      (cl_prefix_unions_sat_l k ρ (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest)

/-- 原准备行读回极限行表的精确高度与参数。反射出的坐标由实际根逐项唯一确定。 -/
theorem Co_prepared_q_d.name_chain_unions_l {ω Ω A z X p₀ u x E H : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    (eH : Kh_counted_in_d Q.D ω E) (ef : M.IsSetFunction I E) (ed : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (R : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P R) :
    ∃ δ a F N J V, M.IsLimitOrdinal δ ∧ M.mem δ Q.k.val ∧
      Kh_counted_in_d Q.D ω δ ∧ Kh_counted_in_d Q.D ω a ∧ Cl_limit_row_table_d CM ω Ω z δ a E F N J V ∧
      (∀ x, M.mem x δ ↔ ∃ i p, Rd_entry_d i p E ∧ ∃ P : Co_pmax_condition_d Z ω Ω z p, M.mem x P.k.val) ∧
      (∀ x, M.mem x a ↔ ∃ i p, Rd_entry_d i p E ∧ ∃ P : Co_pmax_condition_d Z ω Ω z p, M.mem x P.a.val) ∧
      (∀ i r, Rd_entry_d i r F → M.mem r V) := by
  obtain_dep ⟨δ,b,F,N,J,V,lim,δΩ,rows,hu,au,archives⟩ := cl_descending_limit_table_l CM wf hw zero hΩ ef ed step
  have high {i p} (ip : Rd_entry_d i p E) (P : Co_pmax_condition_d Z ω Ω z p) : M.mem P.k.val δ := by
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i ((ed i).mpr ⟨p,ip⟩)
    obtain_dep ⟨q,jq⟩ := (ed j).mp jw
    obtain_dep ⟨R,S,rs⟩ := step s ip jq
    have D : R.D = P.D := congrFun (rt_tuple_inj_l R.code P.code) 0
    have h : Cl_upper_height_d P.D ω R.k.val := Eq.mp
      (congrArg (fun T => Cl_upper_height_d T ω R.k.val) D) (cl_condition_height_l Z R)
    have eq := cl_upper_height_unique_l Z h (cl_condition_height_l Z P)
    have lt : M.mem P.k.val S.k.val := Eq.mp
      (congrArg (fun k => M.mem k S.k.val) eq) (co_strength_height_strict_l Z R S rs)
    exact (hu _).mpr ⟨j,q,jq,S,lt⟩
  have roots i (iw : M.mem i ω) : ∃ p, Rd_entry_d i p E ∧ Nonempty (Co_pmax_condition_d Z ω Ω z p) := by
    obtain_dep ⟨p,ip⟩ := (ed i).mp iw
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨q,jq⟩ := (ed j).mp jw
    obtain_dep ⟨P,_,_⟩ := step s ip jq
    exact ⟨p,ip,⟨P⟩⟩
  have read {T i p h a} (ip : Rd_entry_d i p E) (P : Co_pmax_condition_d Z ω Ω z p)
      (w : Cl_prefix_coord_d ω E T i h a) : h = P.k.val ∧ a = P.a.val := by
    obtain_dep ⟨q,_,D,_,J₀,_,iq,tag,height⟩ := w
    have eq := rt_tuple_inj_l (ef.2 i q p iq ip ▸ tag) P.code
    have hd : D = P.D := congrFun eq 0
    exact ⟨cl_upper_height_unique_l Z (hd ▸ height) (cl_condition_height_l Z P),congrFun eq 2⟩
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have limΩ := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨T,tD,f,fD,cover⟩ := eH
  have make {i p} (ip : Rd_entry_d i p E) (P : Co_pmax_condition_d Z ω Ω z p) :
      M.mem P.a.val T ∧ Cl_prefix_coord_d ω E T i P.k.val P.a.val := by
    obtain_dep ⟨r,tag,rE⟩ := ip
    obtain_dep ⟨s,sr,ps⟩ := (kpair_union_l M tag p).mpr (.inr rfl)
    have tr := cover.1
    have pT := tr s (tr r (tr E cover.2.1 r rE) s sr) p ps
    have pr := Rt_tuple_d.members_l P.code tr pT
    exact_pack ⟨pr 2,p,pT,P.D,pr 0,P.J.val,pr 1,⟨r,tag,rE⟩,P.code,cl_condition_height_l Z P⟩
  have spec : Cl_prefix_unions_d ω E T δ b := by
    refine ⟨lim.1, ?_,?_,?_⟩
    · intro i iw
      obtain ⟨p,ip,⟨P⟩⟩ := roots i iw
      obtain_dep ⟨aT,coord⟩ := make ip P
      exact_pack ⟨P.k.val,high ip P,P.a.val,aT,coord,fun x xa => (au x).mpr ⟨i,p,ip,P,xa⟩⟩
    · intro x hx
      obtain_dep ⟨i,p,ip,P,xh⟩ := (hu x).mp hx
      obtain_dep ⟨aT,coord⟩ := make ip P
      exact_pack ⟨i,(ed i).mpr ⟨p,ip⟩,P.k.val,high ip P,P.a.val,aT,coord,xh⟩
    · intro x hx
      obtain_dep ⟨i,p,ip,P,xa⟩ := (au x).mp hx
      obtain_dep ⟨aT,coord⟩ := make ip P
      exact_pack ⟨i,(ed i).mpr ⟨p,ip⟩,P.k.val,high ip P,P.a.val,aT,coord,xa⟩
  obtain_dep ⟨q,code⟩ := Q.code
  let P := Q.condition_l CM (p := q) code
  have wk := (smem_member_l I Q.src.1 Q.src.2 Q.w Q.k).mp (cl_omega_below_hartogs_l Q.kpD Q.omega Q.height)
  have wκ : M.mem ω Q.k.val := Eq.mp (congrArg (fun t => M.mem t Q.k.val) Q.omega_eq) wk
  obtain_dep ⟨o,o0,ow⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members o z fun y => iff_of_false (o0 y) (zero y)
  subst o
  have elem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z ow) zero
  let v : Fin 2 → M.Domain := Fin.cases ω (fun _ => E)
  have own : ∀ j, Kh_counted_in_d Q.D ω (v j) :=
    Fin.cases (co_below_height_counted_l CM P wκ) (fun _ => ⟨T,tD,f,fD,cover⟩)
  have hc {a} (ha : Kh_counted_in_d Q.D ω a) : Hmem_d I Ω a := by
    obtain_dep ⟨T,_,f,_,cov⟩ := ha
    exact (kc_cover_hmem_l Z hΩ wΩ).mp ⟨T,f,cov⟩
  have trH := ZF.h_transitive_l I Z hH
  have tr : ∀ a, Hmem_d I Ω a → ∀ b, M.mem b a → Hmem_d I Ω b :=
    fun a ha b hb => (hH b).mp (trH a ((hH a).mpr ha) b hb)
  have tH := (kh_cover_members_l Z hw limΩ wΩ hH cover).1
  have sub : M.MemberSubset b δ := by
    intro x xb
    obtain_dep ⟨i,p,ip,R,xa⟩ := (au x).mp xb
    exact (hu x).mpr ⟨i,p,ip,R,cl_condition_parameter_subset_l Z R x xa⟩
  have dH := ZF.h_ordinal_l I Z limΩ hH δΩ
  have bH := ZF.h_subsets_l I Z limΩ hH dH b sub
  have ambient := (cl_prefix_unions_truth_l K A tr v (fun j => hc (own j))).mpr
    ⟨T,(hH _).mp tH,δ,(hH _).mp dH,b,(hH _).mp bH,spec⟩
  obtain_dep ⟨T',_,γ,γH,c,cH,oγ,all,hs,aps⟩ :=
    (cl_prefix_unions_truth_l K Q.A₀ (fun _ h _ m => h.transitive_l m) v own).mp
      ((elem 2 cl_prefix_unions_form_l v own).mpr ambient)
  have δγ : δ = γ := Z.1.eq_of_same_members δ γ fun x => by
    constructor
    · intro hx
      obtain_dep ⟨i,p,ip,R,xh⟩ := (hu x).mp hx
      obtain_dep ⟨h,hγ,a,_,coords,_⟩ := all i ((ed i).mpr ⟨p,ip⟩)
      exact oγ.transitive h hγ x ((read ip R coords).1.symm ▸ xh)
    · intro hx
      obtain_dep ⟨i,iw,h,_,a,_,coords,xh⟩ := hs x hx
      obtain ⟨p,ip,⟨R⟩⟩ := roots i iw
      exact (hu x).mpr ⟨i,p,ip,R,(read ip R coords).1 ▸ xh⟩
  have bc : b = c := Z.1.eq_of_same_members b c fun x => by
    constructor
    · intro hx
      obtain_dep ⟨i,p,ip,R,xa⟩ := (au x).mp hx
      obtain_dep ⟨h,_,a,_,coords,ac⟩ := all i ((ed i).mpr ⟨p,ip⟩)
      exact ac x ((read ip R coords).2.symm ▸ xa)
    · intro hx
      obtain_dep ⟨i,iw,h,_,a,_,coords,xa⟩ := aps x hx
      obtain ⟨p,ip,⟨R⟩⟩ := roots i iw
      exact (au x).mpr ⟨i,p,ip,R,(read ip R coords).2 ▸ xa⟩
  subst γ c
  exact_pack ⟨δ,b,F,N,J,V,lim,co_counted_below_height_l CM P lim.1 γH,γH,cH,rows,hu,au,archives⟩

/-- 实际原偏序上的任意遗传可数极限初段给出两份精确并。每个未选旧根都有较晚的子链成员。 -/
theorem Co_prepared_q_d.name_prefix_rows_l {ω Ω A z X p₀ u x β t p C H B R : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H) (ord : Co_pmax_poset_d Z ω Ω z B R)
    (limβ : M.IsLimitOrdinal β) (βκ : M.mem β Q.k.val) (tp : Rd_entry_d t p C)
    (cH : Kh_counted_in_d Q.D ω C) (cf : M.IsSetFunction I C) (cd : M.IsDomainOf I β C)
    (desc : ∀ {i j p q}, M.mem i j → Rd_entry_d i p C → Rd_entry_d j q C →
      p ≠ q ∧ Rd_entry_d q p R) :
    ∃ E δ a F N J V, Kh_counted_in_d Q.D ω E ∧ M.IsSetFunction I E ∧ M.IsDomainOf I ω E ∧ Rd_entry_d z p E ∧
      M.IsLimitOrdinal δ ∧ M.mem δ Q.k.val ∧ Kh_counted_in_d Q.D ω δ ∧ Kh_counted_in_d Q.D ω a ∧
      Cl_limit_row_table_d CM ω Ω z δ a E F N J V ∧
      (∀ i r, Rd_entry_d i r F → M.mem r V) ∧
      (∀ x, M.mem x δ ↔ ∃ j r, Rd_entry_d j r C ∧ ∃ P : Co_pmax_condition_d Z ω Ω z r, M.mem x P.k.val) ∧
      (∀ x, M.mem x a ↔ ∃ j r, Rd_entry_d j r C ∧ ∃ P : Co_pmax_condition_d Z ω Ω z r, M.mem x P.a.val) ∧
      ∀ j r, Rd_entry_d j r C → ∀ P : Co_pmax_condition_d Z ω Ω z r,
        ∃ i s, Rd_entry_d i s E ∧ ∃ S : Co_pmax_condition_d Z ω Ω z s, Co_pmax_lt_d Z P S := by
  obtain_dep ⟨d,E,_,eH,df,ef,ed,zt,inc,cof,read⟩ :=
    Q.name_prefix_chain_l CM hw zero hΩ hH limβ ((cd t).mpr ⟨p,tp⟩) βκ cH cf cd
  have adjacent {i j p q} (ij : M.SuccessorOf j i) (ip : Rd_entry_d i p E) (jq : Rd_entry_d j q E) :
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (S : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P S := by
    obtain_dep ⟨k,ik,kp⟩ := (read i p).mp ip
    obtain_dep ⟨l,jl,lq⟩ := (read j q).mp jq
    obtain_dep ⟨ne,qp⟩ := desc (inc i j k l ij.predecessor_mem ik jl) kp lq
    obtain ⟨P⟩ := (ord.carrier p).mp (ord.relation.2 q p qp).2
    obtain ⟨S⟩ := (ord.carrier q).mp (ord.relation.2 q p qp).1
    exact ⟨P,S,((ord.edges p q P S).mp qp).resolve_left ne⟩
  have later j r (jr : Rd_entry_d j r C) (P : Co_pmax_condition_d Z ω Ω z r) :
      ∃ i s, Rd_entry_d i s E ∧ ∃ S : Co_pmax_condition_d Z ω Ω z s, Co_pmax_lt_d Z P S := by
    obtain_dep ⟨i,k,ik,jk⟩ := cof j ((cd j).mpr ⟨r,jr⟩)
    obtain_dep ⟨s,ks⟩ := (cd k).mp (df.output_mem_of_pairMember ik)
    obtain_dep ⟨ne,sr⟩ := desc jk jr ks
    obtain ⟨S⟩ := (ord.carrier s).mp (ord.relation.2 s r sr).1
    exact ⟨i,s,(read i s).mpr ⟨k,ik,ks⟩,S,((ord.edges r s P S).mp sr).resolve_left ne⟩
  obtain_dep ⟨δ,a,F,N,J,V,lim,δκ,δH,aH,rows,hu,au,archives⟩ :=
    Q.name_chain_unions_l CM wf hw zero hΩ hH eH ef ed adjacent
  refine_pack ⟨E,δ,a,F,N,J,V,eH,ef,ed,(read z p).mpr ⟨t,zt,tp⟩,lim,δκ,δH,aH,rows,archives,?_,?_,later⟩
  · intro x
    refine (hu x).trans ⟨?_,?_⟩
    · rintro ⟨i,r,ir,P,xκ⟩
      obtain_dep ⟨j,_,jr⟩ := (read i r).mp ir
      exact ⟨j,r,jr,P,xκ⟩
    · rintro ⟨j,r,jr,P,xκ⟩
      obtain_dep ⟨i,s,is,S,lt⟩ := later j r jr P
      exact ⟨i,s,is,S,(cl_condition_height_l Z S).2.2.1.transitive P.k.val (co_strength_height_strict_l Z P S lt) x xκ⟩
  · intro x
    refine (au x).trans ⟨?_,?_⟩
    · rintro ⟨i,r,ir,P,xa⟩
      obtain_dep ⟨j,_,jr⟩ := (read i r).mp ir
      exact ⟨j,r,jr,P,xa⟩
    · rintro ⟨j,r,jr,P,xa⟩
      obtain_dep ⟨i,s,is,S,lt⟩ := later j r jr P
      exact ⟨i,s,is,S,(cl_strength_parameter_trace_l CM wf hw zero P S lt x
        (cl_condition_parameter_subset_l Z P x xa)).mp xa⟩

end YesMetaZFC.SetTheory.Pmax
