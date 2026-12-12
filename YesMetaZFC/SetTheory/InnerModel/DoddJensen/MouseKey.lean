import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseParameter
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseIdentity
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistorySize

/-! # 正则比较阶段的鼠模型排序数据

同一个背景闭无界滤子给出各目标层的 Jensen 高度。高度、最小生成界和最小参数的
迭代像合在一起，是该阶段内唯一且能恢复原鼠模型的比较数据。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_key_d / dj_key_m (ω κ F D X U β ρ r) in M using k, k.1, (kp_pair_l k) :=
  ⟪KP.ord0_sat_l(β) ∧ Finite_d(ω,r) ∧ (∀ i ∈ r, KP.ord0_sat_l(i)) ∧
    ∃ p α L Q G K V z f Y W c R, Dj_std1_d(ω,D,X,U,ρ,p) ∧ KP.succ0_sat_l(α,κ) ∧
      Dj_history0_d(D,X,U,α,L,Q,G,K,V) ∧ Formula.satisfies_isEmpty_iff(z) ∧ It_map_d(G,z,κ,f) ∧
      Dj_at_d(Q,K,V,κ,κ,Y,W,c,R) ∧ rd_entry0_sat_l(p,r,f) ∧ Ra_cut_d(F,Y,W) ∧ Ja_value_d(F,β,Y)⟫

/-- 两个参数沿同一初等图搬运时，降序字典比较保持并反射。 -/
theorem Spred_s0map_d.parameter_order_l (k : M.Models KP)
    {X A c R Y B d S f p q r t : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (g : Spred_s0map_d (kp_pair_l k) c R d S f sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (pr : Rd_entry_d p r f) (qt : Rd_entry_d q t f) :
    Op_lt_d p q ↔ Op_lt_d r t := by
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  let φ := op_lt_m (.bound 0 : Term 2) (.bound 1)
  have sat a b : Formula.satisfies (ρ a b) φ ↔ Op_lt_d a b := op_lt_sat_l ..
  have bd : φ.IsDelta0 := .existsMem _ (.conj (.neg (.mem ..)) (.forallMem _ (.imp (.neg (.mem ..)) (.mem ..))))
  exact (sat p q).symm.trans ((g.base_l (kp_pair_l k) k sx sy tx ty bd (op_lt_m_freeClosed _ _ rfl rfl)
    (ρ p q) (ρ r t) (Fin.cases pr (fun _ => qt))).trans (sat r t))

theorem Dj_history_d.root_at_l {k : M.Models KP} {D X U α L Q G K V z : M.Domain}
    (h : Dj_history_d k D X U α L Q G K V) (ne : ∃ i, M.mem i α) (hz : ∀ x, ¬ M.mem x z) :
    ∃ c R, Dj_at_d Q K V z D X U c R := by
  obtain_dep ⟨a,Y,W,c,R,s⟩ := h.at_l (h.diagram.order.ordinal.empty_mem_of_nonempty k ne hz)
  obtain ⟨rfl,rfl,rfl⟩ := h.root z a Y W c R hz s
  exact ⟨c,R,s⟩

/-- 阶段的临界点已由实际历史确定时，读取比较数据只用 ZF。 -/
theorem Dj_mouse1_d.fixed_key_l (zf : M.Models ZF) {ω κ F D X U : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP zf)) κ)
    (Fcl : Oc_club_filter_d κ F) (m : Dj_mouse1_d (ZF.modelsKP zf) ω D X U)
    (fixed : Dj_index_value_d (ZF.modelsKP zf) D X U κ κ) :
    ∃ β ρ r, Dj_key_d (ZF.modelsKP zf) ω κ F D X U β ρ r := by
  let k := ZF.modelsKP zf
  let Kp := ZF.models_kpi_l zf
  obtain_dep ⟨ρ,p,std⟩ := m.standard_l zf hw
  obtain_dep ⟨α,L,Q,G,K,V,s,h⟩ := m.2.1.at_l reg.isCardinal.1
  have kk := (h.index_value_iff_l zf s.predecessor_mem).mp fixed
  obtain_dep ⟨Y,W,c,R,sκ⟩ := h.at_index_l kk
  obtain_dep ⟨z,zero⟩ := KP.exists_empty k
  obtain_dep ⟨d,S,s₀⟩ := h.root_at_l ⟨κ,s.predecessor_mem⟩ zero
  have st := (h.stages κ κ Y W c R sκ).1
  have zκ := st.ordinal.empty_mem_of_nonempty k st.limit_l.2.1 zero
  obtain_dep ⟨f,j⟩ := h.map_l ((s z).mpr (.inl zκ)) s.predecessor_mem (.inr zκ)
  obtain_dep ⟨r,_,_,_,_,_,_,_,pr,fin,ord,_,_,_,_,_,_,_,_⟩ := h.generator_range_l zf hw j s₀ sκ std.1
  have cut := h.club_trace_l zf hw wκ reg st.limit_l sκ Fcl
  obtain_dep ⟨β,oβ,hY⟩ := st.level
  have level := ja_value_congr_l Kp oβ hY (fun x hx => ⟨fun h => (cut.1 x h).2,cut.2 x hx⟩)
  exact ⟨β,ρ,r,oβ,fin,ord,p,α,L,Q,G,K,V,z,f,Y,W,c,R,std,s,(dj_history0_iff_l k).mpr h,zero,j,sκ,pr,cut,level⟩

theorem Dj_mouse1_d.regular_key_l (Z : M.Models ZFC) {ω κ F D X U μ : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (μκ : M.mem μ κ) (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) X μ)
    (Fcl : Oc_club_filter_d κ F) (m : Dj_mouse1_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω D X U) :
    ∃ β ρ r, Dj_key_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω κ F D X U β ρ r := by
  balance [m.fixed_key_l, ZFC.models_zf_l, m.2.1.regular_fixed_l]

/-- 同一阶段与滤子下，鼠模型只有一份排序数据。 -/
theorem Dj_key_d.unique_l (Z : M.Models ZF) {ω κ F D X U β γ ρ σ r t : M.Domain}
    (x : Dj_key_d (ZF.modelsKP Z) ω κ F D X U β ρ r)
    (y : Dj_key_d (ZF.modelsKP Z) ω κ F D X U γ σ t) : β = γ ∧ ρ = σ ∧ r = t := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Kp := ZF.models_kpi_l Z
  obtain_dep ⟨oβ,_,_,p,α,L,Q,G,K,V,z,f,Y,W,c,R,std,s,rec,zero,ij,sκ,pr,_,hy⟩ := x
  obtain_dep ⟨oγ,_,_,q,α',L',Q',G',K',V',z',g,Y',W',c',R',std',s',rec',zero',ij',sκ',qt,_,hy'⟩ := y
  have h := (dj_history0_iff_l k).mp rec
  obtain_dep ⟨d,S,s₀⟩ := h.root_at_l ⟨κ,s.predecessor_mem⟩ zero
  obtain ⟨rfl,rfl⟩ := std.unique_l (h.stages z D X U d S s₀).1.ordinal std'
  have eα : α' = α := Z.1.eq_of_same_members _ _ (fun x => (s' x).trans (s x).symm)
  subst α'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.unique_l Z ((dj_history0_iff_l k).mp rec')
  have ez : z' = z := Z.1.eq_of_same_members _ _ (fun x => iff_of_false (zero' x) (zero x))
  subst z'
  obtain rfl := h.map_unique_l ij ij'
  have ec := h.diagram.model_function.2 κ c c' sκ.2.2.1 sκ'.2.2.1
  subst c'
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I ((smdl0_iff_l k).mp sκ.2.2.2) ((smdl0_iff_l k).mp sκ'.2.2.2)
  have eβ : β = γ := by
    rcases KP.ordinal_trichotomy_l k oβ oγ with e | lt | gt
    · exact e
    · exact (KP.mem_irrefl_d k Y (ja_value_mem_l Kp lt hy hy')).elim
    · exact (KP.mem_irrefl_d k Y (ja_value_mem_l Kp gt hy' hy)).elim
  exact ⟨eβ,rfl,(h.arrow_function_l ij s₀ sκ).1.2 p r t pr qt⟩

/-- 同一比较阶段的相同排序数据确定同一个鼠模型。 -/
theorem dj_key_injective_l (Z : M.Models ZF) {ω κ F D X U E Y V β ρ r : M.Domain}
    (hw : M.IsOmega ω) (subU : M.MemberSubset U X) (subV : M.MemberSubset V Y)
    (x : Dj_key_d (ZF.modelsKP Z) ω κ F D X U β ρ r)
    (y : Dj_key_d (ZF.modelsKP Z) ω κ F E Y V β ρ r) : D = E ∧ X = Y ∧ U = V := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨_,_,_,p,α,L,Q,G,K,W,z,f,A,B,c,R,std,s,rec,zero,ij,sa,pr,cut,ha⟩ := x
  obtain_dep ⟨_,_,_,q,α',L',Q',G',K',W',z',g,A',B',c',R',std',s',rec',zero',ij',sb,qr,cut',ha'⟩ := y
  obtain rfl := ja_value_unique_l (ZF.models_kpi_l Z) ha ha'
  have h := (dj_history0_iff_l k).mp rec
  have h' := (dj_history0_iff_l k).mp rec'
  obtain_dep ⟨d,S,s₀⟩ := h.root_at_l ⟨κ,s.predecessor_mem⟩ zero
  obtain_dep ⟨d',S',t₀⟩ := h'.root_at_l ⟨κ,s'.predecessor_mem⟩ zero'
  have agree w (hw : M.mem w A) : M.mem w B ↔ M.mem w B' :=
    ⟨fun h => cut'.2 w hw (cut.1 w h).2,fun h => cut.2 w hw (cut'.1 w h).2⟩
  obtain ⟨de,xy,uv,_⟩ := dj_generator_unique_l Z hw h h' ij ij' s₀ sa t₀ sb std.1 std'.1 subU subV agree pr qr
  exact ⟨de,xy,uv⟩

end YesMetaZFC.SetTheory.InnerModel
