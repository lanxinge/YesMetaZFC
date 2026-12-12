import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryRecursion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitCopy
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteMapElementarity

/-! # 复制历史的对象语言

有限初等检查使复制族可以参与分离和替代。再加上起始值、超幂代表方程与
极限投影方程，得到可以按长度截取的规范函数列。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_copy_check_d / dj_copy_check_m (β Q₀ G₀ K₀ Q G K J) in M using k, k.1, (kp_pair_l k) :=
  ⟪esp_function(J) ∧ esp_domain(β,J) ∧
    (∀ i f c X A R d Y B S, rd_entry0_sat_l(i,f,J) → rd_entry0_sat_l(i,c,Q₀) → rd_entry0_sat_l(i,d,Q) →
      spred_sat_l(c,X,A,R) → spred_sat_l(d,Y,B,S) → Ra_fin_map0_d(X,A,Y,B,f)) ∧
    (∀ i j f g p q, rd_entry0_sat_l(i,f,J) → rd_entry0_sat_l(j,g,J) → It_map_d(G₀,i,j,p) →
      It_map_d(G,i,j,q) → Dj_copy_square_d(f,p,q,g)) ∧
    (∀ i f a b, rd_entry0_sat_l(i,f,J) → rd_entry0_sat_l(i,a,K₀) → rd_entry0_sat_l(i,b,K) → rd_entry0_sat_l(a,b,f))⟫

theorem dj_copy_check_iff_l (Z : M.Models ZF)
    {D₀ X₀ V₀ D X V α L₀ Q₀ G₀ K₀ U₀ L Q G K U β J : M.Domain}
    (s : Dj_history_d (ZF.modelsKP Z) D₀ X₀ V₀ α L₀ Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U) :
    let k := ZF.modelsKP Z
    Dj_copy_check_d k β Q₀ G₀ K₀ Q G K J ↔ Dj_lim_copy_d k β Q₀ G₀ K₀ Q G K J := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Kp := ZF.models_kpi_l Z
  have level {i c X A R} (ic : Rd_entry_d i c Q₀) (sx : Spred_d I c X A R) : Ra_level_d A X := by
    obtain_dep ⟨_,V,A',_,st,model⟩ := s.measured_l ic sx.1
    have eq := Z.1.eq_of_same_members A' A fun x => ((spred_read_l I k model.2 x x).1).symm.trans
      (spred_read_l I k sx x x).1
    obtain_dep ⟨a,oa,hx⟩ := st.level
    refine ⟨a,oa,ja_value_congr_l Kp oa hx fun x hx' => ?_⟩
    exact (((ra_cut_iff_l.mp (eq ▸ model.1)) x).trans (and_iff_right hx')).symm
  have trans {i d Y B S} (id' : Rd_entry_d i d Q) (sy : Spred_d I d Y B S) : M.TransitiveSet Y := by
    obtain_dep ⟨_,_,_,_,st,_⟩ := t.measured_l id' sy.1
    obtain_dep ⟨_,_,hy⟩ := st.level
    exact ja_value_trans_l Kp hy
  refine ⟨fun ⟨fn,dom,st,sq,ct⟩ => ⟨fn,dom,?_,sq,ct⟩,fun h => ⟨h.function,h.domain,?_,h.square,h.critical⟩⟩
  · intro i f c X A R d Y B S ij ic id' sx sy
    exact ((ra_fin_map_iff_l k).mp (st i f c X A R d Y B S ij ic id' sx sy)).s0_l Z (level ic sx) (trans id' sy) sx sy
  · intro i f c X A R d Y B S ij ic id' sx sy
    obtain_dep ⟨_,_,hx⟩ := level ic sx
    exact (ra_fin_map_iff_l k).mpr ((h.stages i f c X A R d Y B S ij ic id' sx sy).fin_map_l k sx sy
      (ja_value_trans_l Kp hx) (trans id' sy))

variable (e : Extensional M) in
set_predicate Dj_copy_step_d / dj_copy_step_m (Q₀ K₀ U₀ Q K U i j f g) in M using e :=
  ⟪∃ a X W c R b Y V d S X' Y', Dj_at_d(Q₀,K₀,U₀,i,a,X,W,c,R) ∧ Dj_at_d(Q,K,U,i,b,Y,V,d,S) ∧
    (∃ c' R', rd_entry0_sat_l(j,c',Q₀) ∧ Smdl0_d(c',X',R')) ∧
    (∃ d' S', rd_entry0_sat_l(j,d',Q) ∧ Smdl0_d(d',Y',S')) ∧ Dj_succ_copy_d(a,X,W,X',b,Y,V,Y',f,g)⟫

variable (e : Extensional M) in
set_predicate Dj_copy_legs_d / dj_copy_legs_m (i G P) in M using e :=
  ⟪(∀ p ∈ P, ∃ j f, kpair_sat_l(p,j,f)) ∧ (∀ j f, rd_entry0_sat_l(j,f,P) ↔ j ∈ i ∧ It_map_d(G,j,i,f))⟫

variable (e : Extensional M) in
set_predicate Dj_copy_limit_d / dj_copy_limit_m (i G₀ G J f) in M using e :=
  ⟪∃ C P₀ P, Dj_restr_d(J,i,C) ∧ Dj_copy_legs_d(i,G₀,P₀) ∧ Dj_copy_legs_d(i,G,P) ∧ Dj_lim_copy_map_d(P₀,C,P,f)⟫

variable (k : M.Models KP) in
set_predicate Dj_copy_record_d / dj_copy_record_m (β Q₀ G₀ K₀ U₀ Q G K U init J) in M using k, k.1, (kp_pair_l k) :=
  ⟪Dj_copy_check_d(β,Q₀,G₀,K₀,Q,G,K,J) ∧
    (∀ i f, rd_entry0_sat_l(i,f,J) → Formula.satisfies_isEmpty_iff(i) → esp_eq(f,init)) ∧
    (∀ i j f g, rd_entry0_sat_l(i,f,J) → rd_entry0_sat_l(j,g,J) → KP.succ0_sat_l(j,i) →
      Dj_copy_step_d(Q₀,K₀,U₀,Q,K,U,i,j,f,g)) ∧
    (∀ i f, rd_entry0_sat_l(i,f,J) → Formula.satisfies_isLimitOrdinal_iff(i) → Dj_copy_limit_d(i,G₀,G,J,f))⟫

theorem Dj_copy_legs_d.unique_l (k : M.Models KP) {i G P P' : M.Domain}
    (s : Dj_copy_legs_d i G P) (t : Dj_copy_legs_d i G P') : P = P' :=
  Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := kp_pair_l k) k.1 s.1 t.1
    fun j f => (s.2 j f).trans (t.2 j f).symm

theorem Dj_prefix_d.at_iff_l {β L Q G K U l q g a u i b X V c R : M.Domain}
    (h : Dj_prefix_d β L Q G K U l q g a u) (hi : M.mem i β) :
    Dj_at_d q a u i b X V c R ↔ Dj_at_d Q K U i b X V c R := by
  have read {F F' x : M.Domain} (h : Dj_restr_d F β F') : Rd_entry_d i x F' ↔ Rd_entry_d i x F :=
    (h.2 i x).trans (and_iff_right hi)
  exact and_congr (read h.2.2.2.2.1) (and_congr (read h.2.2.2.2.2) (and_congr (read h.2.2.1) Iff.rfl))

theorem Dj_copy_limit_d.same_l (k : M.Models KP) {i G₀ G J J' f g : M.Domain}
    (s : Dj_copy_limit_d i G₀ G J f) (t : Dj_copy_limit_d i G₀ G J' g)
    (same : ∀ j, M.mem j i → ∀ p, Rd_entry_d j p J ↔ Rd_entry_d j p J') : f = g := by
  obtain_dep ⟨C,P₀,P,sc,s₀,s₁,sm⟩ := s
  obtain_dep ⟨C',P₀',P',tc,t₀,t₁,tm⟩ := t
  have eq : C = C' := sc.unique_l k ⟨tc.1,fun j p => (tc.2 j p).trans (and_congr_right fun hj => (same j hj p).symm)⟩
  obtain rfl := s₀.unique_l k t₀
  obtain rfl := s₁.unique_l k t₁
  subst C'
  exact sm.unique_l k tm

theorem Dj_copy_step_d.unique_l (Z : M.Models ZF)
    {D₀ X₀ V₀ D X V α L₀ Q₀ G₀ K₀ U₀ L Q G K U i j f g g' : M.Domain}
    (s : Dj_history_d (ZF.modelsKP Z) D₀ X₀ V₀ α L₀ Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U)
    (p : Dj_copy_step_d Q₀ K₀ U₀ Q K U i j f g) (q : Dj_copy_step_d Q₀ K₀ U₀ Q K U i j f g') : g = g' := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have model {Q e e' X R Y S i : M.Domain} (fn : M.IsSetFunction I Q)
      (ie : Rd_entry_d i e Q) (ie' : Rd_entry_d i e' Q) (sx : Smdl0_d e X R) (sy : Smdl0_d e' Y S) : X = Y := by
    obtain rfl := fn.2 i e e' ie ie'
    exact (smdl_unique_l I ((smdl0_iff_l k).mp sx) ((smdl0_iff_l k).mp sy)).1
  have stage {D X V L Q G K U i a b X₀ V₀ c R Y₀ W₀ d S : M.Domain}
      (h : Dj_history_d k D X V α L Q G K U)
      (p : Dj_at_d Q K U i a X₀ V₀ c R) (q : Dj_at_d Q K U i b Y₀ W₀ d S) : a = b ∧ X₀ = Y₀ ∧ V₀ = W₀ :=
    ⟨h.index_function.2 i a b p.1 q.1,
      model h.diagram.model_function p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2,
      h.measure_function.2 i V₀ W₀ p.2.1 q.2.1⟩
  obtain_dep ⟨a,X,W,c,R,b,Y,V,d,S,X',Y',px,py,⟨c',_,ic',mx⟩,⟨d',_,id',my⟩,pc⟩ := p
  obtain_dep ⟨a₁,X₁,W₁,c₁,R₁,b₁,Y₁,V₁,d₁,S₁,X₁',Y₁',qx,qy,⟨_,_,jc',nx⟩,⟨_,_,jd',ny⟩,qc⟩ := q
  obtain ⟨rfl,rfl,rfl⟩ := stage s px qx
  obtain ⟨rfl,rfl,rfl⟩ := stage t py qy
  obtain rfl := model s.diagram.model_function ic' jc' mx nx
  obtain rfl := model t.diagram.model_function id' jd' my ny
  exact pc.unique_l Z qc

end YesMetaZFC.SetTheory.InnerModel
