import YesMetaZFC.Model.Forcing.Check.BoundedName
import YesMetaZFC.SetTheory.Ideal.GenericUltrapower

/-! # 由实际滤子和旧代表枚举决定最早的下降后继 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing.Internal Model.SmallGraph
universe u
variable {M : Structure.{u}}

section
variable (hE : Extensional M)

set_predicate Il_desc_condition_d / il_desc_condition_m (Q R T f g p) in M using hE :=
  ⟪∃ q ∈ Q, entry_sat_l(p,q,R) ∧ ∀ x ∈ q, desc_witness_sat_l(T,f,g,x)⟫

private set_predicate Il_step_index_d / il_step_index_m (Q R b τ T L i f p) in M using hE :=
  ⟪∃ g, rd_entry0_sat_l(i,g,L) ∧ named_mem_sat_l(Q,R,Q,b,τ,g,p) ∧ Il_desc_condition_d(Q,R,T,f,g,p)⟫

private set_predicate Il_earlier_d / il_earlier_m (Q R b τ T L i f p) in M using hE :=
  ⟪∃ j ∈ i, Il_step_index_d(Q,R,b,τ,T,L,j,f,p)⟫

set_predicate Il_pick_d / il_pick_m (Q R b τ T ν L f g p) in M using hE :=
  ⟪∃ i ∈ ν, rd_entry0_sat_l(i,g,L) ∧ named_mem_sat_l(Q,R,Q,b,τ,g,p) ∧ Il_desc_condition_d(Q,R,T,f,g,p) ∧
    ∀ s, below_sat_l(Q,R,Q,s,p) → ¬ Il_earlier_d(Q,R,b,τ,T,L,i,f,s)⟫

end

private theorem il_desc_lower_l {Q R T f g : M.Domain} (O : Cond_order_d M Q R Q) :
    Lower_d M Q R Q (Il_desc_condition_d Q R T f g) := by
  rintro p r hp rp ⟨q,hq,pq,h⟩
  exact ⟨q,hq,O.trans r p q rp.1 hp hq rp.2.2 pq,h⟩

private theorem il_hit_lower_l {Q R b τ T L f i : M.Domain} (O : Cond_order_d M Q R Q) :
    Lower_d M Q R Q (Il_step_index_d Q R b τ T L i f) := by
  rintro p q hp qp ⟨g,ig,h,k⟩
  exact ⟨g,ig,named_mem_lower_l O p q hp qp h,il_desc_lower_l O p q hp qp k⟩

theorem il_pick_lower_l {Q R b τ T ν L f g : M.Domain} (O : Cond_order_d M Q R Q) :
    Lower_d M Q R Q (Il_pick_d Q R b τ T ν L f g) := by
  rintro p q hp qp ⟨i,hi,ig,h,k,least⟩
  exact ⟨i,hi,ig,named_mem_lower_l O p q hp qp h,il_desc_lower_l O p q hp qp k,
    fun r rq => least r (below_trans_l O hp rq qp)⟩

/-- 次值资格和点态下降见证读自被接受的同一选择条件。 -/
theorem il_pick_read_l (kp : M.Models KP) (sep : Sep_schema_d M)
 (wf : _root_.WellFounded M.mem)
    {Q R b τ T ν L f g : M.Domain} (O : Cond_order_d M Q R Q) {U : M.Domain → Prop}
    (gen : Generic_d M Q R Q U) (gb : U b) {Y : SG_set.{u}} (val : Val_d M Q U τ Y)
    (hit : ∃ p, U p ∧ Il_pick_d Q R b τ T ν L f g p) :
    ground_map_l M wf g ∈ Y ∧
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T := by
  obtain ⟨p,hp,_,_,_,hy,⟨q,hq,pq,d⟩,_⟩ := hit
  exact ⟨(named_mem_val_l kp sep wf O gen gb val g).mp ⟨p,hp,hy⟩,q,gen.upward p q hp hq pq,d⟩

/-- 先在外部取首个合格的旧序数下标，再由一个泛型条件统一排除所有更早下标。 -/
theorem il_pick_exists_l (kp : M.Models KP) (sep : Sep_schema_d M)
 (wf : _root_.WellFounded M.mem)
    {Q R b τ T ν L C f : M.Domain} (O : Cond_order_d M Q R Q) {U : M.Domain → Prop}
    (gen : Generic_d M Q R Q U) (gb : U b) {Y : SG_set.{u}} (val : Val_d M Q U τ Y)
    (o : M.IsOrdinal ν) (fo : M.IsSetSurjectiveOnto (kp_pair_l kp) L ν C)
    (next : ∃ g, M.mem g C ∧ ground_map_l M wf g ∈ Y ∧
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T) :
    ∃ g p, U p ∧ Il_pick_d Q R b τ T ν L f g p := by
  classical
  let A i := M.mem i ν ∧ ∃ p, U p ∧ Il_step_index_d Q R b τ T L i f p
  have nonempty : ∃ i, A i := by
    obtain ⟨g,gC,gY,q,hq,d⟩ := next
    obtain ⟨i,hi,ig⟩ := fo g gC
    obtain ⟨p,hp,m⟩ := (named_mem_val_l kp sep wf O gen gb val g).mpr gY
    obtain ⟨r,hr,rp,rq⟩ := gen.directed p q hp hq
    have rQ := gen.proper r hr
    exact ⟨i,hi,r,hr,g,ig,named_mem_lower_l O p r (gen.proper p hp).1 ⟨rQ.1,rQ.2,rp⟩ m,
      q,(gen.proper q hq).1,rq,d⟩
  have min (i : M.Domain) (hi : A i) : ∃ j, A j ∧ ∀ k, M.mem k j → ¬ A k := by
    induction i using wf.induction with
    | h i ih =>
      by_cases h : ∃ k, M.mem k i ∧ A k
      · obtain ⟨k,ki,hk⟩ := h
        exact ih k ki hk
      · exact ⟨i,hi,fun k ki hk => h ⟨k,ki,hk⟩⟩
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨j,⟨hj,p,hp,g,jg,pg,d⟩,least⟩ := min i hi
  let η : Env M 8 := ⟨fun n => [Q,R,b,τ,T,L,j,f].get n,fun _ => Q⟩
  let ψ : UnarySchema 8 := {
    code := closedₛ il_earlier_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) .newest }
  have defBad : Defined_d M (Il_earlier_d Q R b τ T L j f) :=
    ⟨8,ψ,η,fun q => readₛ il_earlier_sat_l kp.1 (η.push q) ..⟩
  have lower : Lower_d M Q R Q (Il_earlier_d Q R b τ T L j f) := by
    rintro p q hp qp ⟨k,kj,h⟩
    exact ⟨k,kj,il_hit_lower_l O p q hp qp h⟩
  obtain ⟨s,hs,neg⟩ := (generic_neg_sep_l O kp.1 sep gen defBad lower).mpr (by
    rintro ⟨r,hr,k,kj,h⟩
    exact least k kj ⟨o.transitive j hj k kj,r,hr,h⟩)
  obtain ⟨r,hr,rp,rs⟩ := gen.directed p s hp hs
  have rQ := gen.proper r hr
  have rp' : Below_d M Q R Q r p := ⟨rQ.1,rQ.2,rp⟩
  exact ⟨g,r,hr,j,hj,jg,named_mem_lower_l O p r (gen.proper p hp).1 rp' pg,
    il_desc_lower_l O p r (gen.proper p hp).1 rp' d,
    fun q qr => neg q (below_trans_l O (gen.proper s hs).1 qr ⟨rQ.1,rQ.2,rs⟩)⟩

theorem il_pick_unique_l (kp : M.Models KP) {Q R b τ T ν L C f g h : M.Domain}
    (O : Cond_order_d M Q R Q) (o : M.IsOrdinal ν)
    (fn : M.IsSetFunctionFromTo (kp_pair_l kp) L ν C)
    {U : M.Domain → Prop} (gen : Generic_d M Q R Q U)
    (gg : ∃ p, U p ∧ Il_pick_d Q R b τ T ν L f g p)
    (hh : ∃ p, U p ∧ Il_pick_d Q R b τ T ν L f h p) : g = h := by
  obtain ⟨p,hp,i,hi,ig,pg,dg,li⟩ := gg
  obtain ⟨q,hq,j,hj,jh,qh,dh,lj⟩ := hh
  obtain ⟨r,hr,rp,rq⟩ := gen.directed p q hp hq
  have rQ := gen.proper r hr
  have pp : Below_d M Q R Q r p := ⟨rQ.1,rQ.2,rp⟩
  have qq : Below_d M Q R Q r q := ⟨rQ.1,rQ.2,rq⟩
  rcases o.wellOrder.linear.compare i hi j hj with e | ij | ji
  · exact fn.1.2 i g h ig ((kp.1.eq_of_same_members _ _ e).symm ▸ jh)
  · exact (lj r qq ⟨i,ij,il_hit_lower_l O p r (gen.proper p hp).1 pp ⟨g,ig,pg,dg⟩⟩).elim
  · exact (li r pp ⟨j,ji,il_hit_lower_l O q r (gen.proper q hq).1 qq ⟨h,jh,qh,dh⟩⟩).elim

end YesMetaZFC.SetTheory.Ideal
