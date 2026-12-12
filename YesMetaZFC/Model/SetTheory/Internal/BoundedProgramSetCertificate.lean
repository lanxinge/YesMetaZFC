import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramSet
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax

/-! # 值集编译证书的有界读取

程序已在传递界内，所以沿入口记录取出的行号和指令都留在界内。有限根表另用
它自己的定义域和值域约束，核验无需求得原结构中的真值。 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) (o : Nat) in
set_predicate Sb_at0_d / sb_at0_m (U F r i j) in M using k, k.1, o :=
  ⟪∃ c ∈ U, rd_entry0_sat_l(r, c, F) ∧ sop0_sat_l(c, i, j)⟫

theorem sb_at0_delta_l (o : Nat) {d} (U F r i j : Term d) : (sb_at0_m o U F r i j).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (sop0_delta_l ..))

theorem Sb_at_d.row_mem_l {k : M.Models KP} {o : Nat} {U F r i j : M.Domain}
    (h : Sb_at_d (kp_pair_l k) o F r i j) (tr : M.TransitiveSet U) (fU : M.mem F U) : M.mem r U :=
  h.elim fun _ h => (rd_entry_transitive_l tr fU h.1).1

theorem sb_at0_read_l {k : M.Models KP} {o : Nat} {U F r i j : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U) :
    Sb_at0_d k o U F r i j ↔ Sb_at_d (kp_pair_l k) o F r i j :=
  ⟨fun ⟨c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, (rd_entry_transitive_l tr fU h.1).2, h⟩⟩

variable (k : M.Models KP) in
set_predicate Sb_and0_d / sb_and0_m (U F r p q) in M using k :=
  ⟪∃ a ∈ U, ∃ b ∈ U, Sb_at0_d[2] (U, F, a, p, p) ∧ Sb_at0_d[2] (U, F, b, q, q) ∧ Sb_at0_d[2] (U, F, r, a, b)⟫

theorem sb_and0_delta_l {d} (U F r p q : Term d) : (sb_and0_m U F r p q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (sb_at0_delta_l ..) (.conj (sb_at0_delta_l ..) (sb_at0_delta_l ..))))

theorem sb_and0_read_l {k : M.Models KP} {U F r p q : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U) :
    Sb_and0_d k U F r p q ↔ Sb_and_d (kp_pair_l k) F r p q := by
  simp only [Sb_and0_d, sb_at0_read_l tr fU]
  exact ⟨fun ⟨a, _, b, _, h⟩ => ⟨a,b,h⟩, fun ⟨a,b,ha,hb,h⟩ => ⟨a,ha.row_mem_l tr fU,b,hb.row_mem_l tr fU,ha,hb,h⟩⟩

variable (k : M.Models KP) in
private set_predicate Sb_guard0_d / sb_guard0_m (U F r i j) in M using k :=
  ⟪∃ p ∈ U, ∃ a ∈ U, ∃ b ∈ U, Sb_at0_d[0] (U, F, p, i, j) ∧ Sb_at0_d[2] (U, F, a, p, p) ∧
    Sb_at0_d[1] (U, F, b, i, j) ∧ Sb_at0_d[2] (U, F, r, a, b)⟫

private theorem sb_guard0_delta_l {d} (U F r i j : Term d) : (sb_guard0_m U F r i j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (sb_at0_delta_l ..) (.conj (sb_at0_delta_l ..)
    (.conj (sb_at0_delta_l ..) (sb_at0_delta_l ..))))))

private theorem sb_guard0_read_l {k : M.Models KP} {U F r i j : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U) :
    Sb_guard0_d k U F r i j ↔ Sb_guard_d (kp_pair_l k) F r i j := by
  simp only [Sb_guard0_d, sb_at0_read_l tr fU]
  exact ⟨fun ⟨p, _, a, _, b, _, h⟩ => ⟨p,a,b,h⟩, fun ⟨p,a,b,hp,ha,hb,h⟩ =>
    ⟨p,hp.row_mem_l tr fU,a,ha.row_mem_l tr fU,b,hb.row_mem_l tr fU,hp,ha,hb,h⟩⟩

variable (k : M.Models KP) in
set_predicate Sb_bex0_d / sb_bex0_m (U F r i j q) in M using k, k.1 :=
  ⟪¬ Formula.satisfies_extensionalEq_iff_eq(i, j) ∧ q ∈ r ∧ ∃ b ∈ U, ∃ p ∈ U,
    Sb_at0_d[3] (U, F, r, i, b) ∧ Sb_and0_d(U, F, b, p, q) ∧ Sb_guard0_d(U, F, p, i, j)⟫

theorem sb_bex0_delta_l {d} (U F r i j q : Term d) : (sb_bex0_m U F r i j q).IsDelta0 :=
  .conj (.neg (.atom ..)) (.conj (.mem ..) (.existsMem _ (.existsMem _
    (.conj (sb_at0_delta_l ..) (.conj (sb_and0_delta_l ..) (sb_guard0_delta_l ..))))))

theorem sb_bex0_read_l {k : M.Models KP} {U F r i j q : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U) :
    Sb_bex0_d k U F r i j q ↔ Sb_bex_d (kp_pair_l k) F r i j q := by
  simp only [Sb_bex0_d, sb_at0_read_l tr fU, sb_and0_read_l tr fU, sb_guard0_read_l tr fU]
  refine ⟨fun ⟨hn, hq, b, _, p, _, h⟩ => ⟨hn,hq,b,p,h⟩, ?_⟩
  rintro ⟨hn, hq, b, p, hr, ⟨a, c, ha, hc, hb⟩, ⟨x, y, z, hx, hy, hz, hp⟩⟩
  exact ⟨hn,hq,b,hb.row_mem_l tr fU,p,hp.row_mem_l tr fU,hr,⟨a,c,ha,hc,hb⟩,x,y,z,hx,hy,hz,hp⟩

variable (k : M.Models KP) in
private set_predicate Sg_or0_d / sg_or0_m (U F r p q) in M using k :=
  ⟪∃ a ∈ U, Sb_at0_d[2] (U, F, a, p, q) ∧ Sb_at0_d[2] (U, F, r, a, a)⟫

private theorem sg_or0_delta_l {d} (U F r p q : Term d) : (sg_or0_m U F r p q).IsDelta0 :=
  .existsMem _ (.conj (sb_at0_delta_l ..) (sb_at0_delta_l ..))

private theorem sg_or0_read_l {k : M.Models KP} {U F r p q : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U) :
    Sg_or0_d k U F r p q ↔ Sg_or_d (kp_pair_l k) F r p q := by
  simp only [Sg_or0_d, sb_at0_read_l tr fU]
  exact ⟨fun ⟨a, _, h⟩ => ⟨a,h⟩, fun ⟨a,ha,h⟩ => ⟨a,ha.row_mem_l tr fU,ha,h⟩⟩

variable (k : M.Models KP) in
private set_predicate Sg_step0_d / sg_step0_m (U D b F i p q) in M using k, k.1 :=
  ⟪(i ∈ D ∧ Formula.satisfies_extensionalEq_iff_eq(p, q)) ∨
      (i ∉ D ∧ ∃ a ∈ U, Sb_at0_d[1] (U, F, a, b, i) ∧ Sg_or0_d(U, F, q, p, a))⟫

private theorem sg_step0_delta_l {d} (U D b F i p q : Term d) : (sg_step0_m U D b F i p q).IsDelta0 :=
  .disj (.conj (.mem ..) (.atom ..)) (.conj (.neg (.mem ..)) (.existsMem _ (.conj (sb_at0_delta_l ..) (sg_or0_delta_l ..))))

private theorem sg_step0_read_l {k : M.Models KP} {U D b F i p q : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U) :
    Sg_step0_d k U D b F i p q ↔ Sg_step_d (kp_pair_l k) D b F i p q := by
  simp only [Sg_step0_d, sb_at0_read_l tr fU, sg_or0_read_l tr fU]
  refine or_congr Iff.rfl (and_congr_right fun _ => ?_)
  exact ⟨fun ⟨a, _, h⟩ => ⟨a,h⟩, fun ⟨a,h,g⟩ => ⟨a,h.row_mem_l tr fU,h,g⟩⟩

variable (k : M.Models KP) in
set_predicate Sg_trace0_d / sg_trace0_m (U D t n l m F R r) in M using k, k.1 :=
  ⟪KP.succ0_sat_l(l, n) ∧ fn0_sat_l(l, m, R) ∧ rd_entry0_sat_l(n, r, R) ∧
    (∃ z ∈ l, ∃ a ∈ m, ∃ b ∈ U, num0_sat_l[0] (z) ∧ rd_entry0_sat_l(z, a, R) ∧
      Sb_at0_d[1] (U, F, b, t, t) ∧ Sb_at0_d[2] (U, F, a, b, b)) ∧
    (∀ i ∈ n, ∃ j ∈ l, KP.succ0_sat_l(j, i) ∧ ∃ p ∈ m, ∃ q ∈ m, rd_entry0_sat_l(i, p, R) ∧
      rd_entry0_sat_l(j, q, R) ∧ Sg_step0_d(U, D, t, F, i, p, q))⟫

theorem sg_trace0_delta_l {d} (U D t n l m F R r : Term d) : (sg_trace0_m U D t n l m F R r).IsDelta0 :=
  .conj (KP.succ0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (num0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (sb_at0_delta_l ..) (sb_at0_delta_l ..)))))))
    (.forallMem _ (.existsMem _ (.conj (KP.succ0_delta_l ..) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (sg_step0_delta_l ..))))))))

theorem sg_trace0_read_l {k : M.Models KP} {U D t n l m F R r : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U)
    (nl : M.SuccessorOf l n) : Sg_trace0_d k U D t n l m F R r ↔ Sg_trace_d (kp_pair_l k) D t n m F R r := by
  simp only [Sg_trace0_d, sb_at0_read_l tr fU, sg_step0_read_l tr fU]
  constructor
  · rintro ⟨_, fn, nr, ⟨z, _, a, _, b, _, ze, za, op, no⟩, rows⟩
    refine ⟨l,nl,fn0_function_l k fn,nr,⟨z,a,ze,za,b,op,no⟩,fun i hi => ?_⟩
    obtain_dep ⟨j,jl,ij,p,_,q,_,rest⟩ := rows i hi
    exact ⟨j,jl,ij,p,q,rest⟩
  · rintro ⟨l', nl', fn, nr, ⟨z,a,ze,za,b,op,no⟩, rows⟩
    have eq := Structure.SuccessorOf.eq k.1 nl' nl
    subst l'
    refine ⟨nl,fn0_of_function_l k fn,nr,⟨z,fn.input_mem_of_pairMember za,a,fn.output_mem_of_pairMember za,
      b,op.row_mem_l tr fU,ze,za,op,no⟩,fun i hi => ?_⟩
    obtain_dep ⟨j,jl,ij,p,q,ip,jq,h⟩ := rows i hi
    exact ⟨j,jl,ij,p,fn.output_mem_of_pairMember ip,q,fn.output_mem_of_pairMember jq,ip,jq,h⟩

variable (k : M.Models KP) in
private set_predicate Sg_ball0_d / sg_ball0_m (U F r i j p) in M using k :=
  ⟪∃ a ∈ U, ∃ b ∈ U, Sb_at0_d[2] (U, F, a, p, p) ∧ Sb_bex0_d(U, F, b, i, j, a) ∧ Sb_at0_d[2] (U, F, r, b, b)⟫

private theorem sg_ball0_delta_l {d} (U F r i j p : Term d) : (sg_ball0_m U F r i j p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (sb_at0_delta_l ..) (.conj (sb_bex0_delta_l ..) (sb_at0_delta_l ..))))

private theorem sg_ball0_read_l {k : M.Models KP} {U F r i j p : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U) :
    Sg_ball0_d k U F r i j p ↔ Sg_ball_d (kp_pair_l k) F r i j p := by
  simp only [Sg_ball0_d, sb_at0_read_l tr fU, sb_bex0_read_l tr fU]
  refine ⟨fun ⟨a, _, b, _, h⟩ => ⟨a,b,h⟩, ?_⟩
  rintro ⟨a,b,ha,⟨ne,ar,c,d,hb,hc,hd⟩,h⟩
  exact ⟨a,ha.row_mem_l tr fU,b,hb.row_mem_l tr fU,ha,⟨ne,ar,c,d,hb,hc,hd⟩,h⟩

variable (k : M.Models KP) in
private set_predicate Sg_iff0_d / sg_iff0_m (U F r p q) in M using k :=
  ⟪∃ a ∈ U, ∃ b ∈ U, Sb_and0_d(U, F, a, p, q) ∧ Sb_at0_d[2] (U, F, b, p, q) ∧ Sg_or0_d(U, F, r, a, b)⟫

private theorem sg_iff0_delta_l {d} (U F r p q : Term d) : (sg_iff0_m U F r p q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (sb_and0_delta_l ..) (.conj (sb_at0_delta_l ..) (sg_or0_delta_l ..))))

private theorem sg_iff0_read_l {k : M.Models KP} {U F r p q : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U) :
    Sg_iff0_d k U F r p q ↔ Sg_iff_d (kp_pair_l k) F r p q := by
  simp only [Sg_iff0_d, sb_and0_read_l tr fU, sb_at0_read_l tr fU, sg_or0_read_l tr fU]
  refine ⟨fun ⟨a, _, b, _, h⟩ => ⟨a,b,h⟩, ?_⟩
  rintro ⟨a,b,⟨c,d,hc,hd,ha⟩,hb,h⟩
  exact ⟨a,ha.row_mem_l tr fU,b,hb.row_mem_l tr fU,⟨c,d,hc,hd,ha⟩,hb,h⟩

variable (k : M.Models KP) in
set_predicate Sg_bset0_d / sg_bset0_m (U D t n l m F V j g r) in M using k :=
  ⟪∃ h ∈ m, ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U, ∃ e ∈ U,
    Sg_trace0_d(U, D, t, n, l, m, F, V, h) ∧ Sb_guard0_d(U, F, a, t, g) ∧ Sg_ball0_d(U, F, b, t, j, a) ∧
    Sb_guard0_d(U, F, c, t, j) ∧ Sg_iff0_d(U, F, d, c, h) ∧ Sg_ball0_d(U, F, e, t, g, d) ∧ Sb_and0_d(U, F, r, b, e)⟫

theorem sg_bset0_delta_l {d} (U D t n l m F V j g r : Term d) : (sg_bset0_m U D t n l m F V j g r).IsDelta0 := by
  unfold sg_bset0_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (sg_trace0_delta_l ..) <| .conj (sb_guard0_delta_l ..) <| .conj (sg_ball0_delta_l ..) <|
    .conj (sb_guard0_delta_l ..) <| .conj (sg_iff0_delta_l ..) (.conj (sg_ball0_delta_l ..) (sb_and0_delta_l ..))

theorem sg_bset0_read_l {k : M.Models KP} {U D t n l m F V j g r : M.Domain} (tr : M.TransitiveSet U) (fU : M.mem F U)
    (nl : M.SuccessorOf l n) : Sg_bset0_d k U D t n l m F V j g r ↔ Sg_bset_d (kp_pair_l k) D t n m F V j g r := by
  simp only [Sg_bset0_d, sg_trace0_read_l tr fU nl, sb_guard0_read_l tr fU, sg_ball0_read_l tr fU,
    sg_iff0_read_l tr fU, sb_and0_read_l tr fU]
  refine ⟨fun ⟨h, _, a, _, b, _, c, _, d, _, e, _, q⟩ => ⟨h,a,b,c,d,e,q⟩, ?_⟩
  rintro ⟨h,a,b,c,d,e,trace,⟨v,w,z,hv,hw,hz,ha⟩,⟨p,q,hn,hq,hb⟩,⟨v',w',z',hv',hw',hz',hc⟩,
    ⟨a',b',hd,hn',hor⟩,⟨p',q',he,he',hf⟩,both⟩
  have hr : M.mem h m := by
    obtain_dep ⟨_, _, fn, nh, _⟩ := trace
    exact fn.output_mem_of_pairMember nh
  obtain_dep ⟨o, ho, hh⟩ := hor
  exact ⟨h,hr,a,ha.row_mem_l tr fU,b,hb.row_mem_l tr fU,c,hc.row_mem_l tr fU,d,hh.row_mem_l tr fU,e,hf.row_mem_l tr fU,
    trace,⟨v,w,z,hv,hw,hz,ha⟩,⟨p,q,hn,hq,hb⟩,⟨v',w',z',hv',hw',hz',hc⟩,⟨a',b',hd,hn',o,ho,hh⟩,⟨p',q',he,he',hf⟩,both⟩

end YesMetaZFC.SetTheory.Internal
