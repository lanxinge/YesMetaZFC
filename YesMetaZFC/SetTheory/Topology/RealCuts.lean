import YesMetaZFC.SetTheory.Topology.RealDyadic
import YesMetaZFC.SetTheory.Descriptive.Topology.Topology

/-! # 模型内二进有理数切割及其实数拓扑 -/

namespace YesMetaZFC.SetTheory.Topology

open Definitional.Project Combinatorics Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Rd_cut_d / rd_cut_m[𝒞] (z Q r) in M using I :=
  ⟪r ⊆ Q ∧ (∃ q, q ∈ r) ∧ (∃ q ∈ Q, q ∉ r) ∧
    (∀ p ∈ Q, ∀ q ∈ r, Rd_dy_lt_d(z,p,q) → p ∈ r) ∧
    ∀ p ∈ r, ∃ q ∈ r, Rd_dy_lt_d(z,p,q)⟫

/-- 切割 r 严格小于有理数 u 当且仅当有一个更小的有理数已在切割之外。 -/
set_predicate Rd_below_d / rd_below_m[𝒞] (z Q r u) in M using I :=
  ⟪∃ p ∈ Q, Rd_dy_lt_d(z,p,u) ∧ p ∉ r⟫

set_predicate Rd_real_open_d / rd_real_open_m[𝒞] (z Q R U) in M using I :=
  ⟪U ⊆ R ∧ ∀ r ∈ U, ∃ l u, l ∈ Q ∧ u ∈ Q ∧ l ∈ r ∧ Rd_below_d(z,Q,r,u) ∧
    ∀ y ∈ R, l ∈ y → Rd_below_d(z,Q,y,u) → y ∈ U⟫

structure Rd_reals_d (ω z o Q R σ : M.Domain) : Prop where
  dyadic : Rd_dyadic_d I ω z o Q
  cuts : ∀ r, M.mem r R ↔ Rd_cut_d I z Q r
  topology : Top_d R σ
  opens : ∀ U, M.mem U σ ↔ Rd_real_open_d I z Q R U

private theorem rd_dy_sides_l (h : M.Models ZF) {ω z o Q q : M.Domain}
    (hω : M.IsOmega ω) (d : Rd_dyadic_d I ω z o Q) (qq : M.mem q Q) :
    ∃ l u, M.mem l Q ∧ M.mem u Q ∧ Rd_dy_lt_d I z l q ∧ Rd_dy_lt_d I z q u := by
  obtain ⟨b,bw,band⟩ := rd_dy_band_large_l I (ZF.modelsKP h) hω d qq qq
  obtain ⟨n,bn,nw⟩ := hω.1.2 b bw
  obtain ⟨L,U,lq,uq,lu⟩ := rd_dy_band_l I h hω d nw
  exact ⟨L,U,lq,uq,band n L U nw bn.predecessor_mem lu⟩

theorem rd_cut_interval_l (h : M.Models ZF) {ω z o Q r : M.Domain}
    (hω : M.IsOmega ω) (d : Rd_dyadic_d I ω z o Q) (c : Rd_cut_d I z Q r) :
    ∃ l u, M.mem l Q ∧ M.mem u Q ∧ M.mem l r ∧ Rd_below_d I z Q r u := by
  obtain ⟨l,lr⟩ := c.2.1
  obtain ⟨p,pq,pr⟩ := c.2.2.1
  obtain ⟨_,u,_,uq,_,pu⟩ := rd_dy_sides_l I h hω d pq
  exact ⟨l,u,c.1 l lr,uq,lr,p,pq,pu,pr⟩

theorem rd_cut_rational_l (h : M.Models ZF) {ω z o Q q : M.Domain}
    (hω : M.IsOmega ω) (d : Rd_dyadic_d I ω z o Q) (qq : M.mem q Q) :
    ∃ r, Rd_cut_d I z Q r ∧ ∀ p, M.mem p r ↔ M.mem p Q ∧ Rd_dy_lt_d I z p q := by
  let w := hω.isOrdinal (ZF.modelsKP h)
  let φ : UnarySchema 2 := {code := closedₛ rd_dy_lt_m 𝒞 (.bound 2) .newest (.bound 1)}
  let η := (⟨fun _ => z,fun _ => z⟩ : Env M 1).push q
  have sat p : φ.denote η p ↔ Rd_dy_lt_d I z p q := readₛ rd_dy_lt_sat_l I h.1 ..
  obtain ⟨r,rr⟩ := ZF.separation_exists_d h φ η Q
  have read p := (rr p).trans (and_congr_right fun _ => sat p)
  obtain ⟨l,_,lq,_,lq',_⟩ := rd_dy_sides_l I h hω d qq
  refine ⟨r,⟨fun p pr => ((read p).mp pr).1,⟨l,(read l).mpr ⟨lq,lq'⟩⟩,
    ⟨q,qq,fun qr => rd_dy_irrefl_l I w d qq ((read q).mp qr).2⟩,?_,?_⟩,read⟩
  · intro p pq x xr px
    obtain ⟨xq,xlt⟩ := (read x).mp xr
    exact (read p).mpr ⟨pq,rd_dy_trans_l I w h.1 d pq xq qq px xlt⟩
  · intro p pr
    obtain ⟨pq,plt⟩ := (read p).mp pr
    exact (rd_dy_dense_l I h hω d pq qq plt).imp fun s hs => ⟨(read s).mpr ⟨hs.1,hs.2.2⟩,hs.2.1⟩

theorem rd_below_mono_l {ω z o Q r a b : M.Domain} (ext : Extensional M) (w : M.IsOrdinal ω)
    (d : Rd_dyadic_d I ω z o Q) (aq : M.mem a Q) (bq : M.mem b Q)
    (ab : Rd_dy_lt_d I z a b) (ra : Rd_below_d I z Q r a) : Rd_below_d I z Q r b :=
  ra.imp fun _ hp => ⟨hp.1,rd_dy_trans_l I w ext d hp.1 aq bq hp.2.1 ab,hp.2.2⟩

/-- 所有无最大元的非空真切割组成实数集，开集由有理端点的开区间给出。 -/
theorem rd_real_line_l (h : M.Models ZF) {ω z o Q : M.Domain}
    (hω : M.IsOmega ω) (d : Rd_dyadic_d I ω z o Q) :
    ∃ R σ, Rd_reals_d I ω z o Q R σ := by
  let K := ZF.modelsKP h
  let w := hω.isOrdinal K
  obtain ⟨P,p⟩ := ZF.exists_powerSet h Q
  let φ : UnarySchema 2 := {code := closedₛ rd_cut_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => z,fun _ => z⟩ : Env M 1).push Q
  have sat r : φ.denote η r ↔ Rd_cut_d I z Q r := readₛ rd_cut_sat_l I h.1 ..
  obtain ⟨R,r⟩ := ZF.separation_exists_d h φ η P
  have cuts x : M.mem x R ↔ Rd_cut_d I z Q x :=
    (r x).trans ⟨fun a => (sat x).mp a.2,fun a => ⟨(p x).mpr a.1,(sat x).mpr a⟩⟩
  obtain ⟨X,x⟩ := ZF.exists_powerSet h R
  let ψ : UnarySchema 3 := {code := closedₛ rd_real_open_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let ξ := η.push R
  have holds U : ψ.denote ξ U ↔ Rd_real_open_d I z Q R U := readₛ rd_real_open_sat_l I h.1 ..
  obtain ⟨σ,s⟩ := ZF.separation_exists_d h ψ ξ X
  have op U : M.mem U σ ↔ Rd_real_open_d I z Q R U :=
    (s U).trans ⟨fun a => (holds U).mp a.2,fun a => ⟨(x U).mpr a.1,(holds U).mpr a⟩⟩
  have nonempty_interval {r} (rr : M.mem r R) := rd_cut_interval_l I h hω d ((cuts r).mp rr)
  refine ⟨R,σ,d,cuts,⟨fun U u => ((op U).mp u).1,?_,?_,?_,?_⟩,op⟩
  · exact (op R).mpr ⟨fun _ => id,fun r rr => (nonempty_interval rr).imp fun l ⟨u,lq,uq,lr,ru⟩ =>
      ⟨u,lq,uq,lr,ru,fun _ y _ _ => y⟩⟩
  · obtain ⟨e,empty⟩ := KP.exists_empty K
    exact ⟨e,empty,(op e).mpr ⟨fun x xe => (empty x xe).elim,fun x xe => (empty x xe).elim⟩⟩
  · intro U V uo vo
    obtain ⟨W,ww⟩ := KP.intersection_exists_d K U V
    have u := (op U).mp uo
    have v := (op V).mp vo
    refine ⟨W,ww,(op W).mpr ⟨fun y yw => u.1 y ((ww y).mp yw).1,?_⟩⟩
    intro y yw
    obtain ⟨a,b,aq,bq,ay,yb,u⟩ := u.2 y ((ww y).mp yw).1
    obtain ⟨c,d₀,cq,dq,cy,yd,v⟩ := v.2 y ((ww y).mp yw).2
    obtain ⟨l,lq,ly,low⟩ : ∃ l, M.mem l Q ∧ M.mem l y ∧
        ∀ r, M.mem r R → M.mem l r → M.mem a r ∧ M.mem c r := by
      rcases rd_dy_cmp_l I h w d aq cq with e | lt | gt
      · exact ⟨a,aq,ay,fun r _ ar => ⟨ar,e ▸ ar⟩⟩
      · exact ⟨c,cq,cy,fun r rr cr => ⟨((cuts r).mp rr).2.2.2.1 a aq c cr lt,cr⟩⟩
      · exact ⟨a,aq,ay,fun r rr ar => ⟨ar,((cuts r).mp rr).2.2.2.1 c cq a ar gt⟩⟩
    obtain ⟨t,tq,yt,high⟩ : ∃ t, M.mem t Q ∧ Rd_below_d I z Q y t ∧
        ∀ r, Rd_below_d I z Q r t → Rd_below_d I z Q r b ∧ Rd_below_d I z Q r d₀ := by
      rcases rd_dy_cmp_l I h w d bq dq with e | lt | gt
      · exact ⟨b,bq,yb,fun r rb => ⟨rb,e ▸ rb⟩⟩
      · exact ⟨b,bq,yb,fun r rb => ⟨rb,rd_below_mono_l I h.1 w d bq dq lt rb⟩⟩
      · exact ⟨d₀,dq,yd,fun r rd => ⟨rd_below_mono_l I h.1 w d dq bq gt rd,rd⟩⟩
    exact ⟨l,t,lq,tq,ly,yt,fun r rr lr rt =>
      (ww r).mpr ⟨u r rr (low r rr lr).1 (high r rt).1,v r rr (low r rr lr).2 (high r rt).2⟩⟩
  · intro D ds
    obtain ⟨U,u⟩ := KP.exists_union K D
    refine ⟨U,u,(op U).mpr ⟨fun x xu => ((u x).mp xu).elim fun V hv => ((op V).mp (ds V hv.1)).1 x hv.2,?_⟩⟩
    intro x xu
    obtain ⟨V,vd,xv⟩ := (u x).mp xu
    obtain ⟨l,t,lq,tq,lx,xt,inside⟩ := ((op V).mp (ds V vd)).2 x xv
    exact ⟨l,t,lq,tq,lx,xt,fun r rr lr rt => (u r).mpr ⟨V,vd,inside r rr lr rt⟩⟩

theorem rd_real_rays_l (h : M.Models ZF) {ω z o Q R σ q : M.Domain}
    (hω : M.IsOmega ω) (r : Rd_reals_d I ω z o Q R σ) (qq : M.mem q Q) :
    ∃ U V, M.mem U σ ∧ M.mem V σ ∧
      (∀ x, M.mem x U ↔ M.mem x R ∧ M.mem q x) ∧
      (∀ x, M.mem x V ↔ M.mem x R ∧ Rd_below_d I z Q x q) := by
  let φ : UnarySchema 1 := {code := closedₛ .mem (.bound 1) .newest}
  obtain ⟨U,u⟩ := ZF.separation_exists_d h φ ⟨fun _ => q,fun _ => q⟩ R
  let ψ : UnarySchema 3 := {code := closedₛ rd_below_m 𝒞 (.bound 3) (.bound 2) .newest (.bound 1)}
  let η := (⟨fun _ => z,fun _ => z⟩ : Env M 1).push Q |>.push q
  have sat x : ψ.denote η x ↔ Rd_below_d I z Q x q := readₛ rd_below_sat_l I h.1 ..
  obtain ⟨V,v⟩ := ZF.separation_exists_d h ψ η R
  have read x := (v x).trans (and_congr_right fun _ => sat x)
  have uu x : M.mem x U ↔ M.mem x R ∧ M.mem q x := u x
  refine ⟨U,V,(r.opens U).mpr ⟨fun x xu => ((uu x).mp xu).1,?_⟩,
    (r.opens V).mpr ⟨fun x xv => ((read x).mp xv).1,?_⟩,uu,read⟩
  · intro x xu
    obtain ⟨xr,qx⟩ := (uu x).mp xu
    obtain ⟨_,t,_,tq,_,xt⟩ := rd_cut_interval_l I h hω r.dyadic ((r.cuts x).mp xr)
    exact ⟨q,t,qq,tq,qx,xt,fun y yr qy _ => (uu y).mpr ⟨yr,qy⟩⟩
  · intro x xv
    obtain ⟨xr,xq⟩ := (read x).mp xv
    have cut := (r.cuts x).mp xr
    obtain ⟨l,lx⟩ := cut.2.1
    exact ⟨l,q,cut.1 l lx,qq,lx,xq,fun y yr _ yq => (read y).mpr ⟨yr,yq⟩⟩

end YesMetaZFC.SetTheory.Topology
