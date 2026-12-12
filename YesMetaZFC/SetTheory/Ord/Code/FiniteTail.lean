import YesMetaZFC.SetTheory.Ord.Code.Parity

/-! # 序数有限尾的有界证书

从零或极限序数出发，沿内部有限列检查每次取后继。这个证书确定序数的
极限部分与自然数尾，可在限序数内给序数加上任意内部自然数编号。 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Oc_tail_d / oc_tail_m (U c n l F a) in M using k,k.1 :=
  ⟪KP.n0_sat_l(n) ∧ (num0_sat_l[0] (c) ∨ KP.limit0_sat_l(c)) ∧ KP.succ0_sat_l(l,n) ∧
    fn0_sat_l(l,U,F) ∧ rd_entry0_sat_l(n,a,F) ∧
    (∃ z ∈ l, num0_sat_l[0] (z) ∧ rd_entry0_sat_l(z,c,F)) ∧
    (∀ i ∈ n, ∃ j ∈ l, KP.succ0_sat_l(j,i) ∧ ∃ x ∈ U, ∃ y ∈ U,
      rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(j,y,F) ∧ KP.succ0_sat_l(y,x))⟫

theorem oc_tail_delta_l {d} (U c n l F a : Term d) : (oc_tail_m U c n l F a).IsDelta0 :=
  .conj (KP.n0_delta_l _) <| .conj (.disj (num0_delta_l ..) (KP.limit0_delta_l _)) <| .conj (KP.succ0_delta_l ..) <|
    .conj (fn0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (.existsMem _ (.conj (num0_delta_l ..) (rd_entry0_delta_l ..)))
      (.forallMem _ (.existsMem _ (.conj (KP.succ0_delta_l ..) (.existsMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (KP.succ0_delta_l ..))))))))

theorem Oc_tail_d.retarget_l {U V c n l F a : M.Domain} (h : Oc_tail_d U c n l F a)
    (inside : ∀ i x, Rd_entry_d i x F → M.mem x V) :
    Oc_tail_d V c n l F a := by
  obtain_dep ⟨nn,base,nl,ff,na,start,step⟩ := h
  refine ⟨nn,base,nl,ff.retarget_l inside,na,start,fun i hi => ?_⟩
  obtain_dep ⟨j,jl,ij,x,_,y,_,ix,jy,xy⟩ := step i hi
  exact ⟨j,jl,ij,x,inside i x ix,y,inside j y jy,ix,jy,xy⟩

theorem Oc_tail_d.mono_l {U V c n l F a : M.Domain} (h : Oc_tail_d U c n l F a) (uv : M.MemberSubset U V) :
    Oc_tail_d V c n l F a :=
  h.retarget_l fun _ x hx => uv x (h.2.2.2.1.bound_l hx).2

private theorem oc_tail_base_ord_l {a : M.Domain} (h : Num_d 0 a ∨ M.IsLimitOrdinal a) : M.IsOrdinal a :=
  h.elim Structure.IsOrdinal.of_no_members And.left

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (e : Extensional M) in
private set_predicate Oc_tail_at_d / oc_tail_at_m (U l F c i) in M using I,e :=
  ⟪i ∈ l → ∀ x ∈ U, rd_entry0_sat_l(i,x,F) → Formula.satisfies_isOrdinalAddition_iff(x,c,i)⟫

/-- 逐行核验的后继列读回原序数加法。 -/
theorem Oc_tail_d.value_l (Z : M.Models ZF) {ω U c n l F a : M.Domain} (hw : M.IsOmega ω) (h : Oc_tail_d U c n l F a) :
    M.mem n ω ∧ (Num_d 0 c ∨ M.IsLimitOrdinal c) ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) a c n := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  obtain_dep ⟨nn,base,nl,ff,na,⟨z,_,zz,zc⟩,step⟩ := h
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have nw := hw'.eq_l Z.1 hw ▸ (nat n).mpr nn
  let η : Env M 4 := ⟨fun i => [c,F,l,U].get i,fun _ => U⟩
  let φ : UnarySchema 4 := {code := closedₛ (oc_tail_at_m (𝒞 := kpair_convention_l)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i : φ.denote η i ↔ Oc_tail_at_d I U l F c i := readₛ oc_tail_at_sat_l I Z.1 ..
  have all : Oc_tail_at_d I U l F c n := by
    apply (sat n).mp
    apply hw.induction (fun i => φ.denote η i) (ZF.separation_exists_d Z φ η ω) ?_ ?_ n nw
    · intro e ee
      have eq := Z.1.eq_of_same_members e z fun x => iff_of_false (ee x) (zz x)
      subst e
      apply (sat z).mpr
      intro _ x _ zx
      have eq := (fn0_function_l k ff).1.2 z x c zx zc
      exact (ZF.ordinalAddition_zero_iff Z I zz).mpr eq
    · intro i iw ih j ij
      apply (sat j).mpr
      intro jl y _ jy
      have in' : M.mem i n := ((nl j).mp jl).elim (fun hj => (ow.mem nw).transitive j hj i ij.predecessor_mem)
        (fun h => Z.1.eq_of_same_members j n h ▸ ij.predecessor_mem)
      obtain_dep ⟨j',_,ij',x,xU,y',_,ix,jy',xy⟩ := step i in'
      have eq := ij'.eq Z.1 ij
      subst j'
      have eq := (fn0_function_l k ff).1.2 j y' y jy' jy
      refine (ZF.ordinalAddition_successor_iff Z I (ow.mem iw) ij).mpr ⟨x,?_,eq ▸ xy⟩
      exact (sat i).mp ih ((nl i).mpr (.inl in')) x xU ix
  exact ⟨nw,base,all nl.predecessor_mem a (ff.bound_l na).2 na⟩

/-- 零或极限部分与有限尾由端点唯一决定。 -/
theorem oc_tail_coordinates_l (Z : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω c d n m a : M.Domain} (hw : M.IsOmega ω) (nw : M.mem n ω) (mw : M.mem m ω)
    (hc : Num_d 0 c ∨ M.IsLimitOrdinal c) (hd : Num_d 0 d ∨ M.IsLimitOrdinal d)
    (h : M.IsOrdinalAddition I a c n) (g : M.IsOrdinalAddition I a d m) : c = d ∧ n = m := by
  let k := ZF.modelsKP Z
  let ow := hw.isOrdinal k
  have oc := oc_tail_base_ord_l hc
  have od := oc_tail_base_ord_l hd
  have impossible {c d n m} (cd : M.mem c d) (hd : Num_d 0 d ∨ M.IsLimitOrdinal d) (nw : M.mem n ω) (mw : M.mem m ω)
      (h : M.IsOrdinalAddition I a c n) (g : M.IsOrdinalAddition I a d m) : False := by
    have dl := hd.resolve_left (fun e => e c cd)
    have ad := ZF.oa_finite_bound_l Z I hw dl cd nw h
    exact (ZF.ordinalAddition_left_eq_or_mem Z I (ow.mem mw) g).elim
      (fun e => KP.mem_irrefl_d k a (e ▸ ad))
      (fun da => KP.mem_irrefl_d k a ((dl.1.mem ad).transitive d da a ad))
  rcases KP.ordinal_trichotomy_l k oc od with e | cd | dc
  · subst d
    exact ⟨rfl,ZF.ordinalAddition_right_injective Z I oc (ow.mem nw) (ow.mem mw) h g⟩
  · exact (impossible cd hd nw mw h g).elim
  · exact (impossible dc hc mw nw g h).elim

theorem oc_tail_exists_l (Z : M.Models ZF) {ω U a : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal U)
    (aU : M.mem a U) : ∃ c n l F, Oc_tail_d U c n l F a := by
  obtain_dep ⟨n,nw,l,F,G,b,nl,ff,_,na,_,⟨z,zl,c,_,zz,base,zc,_⟩,step⟩ := oc_double_exists_l Z hw lim aU
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have nn := (nat n).mp ((hw'.eq_l Z.1 hw).symm ▸ nw)
  refine ⟨c,n,l,F,nn,base,nl,ff,na,⟨z,zl,zz,zc⟩,fun i hi => ?_⟩
  obtain_dep ⟨j,jl,ij,x,xU,y,yU,_,_,_,_,_,_,ix,jy,_,_,xy,_,_⟩ := step i hi
  exact ⟨j,jl,ij,x,xU,y,yU,ix,jy,xy⟩

theorem oc_tail_cert_l (Z : M.Models ZF) {ω U c n a : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal U)
    (aU : M.mem a U) (hc : Num_d 0 c ∨ M.IsLimitOrdinal c) (nw : M.mem n ω)
    (add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) a c n) : ∃ l F, Oc_tail_d U c n l F a := by
  obtain_dep ⟨d,m,l,F,h⟩ := oc_tail_exists_l Z hw lim aU
  obtain_dep ⟨mw,hd,value⟩ := h.value_l Z hw
  obtain ⟨rfl,rfl⟩ := oc_tail_coordinates_l Z (kp_pair_l (ZF.modelsKP Z)) hw nw mw hc hd add value
  exact ⟨l,F,h⟩

end YesMetaZFC.SetTheory
