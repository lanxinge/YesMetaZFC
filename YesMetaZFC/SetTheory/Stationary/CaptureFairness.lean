import YesMetaZFC.SetTheory.Stationary.CaptureState
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.SetTheory.TransitiveClosure

/-! # 实际内部运行中的公平性和保护 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Cs_run_d (ω V H F g Q : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I g ω Q
  state : ∀ i r, M.PairMember I i r g → ∃ v : Fin 4 → M.Domain,
    Rt_tuple_d v r ∧ Cs_state_d I ω V H F v
  link : ∀ i j r s (v w : Fin 4 → M.Domain), M.SuccessorOf j i →
    M.PairMember I i r g → M.PairMember I j s g → Rt_tuple_d v r → Rt_tuple_d w s →
    Cs_link_d I ω V v w
  first : ∀ i r (v : Fin 4 → M.Domain), (∀ x, ¬ M.mem x i) →
    M.PairMember I i r g → Rt_tuple_d v r → M.SuccessorOf (v 0) i

/-- 第 i 个记录恰有 i+1 行，归纳性质由实际函数图及记录公式分离。 -/
theorem Cs_run_d.depth_l (hZF : M.Models ZF) {ω V H F g Q : M.Domain}
    (hω : M.IsOmega ω) (run : Cs_run_d I ω V H F g Q)
    {i r : M.Domain} {v : Fin 4 → M.Domain} (hi : M.PairMember I i r g) (rv : Rt_tuple_d v r) :
    M.SuccessorOf (v 0) i := by
  let ρ : Env M 1 := ⟨fun _ => g,fun _ => g⟩
  let φ : UnarySchema 1 := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Internal.rt_tuple_closed_l]] .forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
      (rb_exists_m (n := 4) (.conj
        (rt_tuple_m (fun k : Fin 4 => .bound (k.castAdd 3)) (.bound 4))
        (Formula.isSuccessor (.bound 0) (.bound 5))))) }
  let P (j : M.Domain) : Prop := ∀ s, M.PairMember I j s g →
    ∃ w : Fin 4 → M.Domain, Rt_tuple_d w s ∧ M.SuccessorOf (w 0) j
  have sat j : φ.denote ρ j ↔ P j := by
    simp only [φ,P,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I,rb_exists_sat_l,Formula.satisfies_conj_iff,
      rt_tuple_sat_l hZF.1,Formula.satisfies_isSuccessor_iff,Definitional.Term.eval,
      Fin.addCases_left]
    rfl
  have depths : ∀ j, M.mem j ω → P j := by
    apply hω.induction P
    · obtain_dep ⟨S,sep⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨S,fun j => (sep j).trans (and_congr_right fun _ => sat j)⟩
    · intro o empty s hs
      obtain_dep ⟨w,ws,_⟩ := run.state o s hs
      exact ⟨w,ws,run.first o s w empty hs ws⟩
    · intro j hj ih k succ s hs
      obtain_dep ⟨r,_,hr⟩ := run.function.2.2 j hj
      obtain_dep ⟨v,vr,d⟩ := ih r hr
      obtain_dep ⟨w,ws,_⟩ := run.state k s hs
      have eq := d.eq hZF.1 succ
      exact ⟨w,ws,eq ▸ (run.link j k r s v w succ hr hs vr ws).1⟩
  obtain_dep ⟨w,ws,d⟩ := depths i (run.function.input_mem_of_pairMember hi) r hi
  exact rt_tuple_inj_l ws rv ▸ d

/-- 旧壳、保护集及旧表嵌入新阶段，且旧保护范围内的交迹完全相同。 -/
private set_predicate Cs_keep_d / cs_keep_m (ω v:4 w:4) in M using I :=
  ⟪Formula.satisfies_subset_iff(v[0] , w[0]) ∧ Formula.satisfies_subset_iff(v[1] , w[1]) ∧
    Formula.satisfies_subset_iff(v[2] , w[2]) ∧ (∀ x ∈ v[2] , x ∈ w[1] ↔ x ∈ v[1]) ∧
    (∀ p i j y, OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, j) → i ∈ v[0] → j ∈ ω →
    (Formula.satisfies_orderedPairMem_iff(p, y, w[3]) ↔ Formula.satisfies_orderedPairMem_iff(p, y, v[3])))⟫

@[simp] private theorem cs_keep_closed_l {n} (ω : Term n) (v w : Fin 4 → Term n)
    (hw : ω.freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) (hz : ∀ i, (w i).freeSupport = []) :
    (cs_keep_m (𝒞 := 𝒞) ω v w).FreeClosed := by
  simp -implicitDefEqProofs [cs_keep_m,Definitional.Formula.FreeClosed,hw,hv,hz]

theorem Cs_run_d.keep_l (hZF : M.Models ZF) {ω V H F g Q : M.Domain}
    (hω : M.IsOmega ω) (run : Cs_run_d I ω V H F g Q) {i j r s : M.Domain}
    {v w : Fin 4 → M.Domain} (ij : M.mem i j) (hr : M.PairMember I i r g)
    (hs : M.PairMember I j s g) (rv : Rt_tuple_d v r) (sw : Rt_tuple_d w s) : Cs_keep_d I ω v w := by
  let v₀ : Fin 4 → Term 11 := fun k => .bound (Fin.natAdd 4 (k.castAdd 3))
  let w₀ : Fin 4 → Term 11 := fun k => .bound (k.castAdd 7)
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let φ : BinarySchema 1 := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Internal.rt_tuple_closed_l,v₀,w₀]] rb_exists_m (n := 4) (rb_exists_m (n := 4)
      (.conj (rt_tuple_m v₀ (.bound 9)) (.conj (rt_tuple_m w₀ (.bound 8))
        (cs_keep_m (𝒞 := 𝒞) (.bound 10) v₀ w₀)))) }
  have sat a b : φ.denote ρ a b ↔ ∃ v w : Fin 4 → M.Domain,
      Rt_tuple_d v a ∧ Rt_tuple_d w b ∧ Cs_keep_d I ω v w := by
    simp only [φ,schema_eval,rb_exists_sat_l,Formula.satisfies_conj_iff,rt_tuple_sat_l hZF.1,
      cs_keep_sat_l I,v₀,w₀,Definitional.Term.eval,Fin.addCases_left,Fin.addCases_right]
    rfl
  have trans a b c (_ : M.mem a Q) (_ : M.mem b Q) (_ : M.mem c Q)
      (ha : φ.denote ρ a b) (hb : φ.denote ρ b c) : φ.denote ρ a c := by
    obtain_dep ⟨u,v,au,bv,d₁,X₁,a₁,t₁,J₁⟩ := (sat a b).mp ha
    obtain_dep ⟨v',w,bv',cw,d₂,X₂,a₂,t₂,J₂⟩ := (sat b c).mp hb
    have eq := rt_tuple_inj_l bv' bv
    subst v'
    exact (sat a c).mpr ⟨u,w,au,cw,fun x hx => d₂ x (d₁ x hx),
      fun x hx => X₂ x (X₁ x hx),fun x hx => a₂ x (a₁ x hx),
      fun x hx => (t₂ x (a₁ x hx)).trans (t₁ x hx),
      fun p i j y pair hi hj => (J₂ p i j y pair (d₁ i hi) hj).trans (J₁ p i j y pair hi hj)⟩
  have step a b r s (succ : M.SuccessorOf b a) (hr : M.PairMember I a r g)
      (hs : M.PairMember I b s g) : φ.denote ρ r s := by
    obtain_dep ⟨v,rv,_⟩ := run.state a r hr
    obtain_dep ⟨w,sw,_⟩ := run.state b s hs
    obtain_dep ⟨d,X,A,t,⟨_,_,append⟩,_⟩ := run.link a b r s v w succ hr hs rv sw
    exact (sat r s).mpr ⟨v,w,rv,sw,fun x hx => (d x).mpr (Or.inl hx),X,A,t,
      fun _ _ _ _ pair hi hj => Cq_append_d.old_l I (ZF.modelsKP hZF) append hi hj pair⟩
  obtain_dep ⟨v',w',rv',sw',keep⟩ := (sat r s).mp (ZF.rel_chain_l I hZF φ ρ hω run.function trans step i j r s ij hr hs)
  have ev := rt_tuple_inj_l rv' rv
  have ew := rt_tuple_inj_l sw' sw
  subst v' w'
  exact keep

/-- 出生壳中的每个预稠密任务在其内部配对编码轮获得捕获。 -/
theorem Cs_run_d.hit_l (hZF : M.Models ZF) {ω V H F g Q : M.Domain}
    (hω : M.IsOmega ω) (run : Cs_run_d I ω V H F g Q)
    {i r D : M.Domain} {v : Fin 4 → M.Domain}
    (hr : M.PairMember I i r g) (rv : Rt_tuple_d v r) (inside : M.mem D (v 1))
    (sub : M.MemberSubset D V) (dense : Ct_predense_d I ω V D) :
    ∃ (e n j s t : M.Domain) (u w : Fin 4 → M.Domain), M.mem e ω ∧ Oc_pair_d I i e n ∧
      M.SuccessorOf j n ∧ M.PairMember I n s g ∧ M.PairMember I j t g ∧
      Rt_tuple_d u s ∧ Rt_tuple_d w t ∧ Cs_done_d D (w 1) (w 2) := by
  have hi := run.function.input_mem_of_pairMember hr
  have dep := run.depth_l I hZF hω hr rv
  obtain_dep ⟨v',rv',state⟩ := run.state i r hr
  have eq := rt_tuple_inj_l rv' rv
  subst v'
  obtain_dep ⟨e,p,he,pair,value⟩ := state.2.2.2.2.2.2.2 i dep D inside
  obtain_dep ⟨n,j,code,succ,hj,ij⟩ := cq_service_l I hZF hω hi he
  have hn := hω.transitive (ZF.modelsKP hZF) j hj n succ.predecessor_mem
  obtain_dep ⟨s,_,hs⟩ := run.function.2.2 n hn
  obtain_dep ⟨t,_,ht⟩ := run.function.2.2 j hj
  obtain_dep ⟨u,su,us⟩ := run.state n s hs
  obtain_dep ⟨w,tw,_⟩ := run.state j t ht
  have val : M.PairMember I p D (u 3) := by
    rcases (succ i).mp ij with before | same
    · have keep := run.keep_l I hZF hω before hr hs rv su
      exact (keep.2.2.2.2 p i e D pair dep.predecessor_mem he).mpr value
    · have en := hZF.1.eq_of_same_members i n same
      subst n
      have er := run.function.1.2 i r s hr hs
      subst s
      exact rt_tuple_inj_l rv su ▸ value
  obtain_dep ⟨z,_,pick,done⟩ := (run.link n j s t u w succ hs ht su tw).2.2.2.2.2
  obtain_dep ⟨_,_,fn⟩ := us.2.2.2.2.2.2.1.2
  have eq := Cq_pick_d.hit_l I pick fn.1 hi he code (run.depth_l I hZF hω hs su) pair val
  subst z
  exact_pack ⟨e,n,j,s,t,u,w,he,code,succ,hs,ht,su,tw,done sub dense⟩

/-- 由实际运行图分离状态坐标的值域，随后取内部并集。 -/
theorem Cs_run_d.union_l (hZF : M.Models ZF) {ω V H F g Q : M.Domain}
    (run : Cs_run_d I ω V H F g Q) (k : Fin 4) :
    ∃ A U, M.IsUnionOf U A ∧
      ∀ X, M.mem X A ↔ ∃ (i r : M.Domain) (v : Fin 4 → M.Domain),
        M.PairMember I i r g ∧ Rt_tuple_d v r ∧ v k = X := by
  obtain_dep ⟨T,trans,hQT,_⟩ := ZF.tc_exists_l I hZF Q
  let ρ : Env M 1 := ⟨fun _ => g,fun _ => g⟩
  let φ : UnarySchema 1 := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Internal.rt_tuple_closed_l]] .existsE (.existsE (.conj (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))
      (rb_exists_m (n := 4) (.conj (rt_tuple_m (fun k : Fin 4 => .bound (k.castAdd 4)) (.bound 4))
        (Formula.extensionalEq (.bound (k.castAdd 4)) (.bound 6)))))) }
  have sat X : φ.denote ρ X ↔ ∃ (i r : M.Domain) (v : Fin 4 → M.Domain),
      M.PairMember I i r g ∧ Rt_tuple_d v r ∧ v k = X := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I,rb_exists_sat_l,rt_tuple_sat_l hZF.1,
      Formula.satisfies_extensionalEq_iff_eq hZF.1,Definitional.Term.eval,
      Fin.addCases_left]
    constructor
    · rintro ⟨i,r,hr,v,rv,hv⟩
      exact_pack ⟨i,r,v,hr,rv,hv⟩
    · rintro ⟨i,r,v,hr,rv,hv⟩
      exact_pack ⟨i,r,hr,v,rv,hv⟩
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d hZF φ ρ T
  obtain_dep ⟨U,union⟩ := KP.exists_union (ZF.modelsKP hZF) A
  refine ⟨A,U,union,fun X => (sep X).trans ((and_congr_right fun _ => sat X).trans ?_)⟩
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain_dep ⟨i,r,v,hr,rv,rfl⟩ := h
  exact Internal.Rt_tuple_d.members_l rv trans (trans Q hQT r (run.function.output_mem_of_pairMember hr)) k

/-- 每个旧阶段的保护交迹与最终并壳的交迹完全相等。 -/
theorem Cs_run_d.protect_l (hZF : M.Models ZF) {ω V H F g Q A U : M.Domain}
    (hω : M.IsOmega ω) (run : Cs_run_d I ω V H F g Q) (union : M.IsUnionOf U A)
    (read : ∀ X, M.mem X A ↔ ∃ (i r : M.Domain) (v : Fin 4 → M.Domain),
      M.PairMember I i r g ∧ Rt_tuple_d v r ∧ v 1 = X)
    {i r : M.Domain} {v : Fin 4 → M.Domain}
    (hr : M.PairMember I i r g) (rv : Rt_tuple_d v r) :
    M.MemberSubset (v 1) U ∧ ∀ x, M.mem x (v 2) → (M.mem x U ↔ M.mem x (v 1)) := by
  have into : M.MemberSubset (v 1) U :=
    fun x hx => (union x).mpr ⟨v 1,(read (v 1)).mpr ⟨i,r,v,hr,rv,rfl⟩,hx⟩
  refine ⟨into,fun x hx => ⟨fun hxU => ?_,into x⟩⟩
  obtain_dep ⟨Y,hY,hxY⟩ := (union x).mp hxU
  obtain_dep ⟨j,s,w,hs,sw,rfl⟩ := (read Y).mp hY
  have hi := run.function.input_mem_of_pairMember hr
  have hj := run.function.input_mem_of_pairMember hs
  rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare i hi j hj with eq | ij | ji
  · have e := hZF.1.eq_of_same_members i j eq
    subst j
    have e := run.function.1.2 i r s hr hs
    subst s
    exact rt_tuple_inj_l sw rv ▸ hxY
  · exact ((run.keep_l I hZF hω ij hr hs rv sw).2.2.2.1 x hx).mp hxY
  · exact (run.keep_l I hZF hω ji hs hr sw rv).2.1 x hxY

/-- 保护范围包括整个捕获支撑，所以原见证在最终并壳上仍给同一精确迹。 -/
theorem Cs_run_d.done_union_l (hZF : M.Models ZF) {ω V H F g Q A U B a : M.Domain}
    (hω : M.IsOmega ω) (run : Cs_run_d I ω V H F g Q) (union : M.IsUnionOf U A)
    (read : ∀ X, M.mem X A ↔ ∃ (i r : M.Domain) (v : Fin 4 → M.Domain),
      M.PairMember I i r g ∧ Rt_tuple_d v r ∧ v 1 = X)
    (unionₐ : M.IsUnionOf a B)
    (readₐ : ∀ X, M.mem X B ↔ ∃ (i r : M.Domain) (v : Fin 4 → M.Domain),
      M.PairMember I i r g ∧ Rt_tuple_d v r ∧ v 2 = X)
    {i r D : M.Domain} {v : Fin 4 → M.Domain}
    (hr : M.PairMember I i r g) (rv : Rt_tuple_d v r) (done : Cs_done_d D (v 1) (v 2)) :
    Cs_done_d D U a := by
  obtain_dep ⟨sub,trace⟩ := run.protect_l I hZF hω union read hr rv
  have into : M.MemberSubset (v 2) a :=
    fun x hx => (unionₐ x).mpr ⟨v 2,(readₐ (v 2)).mpr ⟨i,r,v,hr,rv,rfl⟩,hx⟩
  obtain_dep ⟨b,hD,hX,ha,bound,t,ht,hit⟩ := done
  exact_pack ⟨b,hD,sub b hX,into b ha,fun z hz x hx => into x (bound z hz x hx),t,ht,
    fun x hx => sub x (hit.1 x hx),hit.2.1,
    fun z hz x hx hxU => hit.2.2 z hz x hx ((trace x (bound z hz x hx)).mp hxU)⟩

end YesMetaZFC.SetTheory.Stationary
