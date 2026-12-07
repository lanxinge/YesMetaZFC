import YesMetaZFC.SetTheory.Pmax.Closure.OrdinalRepresentatives
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 实际工作条件内的完整公式码集合 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

private set_predicate Cl_indexed_product_d / cl_indexed_product_m (ω B P f j ν p n) in W using (Extensional W) :=
  ⟪∃ a ∈ ω, ∃ b ∈ B, ∃ c ∈ ν, ∃ q ∈ P, kpair0_sat_l(p,a,b) ∧ rd_entry0_sat_l(b,c,f) ∧
    kpair0_sat_l(q,a,c) ∧ rd_entry0_sat_l(q,n,j)⟫

/-- 用实际配对图把赋值的有序对编号。允许第一坐标集是编号域的子集。 -/
private theorem cl_indexed_product_l (K : W.Models KP) {ω ν B P f j Q : W.Domain}
    (pair : W.IsCartesianProduct (kp_pair_l K) P ν ν) (sub : W.MemberSubset ω ν)
    (index : W.IsSetInjectionFromTo (kp_pair_l K) j P ν)
    (count : W.IsSetInjectionFromTo (kp_pair_l K) f B ν)
    (prod : W.IsCartesianProduct (kp_pair_l K) Q ω B) :
    W.CardinalLessOrEqual (kp_pair_l K) Q ν := by
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ cl_indexed_product_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))) }
  let ρ : Env W 6 := ⟨fun i => [ω,B,P,f,j,ν].get i,fun _ => ω⟩
  have read p n : φ.toBinarySchema.denote ρ p n ↔ Cl_indexed_product_d ω B P f j ν p n :=
    readₛ cl_indexed_product_sat_l K.1 ..
  obtain_dep ⟨h,fn,edge⟩ := co_bounded_graph_l K φ ρ (A := Q) (B := ν) (by
    intro p hp
    obtain_dep ⟨a,aω,b,bB,ab⟩ := (prod p).mp hp
    obtain_dep ⟨c,cω,bc⟩ := count.1.2.2 b bB
    obtain_dep ⟨q,ac⟩ := (kp_pair_l K).total a c
    have qP := (pair q).mpr ⟨a,sub a aω,c,cω,ac⟩
    obtain_dep ⟨n,nν,qn⟩ := index.1.2.2 q qP
    exact ⟨n,nν,(read p n).mpr ⟨a,aω,b,bB,c,cω,q,qP,ab,bc,ac,qn⟩⟩) (by
    intro p _ n m pn pm
    obtain_dep ⟨a,_,b,_,c,_,q,_,ab,bc,ac,qn⟩ := (read p n).mp pn
    obtain_dep ⟨a',_,b',_,c',_,q',_,ab',bc',ac',qm⟩ := (read p m).mp pm
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W ab ab'
    have ec := count.1.1.2 b c c' bc bc'
    subst c'
    have eq := kpair_unique_l W K.1 ac ac'
    subst q'
    exact index.1.1.2 q n m qn qm)
  refine ⟨h,fn0_function_l K fn,?_⟩
  intro p p' n pn p'n
  obtain_dep ⟨a,_,b,_,c,_,q,_,ab,bc,ac,qn⟩ := (read p n).mp ((edge p n).mp pn).2
  obtain_dep ⟨a',_,b',_,c',_,q',_,ab',bc',ac',q'n⟩ := (read p' n).mp ((edge p' n).mp p'n).2
  have eq := index.2 q q' n qn q'n
  subst q'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W ac ac'
  have eb := count.2 b b' c bc bc'
  subst b'
  exact kpair_unique_l W K.1 ab ab'

/-- 赋值图是可编号乘积的子集。κ 幂集足以构造所有内部完整赋值。 -/
theorem cl_indexed_space_l (K : W.Models KP) {ω κ ν X P D j : W.Domain}
    (pair : W.IsCartesianProduct (kp_pair_l K) D ν ν)
    (index : W.IsSetInjectionFromTo (kp_pair_l K) j D ν)
    (count : W.CardinalLessOrEqual (kp_pair_l K) X ν)
    (wν : W.MemberSubset ω ν) (sub : W.MemberSubset ν κ)
    (power : W.IsPowerSetOf P κ) : ∃ E, W.IsFunctionSpace (kp_pair_l K) E ω X := by
  obtain_dep ⟨T,t⟩ := KP.kprod_exists_l K ω X
  obtain_dep ⟨f,fi⟩ := count
  obtain_dep ⟨g,gi⟩ := cl_indexed_product_l K pair wν index fi t
  have inj : W.IsSetInjectionFromTo (kp_pair_l K) g T κ :=
    ⟨fn0_function_l K ((fn0_of_function_l K gi.1).mono_target_l sub),gi.2⟩
  obtain_dep ⟨B,b⟩ := co_power_of_index_l K inj power
  let φ : Delta0UnarySchema 2 := {code := closedₛ fn0_m (.bound 1) (.bound 2) .newest,delta0 := deltaₛ fn0_delta_l ..}
  let ρ : Env W 2 := ⟨Fin.cases ω (fun _ => X),fun _ => X⟩
  obtain_dep ⟨E,hE⟩ := KP.separation_exists_d K φ ρ B
  refine ⟨E,fun f => (hE f).trans ((and_congr_right fun _ => readₛ fn0_sat_l K.1 ..).trans
    ⟨fun h => fn0_function_l K h.2,fun h => ?_⟩)⟩
  have fn := fn0_of_function_l K h
  exact ⟨(b f).mpr (fun p pf => (t p).mpr (fn.1 p pf)),fn⟩

theorem cl_countable_space_l (K : W.Models KP) {ω κ X P D j : W.Domain}
    (pair : W.IsCartesianProduct (kp_pair_l K) D ω ω)
    (index : W.IsSetInjectionFromTo (kp_pair_l K) j D ω)
    (count : W.CardinalLessOrEqual (kp_pair_l K) X ω) (sub : W.MemberSubset ω κ)
    (power : W.IsPowerSetOf P κ) : ∃ E, W.IsFunctionSpace (kp_pair_l K) E ω X :=
  cl_indexed_space_l K pair index count (fun _ h => h) sub power

/-- 实际条件已经拥有全部内部有限公式码。只使用其 κ 幂集与分离。 -/
theorem co_scode_circle_l (Z : M.Models ZF) (K : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a v, M.mem v (e a) ↔ ∃ b, W.mem b a ∧ e b = v)
    {ω κ P : W.Domain} (hw : W.IsOmega ω) (nw : M.IsOmega (e ω))
    (height : W.IsHartogsNumber (kp_pair_l K) κ ω) (power : W.IsPowerSetOf P κ)
    (sep : Sep_schema_d W) : ∃ C, Scode_d (kp_pair_l K) ω C := by
  obtain_dep ⟨B,j,b,ij⟩ := co_ad_nat_index_l Z K sep e ei full hw nw
  have pair := (oc_grid_read_l K.1 (KP.exists_pair K)).mp b
  obtain_dep ⟨Q,q⟩ := KP.kprod_exists_l K ω B
  obtain_dep ⟨D,d⟩ := KP.kprod_exists_l K ω Q
  obtain_dep ⟨f,fi⟩ := cl_indexed_product_l K pair (fun _ h => h) ij ij q
  obtain_dep ⟨g,gi⟩ := cl_indexed_product_l K pair (fun _ h => h) ij fi d
  obtain_dep ⟨r,rf,read⟩ := fn0_identity_l K ω
  have wκ := (height.2 ω (hw.isOrdinal K)).mpr ⟨r,fn0_function_l K rf,fun i j n h k =>
    ((read i n).mp h).2.trans ((read j n).mp k).2.symm⟩
  have inj : W.IsSetInjectionFromTo (kp_pair_l K) g D κ :=
    ⟨fn0_function_l K ((fn0_of_function_l K gi.1).mono_target_l (height.1.transitive ω wκ)),gi.2⟩
  obtain_dep ⟨U,u⟩ := co_power_of_index_l K inj power
  obtain_dep ⟨A,a⟩ := KP.kprod_exists_l K U ω
  exact scode_collect_l (kp_pair_l K) K sep hw pair q d u a

end YesMetaZFC.SetTheory.Pmax
