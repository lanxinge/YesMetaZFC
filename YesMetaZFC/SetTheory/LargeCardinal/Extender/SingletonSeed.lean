import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorGap
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate

/-! # 长度一的扩张子支撑

一元函数 g 在坐标 d 的值，改用有限支撑库中的实际函数空间读取。
在低层内构造 s ↦ g(s(0))，把所有常值列上的求值方程同时送往目标。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}

private set_predicate Eg_coordinate_d / eg_coordinate_m (d z g y q) in M :=
  ⟪∃ t ∈ d, rd_entry0_sat_l(z,t,q) ∧ rd_entry0_sat_l(t,y,g)⟫

private set_predicate Eg_constants_d / eg_constants_m (d n D g F) in M :=
  ⟪∀ t ∈ d, ∃ q ∈ D, Fn0_d(n,d,q) ∧ (∀ i ∈ n, rd_entry0_sat_l(i,t,q)) ∧
    ∀ y ∈ d, rd_entry0_sat_l(t,y,g) → rd_entry0_sat_l(q,y,F)⟫

private theoremₛ eg_constants_delta_l {m} (d n D g F : Term m) : (eg_constants_m d n D g F).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.conj (.forallMem _ (rd_entry0_delta_l ..))
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

include Z in
private theoremₛ eg_constants_l (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lv : Ja_value_d A a V)
    (dv : M.mem d V) (gv : M.mem g V) (fn : Fn0_d d d g) (nw : M.mem n ω) (zn : M.mem z n) :
    ∃ D F, M.mem D V ∧ M.mem F V ∧ Ep_space_d d n D ∧ Fn0_d D d F ∧ Eg_constants_d d n D g F := by
  obtain_dep ⟨D,dx,space⟩ := ja_finite_space_l Z hw oa lv dv nw
  have dspace : Ep_space_d d n D := fun q => (space q).trans ⟨fn0_of_function_l k,fn0_function_l k⟩
  have zw := (hw.isOrdinal k).transitive n nw z zn
  have zv := ja_natural_mem_l Z lv gv (by
    obtain_dep ⟨ω',hω,read⟩ := KPi.exists_omega_l K
    exact (read z).mp ((hω.eq_l Z.1 hw).symm ▸ zw))
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ eg_coordinate_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let e : Env M 3 := ⟨fun i => [d,z,g].get i,fun _ => V⟩
  have sat y q : φ.toBinarySchema.denote e y q ↔ Eg_coordinate_d d z g y q := readₛ eg_coordinate_sat_l Z.1 ..
  obtain_dep ⟨F,fx,hf,read⟩ := ja_uniform_l Z oa lv dx dv φ e
    (Fin.cases dv (Fin.cases zv (Fin.cases gv (fun i => i.elim0)))) (by
      intro q qd
      obtain_dep ⟨t,td,zt⟩ := ((dspace q).mp qd).2.1 z zn
      obtain_dep ⟨y,yd,ty⟩ := fn.2.1 t td
      exact ⟨y,yd,(sat y q).mpr ⟨t,td,zt,ty⟩⟩)
  refine ⟨D,F,dx,fx,dspace,hf,fun t td => ?_⟩
  obtainₛ q,hq,code := ⟪n ↦ t ∈ d⟫ using I via td
  have qd := (space q).mpr hq
  have same i (hi : M.mem i n) := (code i t).mpr ⟨hi,rfl⟩
  refine ⟨q,qd,fn0_of_function_l k hq,same,fun y _ ty => ?_⟩
  obtain_dep ⟨u,_,qu⟩ := hf.2.1 q qd
  obtain_dep ⟨v,_,zv,vu⟩ := (sat u q).mp (read q u qu)
  obtain rfl := hq.1.2 z t v (same z zn) zv
  exact (fn0_function_l k fn).1.2 t u y vu ty ▸ qu

variable (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include emb crit

theoremₛ Wd_crit_d.tuple_l (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lv : Ja_value_d A a V)
    (sub : M.MemberSubset V X) (dv : M.mem d V) (dg : M.mem d γ) (gv : M.mem g V)
    (fn : Fn0_d d d g) (gg : Rd_entry_d g g' j) (value : Rd_entry_d d γ g') :
    ∃ n q F, Num_d 1 n ∧ M.mem n ω ∧ Co_inj0_d n γ q ∧ (∀ i, M.mem i n → Rd_entry_d i d q) ∧
      M.mem F V ∧ Ep_fun_d d d n F ∧ Ee_value_d j q F γ := by
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  obtain_dep ⟨n,step,nw⟩ := hw.1.2 z zw
  obtain_dep ⟨D,F,dv',fv,space,func,all⟩ := eg_constants_l Z hw oa lv dv gv fn nw step.predecessor_mem
  obtain_dep ⟨D',_,dd'⟩ := emb.inject.1.2.2 D (sub _ dv')
  obtain_dep ⟨F',_,ff'⟩ := emb.inject.1.2.2 F (sub _ fv)
  have nn := crit.fixed n (hw.subset_limitOrdinal k (crit.limit_l Z emb) n nw)
  have dd := crit.image
  have lifted : Eg_constants_d d' n D' g' F' := by
    transferₛ from all via emb.delta using [dd,nn,dd',gg,ff',eg_constants_delta_l] reading eg_constants_sat_l
  have target : Fn0_d d' d' g' := by
    transferₛ from fn via emb.delta using [dd,gg,fn0_delta_l] reading fn0_sat_l
  obtain_dep ⟨q,_,hq,const,read⟩ := lifted d (crit.moves_l Z emb)
  have single i (hi : M.mem i n) : i = z :=
    ((step i).mp hi).elim (fun h => (zero i h).elim) (Z.1.eq_of_same_members i z)
  refine ⟨n,q,F,⟨z,zero,step⟩,nw,⟨?_,fun i hi u hu _ _ _ _ => (single i hi).trans (single u hu).symm⟩,
    const,fv,⟨D,space,func⟩,F',ff',read γ (target.bound_l value).2 value⟩
  apply hq.retarget_l
  intro i x ix
  exact (fn0_function_l k hq).1.2 i d x (const _ (hq.bound_l ix).1) ix ▸ dg

/- 扩张子库用单射列枚举有限支撑。γ 是生成元，即没有严格低于 γ 的支撑表示它。 -/
set_predicate Eg_generator_d / eg_generator_m (ω X j d γ) in M using (Extensional M) :=
  ⟪¬ ∃ n ∈ ω, ∃ q, Co_inj0_d(n,γ,q) ∧ ∃ F ∈ X, Ep_fun_d(d,d,n,F) ∧ Ee_value_d(j,q,F,γ)⟫

/-- 支撑只有一项，代表函数可以同时限制在同一个低层。 -/
theoremₛ Wd_crit_d.no_generators_l {χ} (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (lx : Ja_value_d A a X) (acc : Ra_acceptable_d k A a)
    (db : M.mem d b) (card : Ra_card_d b X) (small : Ra_local_size_d d b X)
    (dg : M.mem d χ) (gb : M.mem χ b) : ¬ Eg_generator_d ω X j d χ := by
  obtain_dep ⟨V,lv,vx,seed⟩ := crit.gap_l Z emb hw oa lx acc db card small
  have sub := ja_value_trans_l K lx V vx
  obtain_dep ⟨g,g',gv,fn,gg,y⟩ := seed χ dg gb
  have dv := ja_value_ordinals_l K card.2.1 lv d db
  obtain_dep ⟨n,q,F,_,nw,inj,_,fv,h,val⟩ := crit.tuple_l Z emb hw card.2.1 lv sub dv dg gv fn gg y
  exact fun gen => gen ⟨n,nw,q,inj,F,sub F fv,h,val⟩

/-- 生成元在自然长度 χ 中无界时，χ 严格超过内部后继。 -/
theoremₛ Wd_crit_d.natural_above_l {χ} (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (lx : Ja_value_d A a X) (acc : Ra_acceptable_d k A a)
    (db : M.mem d b) (card : Ra_card_d b X) (small : Ra_local_size_d d b X)
    (oc : M.IsOrdinal χ) (dc : M.mem d χ)
    (high : ∀ i, M.mem i χ → ∃ γ, M.mem γ χ ∧ M.mem i γ ∧ Eg_generator_d ω X j d γ) :
    M.mem b χ := by
  obtain_dep ⟨γ,gc,dg,gen⟩ := high d dc
  have no := fun gb => crit.no_generators_l Z emb hw oa lx acc db card small dg gb gen
  rcases KP.ordinal_trichotomy_l k card.2.1 oc with eq | lt | gt
  · exact (no (eq.symm ▸ gc)).elim
  · exact lt
  · exact (no (card.2.1.transitive χ gt γ gc)).elim

end YesMetaZFC.SetTheory.LargeCardinal
