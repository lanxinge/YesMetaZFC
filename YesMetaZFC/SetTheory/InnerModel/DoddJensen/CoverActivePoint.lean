import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveMinimum

/-! # 将 Q、R 的回答化为一个新点上的有界运算

在新点 z 处计算 w = F(⟨x,z⟩)。Q 检查 w 非空，成功则返回 {x}；
R 检查 w ∈ z，成功则返回 {w}。失败均返回 ∅。该读法只涉及四个集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {θ T V W F G x y v z w : M.Domain} {ret : Bool}

variable (e : Extensional M) (ret : Bool) in
set_predicate Dj_observe_d / dj_observe_m (z x w y) in M using e,ret :=
  ⟪if ret then ((w ∈ z ∧ pair0_sat_l(y,w,w)) ∨ (w ∉ z ∧ num0_sat_l[0] (y)))
    else ((¬ num0_sat_l[0] (w) ∧ pair0_sat_l(y,x,x)) ∨ (num0_sat_l[0] (w) ∧ num0_sat_l[0] (y)))⟫

theoremₛ dj_observe_delta_l {n} (ret : Bool) (z x w y : Term n) : (dj_observe_m ret z x w y).IsDelta0 := by
  cases ret
  · exact .disj (.conj (.neg (num0_delta_l ..)) (pair0_delta_l ..))
      (.conj (num0_delta_l ..) (num0_delta_l ..))
  · exact .disj (.conj (.mem ..) (pair0_delta_l ..)) (.conj (.neg (.mem ..)) (num0_delta_l ..))

theoremₛ Dj_observe_d.unique_l (e : Extensional M) (a : Dj_observe_d ret z x w y)
    (b : Dj_observe_d ret z x w v) : y = v := by
  cases ret <;> simp only [Dj_observe_d, Bool.false_eq_true, ite_true, ite_false] at a b
  all_goals
    rcases a with ⟨p,h⟩ | ⟨p,h⟩ <;> rcases b with ⟨q,g⟩ | ⟨q,g⟩
    · exact e.eq_of_same_members _ _ fun i => (h i).trans (g i).symm
    · contradiction
    · contradiction
    · exact num_unique_l e h g

variable (e : Extensional M) (ret : Bool) in
set_predicate Dj_sample_d / dj_sample_m (W F G x C) in M using e,ret :=
  ⟪∀ z ∈ C, ∀ w y, Ra_section_d(W,F,x,z,w) → rd_entry0_sat_l(x,y,G) → Dj_observe_d(z,x,w,y)⟫

def Dj_sampled_d (ret : Bool) (V W F G : M.Domain) : Prop :=
  ∀ x, M.mem x W → ∃ C, M.mem C V ∧ Dj_sample_d ret W F G x C

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (st : Dj_stage_d θ T V) (wt : M.mem W T) (ft : M.mem F T) (fn : Fn0_d W W F)
include Z st wt ft fn

theoremₛ Ra_qgraph_d.sample_l (tr : M.TransitiveSet W) (h : Ra_qgraph_d θ V W F G) :
    Dj_sampled_d false V W F G := by
  intro x xw
  obtain_dep ⟨b,ob,layer⟩ := st.level
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ra_pos_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ ra_pos_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases F (fun _ => x)),fun _ => x⟩
  have xt := ja_value_trans_l K layer W wt x xw
  have sat i : φ.denote ρ i ↔ Ra_pos_d W F x i := readₛ ra_pos_sat_l Z.1 ..
  obtain_dep ⟨A,at',cut⟩ := ja_separation_l Z ob layer st.index φ ρ (Fin.cases wt (Fin.cases ft (fun _ => xt)))
  have read i := (cut i).trans (and_congr Iff.rfl (sat i))
  have pos : Ra_quant_d θ V W F x ↔ M.mem A V := by
    refine ⟨?_,fun av => ⟨A,av,read⟩⟩
    rintro ⟨B,bv,val⟩
    exact Z.1.eq_of_same_members B A (fun i => (val i).trans (read i).symm) ▸ bv
  by_cases av : M.mem A V
  · refine ⟨A,av,?_⟩
    rintro z za w y ⟨_,_,pair,edge⟩ xy
    have yes := (Ra_pos_d.read_l tr (fn0_function_l k fn) pair edge).mp ((read z).mp za).2
    obtain_dep ⟨i,iw⟩ := yes
    refine .inl ⟨fun empty => empty i iw,fun t => (h.2 x y xy t).trans ?_⟩
    exact ⟨fun p => .inl p.2.1,fun h =>
      let e := h.elim id id
      ⟨e.symm ▸ xw,e,pos.mpr av⟩⟩
  obtain_dep ⟨D,dt,diff⟩ := (ja_value_closed_l K ob layer).1.exists_l k .diff st.index at' st.index
  have dv := (st.ultra.decides A D at' (fun i ia => ((read i).mp ia).1) dt diff).resolve_left av
  refine ⟨D,dv,?_⟩
  rintro z zd w y ⟨_,_,pair,edge⟩ xy
  obtain ⟨zt,za⟩ := (diff z).mp zd
  exact .inr ⟨fun i iw => za ((read z).mpr
    ⟨zt,(Ra_pos_d.read_l tr (fn0_function_l k fn) pair edge).mpr ⟨i,iw⟩⟩),
    fun t ty => av (pos.mp ((h.2 x y xy t).mp ty).2.2)⟩

end YesMetaZFC.SetTheory.InnerModel
