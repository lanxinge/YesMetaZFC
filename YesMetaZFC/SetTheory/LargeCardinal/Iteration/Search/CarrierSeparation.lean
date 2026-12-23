import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecurringSets
import YesMetaZFC.SetTheory.TransitiveClosureImage

/-! # 共同载体的有界回收
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S d f i x a b r δ A V n t h D u α β : M.Domain}
variable {μ E B B' C Q T U W G N T' O : M.Domain}

/-- 在任意晚的节点里可用同一个界 d 见证遗传大小。U 是模型列的传递容器。 -/
set_predicate Itv_recur_d / itv_recur_m (α O δ U x) in M using (Extensional M) :=
  ⟪∃ d ∈ δ, ∀ t ∈ α, ∃ i ∈ α, t ∈ i ∧ ∃ b ∈ U, ∃ W ∈ U, ∃ S ∈ U,
    rd_entry0_sat_l(i,b,O) ∧ kpair0_sat_l(b,W,S) ∧ Ra_hered_d(d,W,x)⟫

theoremₛ itv_recur_delta_l {n} (α O δ U x : Term n) : (itv_recur_m α O δ U x).IsDelta0 :=
  .existsMem _ (.forallMem _ (.existsMem _ (.conj (.mem ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (kpair0_delta_l ..) (.existsMem _ (.conj (Formula.isTransitive_delta0 _)
        (.conj (.mem ..) (.existsMem _ (co_inj0_delta_l ..)))))))))))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (diff : B ≠ B')
    (all : Itp_delta_d R δ) (cof : Itv_unbounded_d ω T O G R δ)
    (common : Itv_common_d ω T O G R δ C)
include branch other diff all cof common

/-- 同一个界可沿指定枝反复实现。逆向只需在任一更高稳定点的首次命中
之后再读一次。右侧不提枝、树箭头、稳定点或生成元。 -/
theoremₛ Itv_common_d.recur_iff_l (tu : M.TransitiveSet U) (ou : M.mem O U) (x : M.Domain) :
    M.mem x C ↔ M.mem x U ∧ Itv_recur_d α O δ U x := by
  rw [common]
  constructor
  · rintro ⟨d,V,sv,small⟩
    haveₛ⟨_,b,_,_,ib,key⟩ := sv.2.1
    have vu := (key.mem_l M tu (rd_entry_transitive_l tu ou ib).2).1
    have xu : M.mem x U := by
      haveₛ⟨D,dv,_,xd,_⟩ := small
      exact tu _ (tu _ vu _ dv) _ xd
    refine ⟨xu,d,sv.1,?_⟩
    intro t ta
    haveₛ⟨i,_,a,W,S,hi,ti,_,_,ia,mw,small'⟩ :=
      sv.recur_l CM tree models sel root lim lx acc branch other diff all small ta
    have au := (rd_entry_transitive_l tu ou ia).2
    haveₛ⟨wu,su⟩ := mw.1.1.mem_l M tu au
    exact ⟨i,branch.subset _ hi,ti,a,au,W,wu,S,su,ia,mw.1.1,small'⟩
  rintro ⟨_,d,dd,h⟩
  haveₛ⟨μ,V,dm,sv⟩ := cof _ dd
  haveₛ⟨r,_,_,first,rc,tag⟩ := sv.2.1
  haveₛ⟨i,ia,ri,b,_,W,_,S,_,bi,key,T',tw,tr,xt,f,fw,inj⟩ := h _ (first.1.index_l Z tree)
  have num := (co_inj0_iff_l k).mp inj
  have big : Ra_hered_d μ W x := ⟨T',tw,tr,xt,f,fw,(co_inj0_iff_l k).mpr
    ⟨num.1.mono_target_l I (sv.2.2.2.1.2.1.transitive _ dm),num.2⟩⟩
  have om := sv.2.2.2.1.2.1
  exact ⟨μ,V,sv,first.1.hered_back_l CM tree models sel root lim lx acc ordered om
    (om.transitive _ sv.2.2.1) (.inl rfl) ri rc tag bi key big⟩

/-- 壳只需含树长、模型列和 δ。整个共同载体由壳内的一次有界分离构造。 -/
theoremₛ Itv_common_d.mem_l (tr : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (an : M.mem α N) (on : M.mem O N) (dn : M.mem δ N) :
    M.mem C N := by
  let D := rt_model_l N ne
  let a : D.Domain := ⟨α,an⟩
  let o : D.Domain := ⟨O,on⟩
  let d : D.Domain := ⟨δ,dn⟩
  let e : D.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  have native := rt_model_kpi_l Z tr ne l
  haveₛ⟨U,tc⟩ := KPi.tc_exists_l native o
  have tu : Tc_d O U.val := tc.image_l native (ZF.models_kpi_l Z) e ei full
  obtainₛ E,read := ⟪x ∈ U | Itv_recur_d(a,o,d,U,x)⟫ via₀ l
  suffices C = E.val from this.symm ▸ E.property
  apply Z.1.eq_of_same_members
  intro x
  rw [common.recur_iff_l CM tree models sel ordered root lim lx acc branch other diff all cof tu.1 tu.2.1]
  have same (u : D.Domain) : Itv_recur_d a o d U u ↔ Itv_recur_d (e a) (e o) (e d) (e U) (e u) := by
    transferₛ via e using [itv_recur_delta_l]
  constructor
  · rintro ⟨xu,h⟩
    exact (read ⟨x,tr _ U.property _ xu⟩).mpr ⟨xu,(same _).mpr h⟩
  intro xe
  haveₛ⟨u,ue,rfl⟩ := (full _ _).mp xe
  exact ⟨((read _).mp ue).1,(same u).mp ((read _).mp ue).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
