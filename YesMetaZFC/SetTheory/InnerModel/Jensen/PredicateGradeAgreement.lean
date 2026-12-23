import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryRestriction
import YesMetaZFC.SetTheory.FunctionImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 极限处的理论查询与截面比较
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e j i x y a b V n z t h u m Q s T W ρ θ : M.Domain}
variable {K : M.Domain}

variable (e : Extensional M) in
set_predicate Rth_agree_d / rth_agree_m (ω i t T) in M using e :=
  ⟪(∀ z ∈ t, Rth_scope_d(ω,i,z) → z ∈ T) ∧ (∀ z ∈ T, Rth_scope_d(ω,i,z) → z ∈ t)⟫

theoremₛ rth_agree_delta_l {n} (ω i t T : Term n) : (rth_agree_m ω i t T).IsDelta0 :=
  .conj (.forallMem _ (.imp (rth_scope_delta_l ..) (.mem ..)))
    (.forallMem _ (.imp (rth_scope_delta_l ..) (.mem ..)))

theoremₛ rth_agree_l :
    Rth_agree_d ω i t T ↔ ∀ z, Rth_scope_d ω i z → (M.mem z t ↔ M.mem z T) :=
  ⟨fun h z hz => ⟨fun e => h.1 z e hz,fun e => h.2 z e hz⟩,
    fun h => ⟨fun z e hz => (h z hz).mp e,fun z e hz => (h z hz).mpr e⟩⟩

theoremₛ Rth_scope_d.mono_l (k : M.Models KP) (sub : M.MemberSubset i ρ)
    (scope : Rth_scope_d ω i z) : Rth_scope_d ω ρ z := by
  have key₀ := scope
  haveₛ⟨x,_,_,_,u,_,xu,j,_,_,_,s,_,js,_⟩ := key₀
  have read := rth_scope_l (ω := ω) (a := i) k (show Rd_triple_d z x j s from ⟨u,js,xu⟩)
  haveₛ⟨xi,jw,m,mw,fn⟩ := read.mp scope
  exact (rth_scope_l k ⟨u,js,xu⟩).mpr ⟨sub _ xi,jw,m,mw,fn.mono_target_l _ sub⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include Z hw

/-- 一个查询只用内部有限多个低序数。即使模型的自然数不标准，
在极限投射上每个查询也已经落在某个真初段。 -/
theoremₛ Rth_scope_d.bounded_l (lim : M.IsLimitOrdinal ρ)
    (scope : Rth_scope_d ω ρ z) : ∃ i, M.mem i ρ ∧ Rth_scope_d ω i z := by
  have key₀ := scope
  haveₛ⟨x,_,_,_,u,_,xu,j,_,_,_,s,_,js,_⟩ := key₀
  have key : Rd_triple_d z x j s := ⟨u,js,xu⟩
  haveₛ⟨xr,jw,m,mw,fn⟩ := (rth_scope_l k key).mp scope
  haveₛ⟨V,im⟩ := ev_image_l I Z fn (fun _ h => h)
  have fin := im.finite_l I Z hw fn (fun _ h => h) ⟨m,mw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  obtainₛ W,ins := ⟪V ∪ {x}⟫
  have small : M.MemberSubset W ρ := fun y yW =>
    ((ins y).mp yW).elim (im.sub_l I fn y) (fun e => e.symm ▸ xr)
  have un : M.IsUnionOf ρ ρ := fun y => ⟨lim.2.2 y,fun ⟨b,br,yb⟩ => lim.1.transitive b br y yb⟩
  haveₛ⟨i,ir,cap⟩ := ZF.finite_union_bound_l I Z hw lim.1 un lim.2.1 (ZF.finite_insert_l I Z hw fin ins) small
  refine ⟨i,ir,(rth_scope_l k key).mpr ⟨cap _ ((ins x).mpr (.inr rfl)),jw,m,mw,fn.1,fn.2.1,?_⟩⟩
  intro a am
  haveₛ⟨y,_,ay⟩ := fn.2.2 _ am
  exact ⟨y,cap y ((ins y).mpr (.inl ((im y).mpr ⟨a,am,ay⟩))),ay⟩

/-- 比较较小截面时，用已经取出的较大截面代替整张表。 -/
theoremₛ Rth_table_d.agree_l (ot : M.IsOrdinal θ) (sub : M.MemberSubset i ρ)
    (lo : Rth_table_d k ω c X θ n i x Q) (hi : Rth_table_d k ω c X θ n ρ x T)
    (ai : M.MemberSubset a i) : Rth_agree_d ω a t Q ↔ Rth_agree_d ω a t T := by
  rw [rth_agree_l,rth_agree_l]
  apply forall_congr'
  intro z
  exact imp_congr_right fun hz =>
    iff_congr Iff.rfl ((lo.restrict_l Z hw ot sub hi).trans (and_iff_left (hz.mono_l k ai)))

end YesMetaZFC.SetTheory.InnerModel
