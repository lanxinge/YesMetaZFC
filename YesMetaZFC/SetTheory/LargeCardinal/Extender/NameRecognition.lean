import YesMetaZFC.SetTheory.LargeCardinal.Extender.NamePredicate

/-! # 用固定元组辨认活动测试

若低层集合 u 在所有有限 d 元组上给出和 x 相同的成员回答，
把它们在 dⁿ 上的一致性送入目标，便可在任一 n 元支撑处互换。
这允许 u 含有其他对象，无需在两个结构之间比较任意集合的相等性。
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
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

set_predicate Eg_tuple_d / eg_tuple_m (ω d s) in M :=
  ⟪∃ n ∈ ω, Fn0_d(n,d,s)⟫

theoremₛ eg_tuple_delta_l {l} (ω d s : Term l) : (eg_tuple_m ω d s).IsDelta0 :=
  .existsMem _ (fn0_delta_l ..)

private set_predicate Eg_same_d / eg_same_m (D x u) in M :=
  ⟪∀ s ∈ D, s ∈ x ↔ s ∈ u⟫

private theoremₛ eg_same_delta_l {l} (D x u : Term l) : (eg_same_m D x u).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (.mem ..))

variable (emb : Ra_delta_map_d k X Y j)
include emb

theoremₛ Eg_test_d.image_l (ux : Rd_entry_d u y j) : Eg_test_d j a u ↔ M.mem a y :=
  ⟨fun ⟨v,uv,av⟩ => emb.inject.1.1.2 u v y uv ux ▸ av,fun h => ⟨y,ux,h⟩⟩

variable (hw : M.IsOmega ω) (crit : Wd_crit_d I X j d d')
include hw crit

theoremₛ Eg_tuple_d.fixed_l (sx : M.mem s X) (seq : Eg_tuple_d ω d s) (ux : M.mem u X) :
    Eg_test_d j s u ↔ M.mem s u := by
  obtain_dep ⟨n,nw,fn⟩ := seq
  have fix := crit.fixed_seq_l Z emb (hw.subset_limitOrdinal k (crit.limit_l Z emb) n nw) sx fn
  obtain_dep ⟨v,_,uv⟩ := emb.inject.1.2.2 u ux
  have read : M.mem s u ↔ M.mem s v := by
    transferₛ via emb.delta using [fix,uv] reading Formula.satisfies_mem_iff
  exact (Eg_test_d.image_l Z emb uv).trans read.symm

theoremₛ Eg_trace_d.recognize_l (src : Eg_source_d ω d X)
    (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d A b V) (agree : Ra_agree_d d V X)
    (ld : M.MemberSubset L d') (trace : Eg_trace_d ω d L X j F)
    (nw : M.mem n ω) (inj : Co_inj0_d n L a) (xx : M.mem x X) (ar : Eg_arity_d d n x) :
    Eg_hit_d F a x ↔ ∃ u, M.mem u V ∧ Eg_test_d j a u ∧
      ∀ s, M.mem s X → Eg_tuple_d ω d s → (M.mem s x ↔ Eg_test_d j s u) := by
  apply (trace n nw a inj x xx).trans
  constructor
  · rintro ⟨_,hit⟩
    exact ⟨x,ar.low_l Z hw ob lv src.closed agree nw xx,hit,
      fun s sx seq => (seq.fixed_l Z emb hw crit sx xx).symm⟩
  · rintro ⟨u,uv,⟨v,im,av⟩,same⟩
    obtain_dep ⟨D,D',dx,sp,dd,sp'⟩ := src.spaces_l Z hw emb crit.image nw
    obtain_dep ⟨y,_,xy⟩ := emb.inject.1.2.2 x xx
    have eq : Eg_same_d D x u := by
      intro s sd
      have sx := src.transitive D dx s sd
      have seq : Eg_tuple_d ω d s := ⟨n,nw,(sp s).mp sd⟩
      exact (same s sx seq).trans (seq.fixed_l Z emb hw crit sx (agree.sub _ uv))
    have high : Eg_same_d D' y v := by
      transferₛ from eq via emb.delta using [dd,xy,im,eg_same_delta_l] reading eg_same_sat_l
    exact ⟨ar,y,xy,(high a ((sp' a).mpr (inj.1.mono_target_l ld))).mpr av⟩

end YesMetaZFC.SetTheory.LargeCardinal
