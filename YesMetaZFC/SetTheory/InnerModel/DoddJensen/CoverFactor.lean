import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedMap

/-! # 两个反例壳之间的实际分解图

让后一个壳捕获前一个逆坍塌及其定义域。定义域被逐点固定，因此
逆坍塌的原像就是交换三角形里的中间箭头，且这张图属于后一个壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A N p L f U : M.Domain}
  {Φ Ψ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
  (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (h : Dj_lift_d k ω μ δ ν τ ξ N p L Ψ)

structure Dj_factor_d (l : M.Models KP) (B j N p f : M.Domain) : Prop where
  small : Rd_entry_d B B p
  point : ∀ x, M.mem x B → Rd_entry_d x x p
  graph : Rd_entry_d f j p
  map : M.IsSetInjectionFromTo (kp_pair_l l) f B N
  commute : ∀ {x y z}, Rd_entry_d x y f → Rd_entry_d y z p → Rd_entry_d x z j

attribute [chase_open] Dj_factor_d

namespace Dj_lift_d

include hw g in
theoremₛ factor_reserve_l (inf : M.IsInfiniteCardinal I ω μ) :
    ∃ R, M.CardinalLessOrEqual I R μ ∧ ∀ {ν ξ N p L : M.Domain} {Ψ : List Lr_formula},
      Dj_lift_d k ω μ δ ν τ ξ N p L Ψ → (∀ x, M.mem x R → ∃ y, Rd_entry_d y x p) →
      ∃ f, Dj_factor_d k B j N p f := by
  have m := g.toLr_map_d
  obtain_dep ⟨_, _, _, V, _, _, _, _, e, _⟩ := m.graph
  obtainₛ o, empty := ⟪∅[M]⟫
  obtainₛ P, a := ⟪o ∪ {B}⟫
  obtainₛ Q, b := ⟪P ∪ {V}⟫
  obtainₛ R, c := ⟪Q ∪ {j}⟫
  have om := ZF.exists_inclusionInjection Z I (source := o) (target := μ) (fun i io => (empty i io).elim)
  have sm := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf om a) b
  refine ⟨R, ZF.infinite_insert_l I Z hw inf sm c, ?_⟩
  intro ν ξ N p L Ψ h hit
  have n := h.toLr_map_d
  have keep x hx := hit x ((c x).mpr (.inl hx))
  obtain ⟨bb, fixed⟩ := h.toDj_hull_map_d.fix_small_l C hw m.trans g.size
    (keep B ((b B).mpr (.inl ((a B).mpr (.inr rfl)))))
  obtain_dep ⟨W, wv⟩ := keep V ((b V).mpr (.inr rfl))
  obtain_dep ⟨f, fj⟩ := hit j ((c j).mpr (.inr rfl))
  have inj := (lr_injection_l Z hw n bb wv fj).mpr e.1
  have fn := (fn0_of_function_l k inj.1).mono_target_l (n.trans W (n.src_l wv))
  exact ⟨f, bb, fixed, fj, ⟨fn0_function_l k fn, inj.2⟩, fun xy yz =>
    (n.entry_l Z hw (fixed _ (fn.bound_l xy).1) yz fj).mp xy⟩

end Dj_lift_d

namespace Dj_factor_d
variable (q : Dj_factor_d k B j N p f)
include g h q

theoremₛ at_l {x y z} (xz : Rd_entry_d x z j) (yz : Rd_entry_d y z p) : Rd_entry_d x y f := by
  obtain_dep ⟨w, _, xw⟩ := q.map.1.2.2 x (g.toLr_map_d.src_l xz)
  obtain_dep ⟨u, wu⟩ := h.toLr_map_d.value_l (q.map.1.output_mem_of_pairMember xw)
  have eq := g.toLr_map_d.unique_l (q.commute xw wu) xz
  have wy := h.toLr_map_d.inj_l (eq ▸ wu) yz
  exact wy ▸ xw

include hw in
theoremₛ critical_l :
    M.mem κ ν ∧ Rd_entry_d κ ν f ∧ Rd_entry_d η ξ f ∧ ∀ i, M.mem i κ → Rd_entry_d i i f := by
  have kk := q.point κ (g.toLr_map_d.src_l g.move)
  have kn := (h.toLr_map_d.mem_l Z hw kk h.move).mpr g.upper
  exact ⟨kn, q.at_l C g h g.move h.move, q.at_l C g h g.image h.image,
    fun i ik => q.at_l C g h (g.fixed i ik) (h.fixed i (h.limit.1.transitive κ kn i ik))⟩

theoremₛ core_l {x y} (xa : M.mem x A) (xy : Rd_entry_d x y f) : Dj_core_d k ω y := by
  obtain_dep ⟨z, yz⟩ := h.toLr_map_d.value_l (q.map.1.output_mem_of_pairMember xy)
  exact h.pull _ _ yz (g.target x z xa (q.commute xy yz))

include hw in
theoremₛ filter_l (u : Ed_filter_d I j κ κ U) : Ed_filter_d I f κ κ U := by
  intro x
  refine (u x).trans (and_congr_right fun _ => ?_)
  have kk := q.point κ (g.toLr_map_d.src_l g.move)
  constructor
  · rintro ⟨z, xz, kz⟩
    obtain_dep ⟨y, _, xy⟩ := q.map.1.2.2 x (g.toLr_map_d.src_l xz)
    obtain_dep ⟨w, yw⟩ := h.toLr_map_d.value_l (q.map.1.output_mem_of_pairMember xy)
    exact ⟨y, xy, (h.toLr_map_d.mem_l Z hw kk yw).mpr (g.toLr_map_d.unique_l xz (q.commute xy yw) ▸ kz)⟩
  · rintro ⟨y, xy, ky⟩
    obtain_dep ⟨z, yz⟩ := h.toLr_map_d.value_l (q.map.1.output_mem_of_pairMember xy)
    exact ⟨z, q.commute xy yz, (h.toLr_map_d.mem_l Z hw kk yz).mp ky⟩

end Dj_factor_d

end YesMetaZFC.SetTheory.InnerModel
