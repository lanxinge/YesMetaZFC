import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelTrace

/-! # 新输入上的存在唯一性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g i x y a b A z h u v w B K : M.Domain}
variable {l : M.Domain}

/-- 多值性是正断言。两个值可用不同的低理论作证。 -/
def Rj_many_d (X : M.Domain) (Φ : M.Domain → M.Domain → Prop) (x : M.Domain) : Prop :=
  ∃ y, M.mem y X ∧ ∃ z, M.mem z X ∧ z ≠ y ∧ Φ y x ∧ Φ z x

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {Φ Ψ : M.Domain → M.Domain → Prop}
include Z lang

theoremₛ Rj_def_d.many_l
    (test : Rj_def_d sx sy j g h (l := 2) (fun v => Φ (v 0) (v 1)) (fun v => Ψ (v 0) (v 1))) :
    Rj_def_d sx sy j g h (l := 1) (fun v => Rj_many_d X Φ (v 0)) (fun v => Rj_many_d Y Ψ (v 0)) := by
  have diff : Rj_def_d sx sy j g h (l := 3) (fun v => v 0 ≠ v 1) (fun v => v 0 ≠ v 1) :=
    lang.delta_l Z sx sy (set! (v w _) ⟪¬ (v = w)⟫) (.neg (.atom ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_neg_iff ..).trans (not_congr (Formula.satisfies_extensionalEq_iff_eq Z.1 ..)))
  have left := test.rename_l (fun i => ([1,2] : List (Fin 3)).get i)
  have right := test.rename_l (fun i => ([0,2] : List (Fin 3)).get i)
  exact (diff.and_l Z lang (left.and_l Z lang right)).ex_l.ex_l

/-- 把“有值”的全截面与“有两个不同值”的空截面分别送出。
目标上的唯一性覆盖 b 的每个元素，故也覆盖任一较小输入域。 -/
theoremₛ Rj_trace_d.total_l (hw : M.IsOmega ω) (trace : Rj_trace_d sx sy j g h a b)
    (ab : Rd_entry_d a b j)
    (test : Rj_def_d sx sy j g h (l := 2) (fun v => Rd_entry_d (v 1) (v 0) f)
      (fun v => Ψ (v 0) (v 1))) (fn : Fn0_d a X f) :
    ∀ u, M.mem u b → ∃ y, M.mem y Y ∧ Ψ y u ∧ ∀ z, M.mem z Y → (Ψ z u ↔ z = y) := by
  have all := trace (fun x => ∃ y, M.mem y X ∧ Rd_entry_d x y f)
    (fun u => ∃ y, M.mem y Y ∧ Ψ y u) _ _ ab test.ex_l (fun x xa =>
      ⟨fun _ => fn.2.1 _ xa,fun _ => xa⟩)
  haveₛ⟨o,empty,ow⟩ := hw.1.1
  have ox := lang.cx.naturals_l Z hw (lang.map.inject.1.input_mem_of_pairMember ab) _ ow
  have oo := lang.map.natural_l Z hw lang.tx ow ox
  have none := trace (Rj_many_d X (fun y x => Rd_entry_d x y f)) (Rj_many_d Y Ψ) _ _ oo
    (test.many_l Z lang (Φ := fun y x => Rd_entry_d x y f)) (fun x xa => by
      refine ⟨fun h => (empty _ h).elim,?_⟩
      rintro ⟨y,yx,z,zx,ne,xy,xz⟩
      exact (ne (fn.2.2 x xa z zx y yx xz xy)).elim)
  intro u ub
  haveₛ⟨y,yy,hit⟩ := (all u ub).mp ub
  refine ⟨y,yy,hit,fun z zy => ⟨fun good => ?_,fun eq => eq.symm ▸ hit⟩⟩
  refine Classical.byContradiction fun ne => ?_
  exact empty _ ((none u ub).mpr ⟨y,yy,z,zy,ne,hit,good⟩)

end YesMetaZFC.SetTheory.InnerModel
