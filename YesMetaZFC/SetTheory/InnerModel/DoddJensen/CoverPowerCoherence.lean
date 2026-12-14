import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerRows

/-! # 两层传递超幂在共同的代表函数上相同

对旧值作成员归纳。若新层出现了旧值的一个成员，把其代表截到
旧载体中，就有同一个值的旧代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y V j G p : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
open FilterZF

namespace Dj_rows_d

variable (r : Dj_rows_d k ω κ X V Y j G p)
include r

theoremₛ function_l {f x} (fx : Rd_entry_d f x p) :
    Dj_core_d k ω f ∧ Fn0_d κ X f := (r.space f).mp (r.values.bound_l fx).1

include hw in
theoremₛ restrict_l {W f x A} (ck : Dj_core_d k ω κ) (cw : Dj_core_d k ω W)
    (sub : M.MemberSubset W X) (proper : Proper_d V) (fx)
    (av : M.mem A V) (hit : ∀ i, M.mem i A → ∃ y, M.mem y W ∧ Rd_entry_d i y f) :
    ∃ g, Dj_core_d k ω g ∧ Fn0_d κ W g ∧ Rd_entry_d g x p := by
  obtain_dep ⟨i, ia⟩ := proper A av
  obtain_dep ⟨d, dw, _⟩ := hit i ia
  obtain ⟨cf, fn⟩ := r.function_l Z fx
  obtain_dep ⟨g, cg, gn, copy⟩ := dj_clip_l Z hw ck cw dw cf fn
  obtain_dep ⟨y, _, gy⟩ := r.values.2.1 g ((r.space g).mpr ⟨cg, gn.mono_target_l sub⟩)
  have eq : x = y := (r.equal fx gy).mpr ⟨A, av, fun i ia => by
    obtain_dep ⟨z, zw, iz⟩ := hit i ia
    exact ⟨z, sub z zw, iz, copy i z zw iz⟩⟩
  exact ⟨g, cg, gn, eq.symm ▸ gy⟩

include hw in
theoremₛ coherent_l {T W i H q} (s : Dj_rows_d k ω κ T V W i H q)
    (ck) (cx : Dj_core_d k ω X) (tx : M.TransitiveSet X)
    (ty : M.TransitiveSet Y) (tw : M.TransitiveSet W) (sub : M.MemberSubset X T) (proper) :
    ∀ f x, Rd_entry_d f x p → Rd_entry_d f x q := by
  let ρ : Env M 2 := ⟨Fin.cases p (fun _ => q), fun _ => κ⟩
  let φ : UnarySchema 2 := ⟨closedₛ .forallE (.imp (rd_entry0_m .newest (.bound 1) (.bound 2))
    (rd_entry0_m .newest (.bound 1) (.bound 3)))⟩
  have sat x : φ.denote ρ x ↔ ∀ f, Rd_entry_d f x p → Rd_entry_d f x q := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1]
    rfl
  have higher f (fg : M.mem f G) : M.mem f H :=
    (s.space f).mpr (((r.space f).mp fg).imp_right fun fn => fn.mono_target_l sub)
  suffices all : ∀ x, φ.denote ρ x from fun f x => (sat x).mp (all x) f
  apply ZF.mem_ind_l M Z I φ ρ
  intro x ih
  apply (sat x).mpr
  intro f fx
  have fn := (r.function_l Z fx).2
  obtain_dep ⟨w, ww, fw⟩ := s.values.2.1 f (higher f (r.values.bound_l fx).1)
  have eq : x = w := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zx
      obtain_dep ⟨g, gz⟩ := r.onto z (ty x (r.values.bound_l fx).2 z zx)
      obtain_dep ⟨A, av, edge⟩ := (r.member gz fx).mp zx
      refine (s.member ((sat z).mp (ih z zx) g gz) fw).mpr ⟨A, av, fun i ia => ?_⟩
      obtain_dep ⟨u, ux, v, vx, rest⟩ := edge i ia
      exact ⟨u, sub u ux, v, sub v vx, rest⟩
    · intro zw
      obtain_dep ⟨g, gz⟩ := s.onto z (tw w ww z zw)
      obtain_dep ⟨A, av, edge⟩ := (s.member gz fw).mp zw
      have hit i (ia : M.mem i A) : ∃ u, M.mem u X ∧ Rd_entry_d i u g := by
        obtain_dep ⟨u, _, v, _, iu, iv, uv⟩ := edge i ia
        exact ⟨u, tx v (fn.bound_l iv).2 u uv, iu⟩
      obtain_dep ⟨t, ct, ft, tz⟩ := s.restrict_l Z hw ck cx sub proper gz av hit
      obtain_dep ⟨y, _, ty⟩ := r.values.2.1 t ((r.space t).mpr ⟨ct, ft⟩)
      obtain_dep ⟨B, bv, cmp⟩ := (s.member tz fw).mp zw
      have yx : M.mem y x := by
        refine (r.member ty fx).mpr ⟨B, bv, fun i ib => ?_⟩
        obtain_dep ⟨u, _, v, _, iu, iv, uv⟩ := cmp i ib
        exact ⟨u, (ft.bound_l iu).2, v, (fn.bound_l iv).2, iu, iv, uv⟩
      exact (fn0_function_l k s.values).1.2 t y z ((sat y).mp (ih y yx) t ty) tz ▸ yx
  exact eq.symm ▸ fw

end Dj_rows_d

include hw

/-- 扩大传递源不会改变已有的常值嵌入。 -/
theoremₛ Dj_up_d.coherent_l {T W i} (base : Base_d κ V) (proper : Proper_d V)
    (ck : Dj_core_d k ω κ) (cx : Dj_core_d k ω X) (tx : M.TransitiveSet X)
    (up : Dj_up_d k ω κ X V Y j) (high : Dj_up_d k ω κ T V W i) (sub : M.MemberSubset X T) :
    M.MemberSubset Y W ∧ ∀ x y, Rd_entry_d x y j → Rd_entry_d x y i := by
  obtain_dep ⟨_, _, r⟩ := up.rows_l Z base
  obtain_dep ⟨_, _, s⟩ := high.rows_l Z base
  have agree := r.coherent_l Z hw s ck cx tx up.trans high.trans sub proper
  constructor
  · intro y yy
    obtain_dep ⟨f, fy⟩ := r.onto y yy
    exact (s.values.bound_l (agree f y fy)).2
  · intro x y xy
    obtain_dep ⟨xx, f, val, fy⟩ := (r.constant x y).mp xy
    exact (s.constant x y).mpr ⟨sub x xx, f, val, agree f y fy⟩

/-- 属于常值像的元素有一个逐点取值于原集合的代表。 -/
theoremₛ Dj_rows_d.below_l {T W y} (ck cx tx) (ty : M.TransitiveSet Y) (proper)
    (r : Dj_rows_d k ω κ X V Y j G p) (tw : Rd_entry_d T W j) (yw : M.mem y W) :
    ∃ f, Dj_core_d k ω f ∧ Fn0_d κ T f ∧ Rd_entry_d f y p := by
  obtain_dep ⟨xt, g, const, gw⟩ := (r.constant T W).mp tw
  obtain_dep ⟨f, fy⟩ := r.onto y (ty W (r.values.bound_l gw).2 y yw)
  obtain_dep ⟨A, av, less⟩ := (r.member fy gw).mp yw
  refine r.restrict_l Z hw ck (cx.transitive_l Z xt) (tx T xt) proper fy av ?_
  intro i ia
  obtain_dep ⟨a, _, b, _, fa, gb, ab⟩ := less i ia
  have fn := (r.function_l Z gw).2
  exact ⟨a, (fn0_function_l k fn).1.2 i b T gb (const i (fn.bound_l gb).1) ▸ ab, fa⟩

end YesMetaZFC.SetTheory.InnerModel
