import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderAtomic

/-! # 在新坐标上读同一项及同一组参数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {θ ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_frame_d.dichotomy_l {ξ S} (s : Dj_frame_d k κ X δ Y j)
    (xd : M.mem ξ δ) (sx : M.mem S X) {P}
    (read : ∀ i, M.mem i S ↔ M.mem i κ ∧ P i) :
    Dj_at_seed_d j ξ P ∨ Dj_at_seed_d j ξ (fun i => ¬ P i) := by
  obtain_dep ⟨R, _, sr⟩ := s.inject.1.2.2 S sx
  by_cases hit : M.mem ξ R
  · exact .inl ⟨S, R, sr, hit, fun i hi => ((read i).mp hi).2⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .neg (.mem .newest (.bound 1))
    delta0 := deltaₛ .neg (.mem ..) }
  let ρ (a : M.Domain) : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have sat a i : φ.denote (ρ a) i ↔ ¬ M.mem i a := by
    simp only [φ, schema_read, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨A, B, ab, src, dst⟩ := s.separate_l Z s.move φ (ρ S) (ρ R) (fun _ => sr)
  refine .inr ⟨A, B, ab, (dst ξ).mpr ⟨xd, (sat R ξ).mpr hit⟩, ?_⟩
  intro i ia p
  obtain ⟨ik, miss⟩ := (src i).mp ia
  exact (sat S i).mp miss ((read i).mpr ⟨ik, p⟩)

/-- 沿坐标投影预合成的函数通过相等测试。 -/
theoremₛ Dj_ext_d.reindex_eq_l (s : Dj_ext_d k κ X θ δ Y j A G)
    {x y : Dj_term_m G δ} {p} (proj : Dj_proj_d κ j y.pt x.pt p)
    (cp : Cp0_d κ κ A p x.fn y.fn) : x.test y κ j Eq := by
  obtain_dep ⟨q,zq,id⟩ := s.identity_l Z (s.sub _ y.index)
  apply (s.test_l Z (s.sub _ y.index) proj zq (s.equal _ _ x.member y.member)).mpr
  refine (s.principal_l Z (s.sub _ y.index)).mono_l fun i ik a b ia ib => ?_
  have ff := s.functions _ x.member
  obtain_dep ⟨w,_,aw⟩ := ff.2.1 a (proj.1.bound_l ia).2
  have iw := (cp.value_l proj.1 ff ia).mpr aw
  exact ⟨w,w,aw,(fn0_function_l k zq.1).1.2 i i b (id i ik) ib ▸ iw,rfl⟩

namespace Dj_real_d
variable (s : Dj_real_d k κ X θ δ Y j A G T F)
  {n : Nat} {φ ψ : Formula 1 n}
include s

variable {ξ ζ p : M.Domain}

/-- 指标图预合成后的项与原项在坍塌中相等。 -/
theoremₛ reindex_l {f u} (zd : M.mem ζ δ) (xd) (xp : Dj_proj_d κ j ζ ξ p)
    (fg : M.mem f G) (fu : Dj_realize_d F f ξ u) :
    ∃ g, M.mem g G ∧ Cp0_d κ κ A p f g ∧ Dj_realize_d F g ζ u := by
  let x : Dj_term_m G δ := ⟨f, ξ, fg, xd⟩
  obtain_dep ⟨g, gg, comp⟩ := s.reduce_l Z (x := x) s.project xp
  let y : Dj_term_m G δ := ⟨g, ζ, gg, zd⟩
  obtain_dep ⟨v, _, gv⟩ := s.value_l Z y
  have eq := s.reindex_eq_l Z (x := x) (y := y) xp comp
  have same := (s.eq_l Z (x := x) (y := y) fu gv).mpr eq
  exact ⟨g, gg, comp, same.symm ▸ gv⟩

theoremₛ args_l {g : Fin n → M.Domain} {ρ : Env M n} (zd xd xp) (hg : ∀ r, M.mem (g r) G) (rep : ∀ r, Dj_realize_d F (g r) ξ (ρ.bound r)) :
    ∃ f : Fin n → M.Domain, (∀ r, M.mem (f r) G) ∧ (∀ r, Dj_realize_d F (f r) ζ (ρ.bound r)) ∧
      ∀ i l, Rd_entry_d i l p → ∀ r v, Rd_entry_d i v (f r) ↔ Rd_entry_d l v (g r) := by
  obtain_dep ⟨f, prop⟩ := Classical.axiomOfChoice (fun r => s.reindex_l Z zd xd xp (hg r) (rep r))
  exact ⟨f, fun r => (prop r).1, fun r => (prop r).2.2, fun _ _ il r _ =>
    (prop r).2.1.value_l xp.1 (s.functions _ (hg r)) il⟩

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
