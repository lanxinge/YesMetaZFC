import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRestriction

/-! # 从任意 Σ₁ 比较像恢复生成鼠模型

只要图把临界点与有限参数送到指定位置并固定低序数，像就恰是目标中的
规范壳。这个陈述允许在规范迭代箭头之后再复合一个移位。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- s 的临界点被送到 b，生成参数被送到 q，生成界 ρ 以下逐点固定。 -/
def Dj_origin_d (k : M.Models KP) (ω b Y V ρ q s : M.Domain) : Prop :=
  ∃ a X U p f, Rd_triple_d s a X U ∧ Dj_stage_d a X U ∧ M.MemberSubset U X ∧
    Dj_gen1_d k ω a X U ρ p ∧ Spred_s1_emb_d (kp_pair_l k) X U Y V f ∧
    Rd_entry_d a b f ∧ Rd_entry_d p q f ∧ ∀ i, M.mem i ρ → Rd_entry_d i i f

variable (e : Extensional M) in
/-- 从壳 H 的传递坍塌读回临界点、载体及测度迹。 -/
set_predicate Dj_result_d / dj_result_m (b V H s) in M using e :=
  ⟪∃ a X U F, Rd_triple_d(s,a,X,U) ∧ Formula.satisfies_isTransitive_iff(X) ∧
    Fn0_d(H,X,F) ∧ (∀ y ∈ X, ∃ u, rd_entry0_sat_l(u,y,F)) ∧
    (∀ u v x y, rd_entry0_sat_l(u,x,F) → rd_entry0_sat_l(v,y,F) → (u ∈ v ↔ x ∈ y)) ∧
    rd_entry0_sat_l(b,a,F) ∧ (∀ x, x ∈ U ↔ ∃ y ∈ V, rd_entry0_sat_l(y,x,F))⟫

theorem Dj_result_d.unique_l (K : M.Models KPi) {b V H s t : M.Domain}
    (h : Dj_result_d b V H s) (g : Dj_result_d b V H t) : s = t := by
  obtain_dep ⟨d, X, U, F, sx, tx, f, onto, rel, bd, read⟩ := h
  obtain_dep ⟨e, B, W, G, tb, tr, j, sur, mem, be, read'⟩ := g
  obtain ⟨rfl, rfl⟩ := mc_map_unique_l K (show Mc_map_d H X F from ⟨f, onto, rel⟩)
    (show Mc_map_d H B G from ⟨j, sur, mem⟩) tx tr
  obtain rfl := (fn0_function_l (KPi.models_iff_l.mp K).1 f).1.2 b d e bd be
  have eq := K.1.eq_of_same_members U W fun x => (read x).trans (read' x).symm
  subst W
  balance [rd_fun_unique_l, rd_triple_value_l, K.1]

namespace Dj_origin_d
variable (Z : M.Models ZF) {ω b Y V ρ q s t : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theorem comp_l {d B W g r : M.Domain} (h : Dj_origin_d k ω b Y V ρ q s)
    (gg : Spred_s1_emb_d I Y V B W g) (bd : Rd_entry_d b d g)
    (qr : Rd_entry_d q r g) (fix : ∀ i, M.mem i ρ → Rd_entry_d i i g) :
    Dj_origin_d k ω d B W ρ r s := by
  obtain_dep ⟨a, X, U, p, f, code, st, ux, gen, ⟨c, R, e, S, sx, sy, hf⟩, ab, pq, fixed⟩ := h
  obtain_dep ⟨e', S', l, T, sy', sb, hg⟩ := gg
  obtain ⟨rfl, rfl⟩ := spred_unique_l I Z.1 sy sy'
  obtain_dep ⟨j, hj, read⟩ := spred_s1_comp_l I Z hf hg
  have move {x y z} (xy : Rd_entry_d x y f) (yz : Rd_entry_d y z g) :=
    (read x z).mpr ⟨hf.inject.1.input_mem_of_pairMember xy, y, xy, yz⟩
  exact ⟨a, X, U, p, j, code, st, ux, gen, ⟨c, R, l, T, sx, sb, hj⟩, move ab bd, move pq qr,
    fun i hi => move (fixed i hi) (fix i hi)⟩

theorem collapse_l {β L T H : M.Domain} (hw : M.IsOmega ω) (dst : Dj_stage_d b Y V)
    (h : Dj_origin_d k ω b Y V ρ q s) (ob : M.IsOrdinal β) (order : Ra_order_value_d V β Y L)
    (seed : ∀ i, M.mem i T ↔ M.mem i ρ ∨ i = q) (hull : Ra_sw_hull_d k ω V Y L T H) :
    Dj_result_d b V H s := by
  obtain_dep ⟨a, X, U, p, f, code, st, ux, gen, ⟨c, R, e, S, sx, sy, hf⟩, ab, pq, fix⟩ := h
  obtain_dep ⟨α, oa, lx⟩ := st.level
  obtain_dep ⟨δ, od, ly⟩ := dst.level
  obtain_dep ⟨_, _, _, A, γ, P, D, cut, og, ord, ins, old⟩ := gen
  have same : A = U := Z.1.eq_of_same_members _ _ fun x =>
    ((ra_cut_iff_l.mp cut) x).trans ⟨And.right, fun hx => ⟨ux x hx, hx⟩⟩
  subst A
  have seeds y : M.mem y T ↔ ∃ x, M.mem x D ∧ Rd_entry_d x y f := by
    refine (seed y).trans ⟨?_, ?_⟩
    · rintro (hi | rfl)
      · exact ⟨y, (ins y).mpr (.inl hi), fix y hi⟩
      · exact ⟨p, (ins p).mpr (.inr rfl), pq⟩
    · rintro ⟨x, xd, xy⟩
      rcases (ins x).mp xd with hi | rfl
      · exact .inl (hf.inject.1.1.2 x x y (fix x hi) xy ▸ hi)
      · exact .inr (hf.inject.1.1.2 _ y _ xy pq)
  obtain_dep ⟨H', hh, image⟩ := old.image_l Z hw oa lx od ly og ord ob order sx sy hf seeds
  obtain rfl := hull.unique_l k hh
  have g := hf.s0_l I
  obtain_dep ⟨C, F, range, iso, inv⟩ := g.range_collapse_l Z sx sy
  have eq : C = H := Z.1.eq_of_same_members _ _ fun y => (range y).trans
    ((exists_congr fun _ => ⟨fun h => ⟨hf.inject.1.input_mem_of_pairMember h, h⟩, And.right⟩).trans (image y).symm)
  subst C
  refine ⟨a, X, U, F, code, ja_value_trans_l K lx, iso.function, iso.onto, iso.member, (inv a b).mpr ab, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain_dep ⟨y, _, xy⟩ := hf.inject.1.2.2 x (ux x hx)
    exact ⟨y, (g.pred_l k sx sy xy).mp hx, (inv x y).mpr xy⟩
  · rintro ⟨y, hy, yx⟩
    exact (g.pred_l k sx sy ((inv x y).mp yx)).mpr hy

theorem unique_l (hw : M.IsOmega ω) (dst : Dj_stage_d b Y V)
    (h : Dj_origin_d k ω b Y V ρ q s) (g : Dj_origin_d k ω b Y V ρ q t) : s = t := by
  have bounds : M.MemberSubset ρ Y ∧ M.mem q Y := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, j⟩, _, pq, fix⟩ := h
    exact ⟨fun i hi => j.inject.1.output_mem_of_pairMember (fix i hi), j.inject.1.output_mem_of_pairMember pq⟩
  obtain_dep ⟨a, oa, ly⟩ := dst.level
  obtain_dep ⟨T, β, L, H, seed, ob, order, hull⟩ := ra_sw_projectum_hull_l Z oa hw ly bounds.1 bounds.2
  exact (h.collapse_l Z hw dst ob order seed hull).unique_l K (g.collapse_l Z hw dst ob order seed hull)

end Dj_origin_d
end YesMetaZFC.SetTheory.InnerModel
