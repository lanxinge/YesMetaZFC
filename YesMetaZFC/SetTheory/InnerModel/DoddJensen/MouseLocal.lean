import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseShift

/-! # 较早鼠模型的局部恢复

若 s 在 t 之前，只用 t 在生成界以上第一个极限前的迭代层就能认回 s。
短移位保持临界点以下的序数，同时搬运比较初段及所需的有限参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

namespace Dj_history_d
variable {D X U α L Q G K V i a Y W c R : M.Domain}
    (h : Dj_history_d k D X U α L Q G K V)
include h

theoremₛ iterate_l (s : Dj_at_d Q K V i a Y W c R) : Dj_iterate_d k D X U i a Y W := by
  have hi := (h.index_domain i).mpr ⟨a, s.1⟩
  obtain_dep ⟨β, ob, step⟩ := KP.ordinal_successor_l k (h.diagram.order.ordinal.mem hi)
  have sub : M.MemberSubset β α := fun x hx => ((step x).mp hx).elim
    (h.diagram.order.ordinal.transitive i hi x) (fun eq => Z.1.eq_of_same_members x i eq ▸ hi)
  obtain_dep ⟨l, q, g, b, u, pre⟩ := dj_prefix_exists_l Z β L Q G K V
  exact ⟨β, l, q, g, b, u, c, R, step, (dj_history0_iff_l k).mpr (h.prefix_l ob sub pre),
    (pre.at_iff_l step.predecessor_mem).mpr s⟩

theoremₛ index_bound_l (it : Dj_iterable_d k D X U) (ia : Rd_entry_d i a K) :
    M.MemberSubset i a := by
  let η : Env M 3 := ⟨Fin.cases D (Fin.cases X (fun _ => U)), fun _ => D⟩
  let φ : BinarySchema 3 := ⟨closedₛ dj_index_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  have law : φ.denote η = Dj_index_value_d k D X U := by
    funext t b
    exact propext (show φ.denote η t b ↔ Dj_index_value_d k D X U t b from readₛ dj_index_value_sat_l k ..)
  have hi := (h.index_domain i).mpr ⟨a, ia⟩
  have n := dj_index_normal_l Z it
  have v := (h.index_value_iff_l Z hi).mpr ia
  have oi := h.diagram.order.ordinal.mem hi
  exact (ZF.normalValuesDominateInputs Z η φ (law.symm ▸ n) i oi a (law.symm ▸ v)).elim
    (fun eq => eq ▸ fun _ h => h) ((n.1.2 i a oi v).transitive i)

/-- 在给定的极限界前同时捕获比较初段和该初段的任意一个参数。 -/
theoremₛ capture_l {ω β δ B P q} (hw : M.IsOmega ω)
    (it) (ux : M.MemberSubset U X)
    (lim : M.IsLimitOrdinal δ) (bd : M.mem β δ) (bi : M.mem β i)
    (si : Dj_at_d Q K V i a Y W c R) (init : Dj_initial_d B P Y W) (ab : M.mem a B) (qb : M.mem q B) :
    ∃ j b T N A E f p, M.mem j δ ∧ Dj_iterate_d k D X U j b T N ∧ Dj_initial_d A E T N ∧
      M.mem b A ∧ M.mem p A ∧ Spred_s1_emb_d I A E B P f ∧ Rd_entry_d b a f ∧
      Rd_entry_d p q f ∧ ∀ l, M.mem l β → Rd_entry_d l l f := by
  have hi := (h.index_domain i).mpr ⟨a, si.1⟩
  have hb := h.diagram.order.ordinal.transitive i hi β bi
  obtain_dep ⟨γ, bg⟩ := (h.index_domain β).mp hb
  have le := h.index_bound_l Z it bg
  have sy := (h.stages i a Y W c R si).1
  have wy := (h.trace_model_l Z ux si).2.2.1
  obtain_dep ⟨ν, μ, on', om, nm, lb, ly, cp⟩ := init
  rcases KP.ordinal_trichotomy_l k on' om with rfl | lt | gt
  · obtain rfl := ja_value_unique_l K₀ lb ly
    have same : P = W := Z.1.eq_of_same_members _ _ fun x =>
      ((ra_cut_iff_l.mp cp) x).trans ⟨And.right, fun hx => ⟨wy x hx, hx⟩⟩
    subst P
    obtain_dep ⟨j, jd, _, b, T, N, e, S, f, p, sj, move, pq⟩ :=
      h.compress_l Z hw ux lim bd bg (.inr bi) si qb
    have st := (h.stages j b T N e S sj).1
    have nt := (h.trace_model_l Z ux sj).2.2.1
    obtain_dep ⟨r, hr, l⟩ := st.level
    have self : Dj_initial_d T N T N :=
      ⟨r, r, hr, hr, fun _ h => h, l, l, fun x hx => ⟨nt x hx, hx⟩, fun _ _ hx => hx⟩
    have emb := move.elementary_l Z st sy nt wy
    exact ⟨j, b, T, N, T, N, f, p, jd, h.iterate_l Z sj, self, st.index,
      move.1.1.1.input_mem_of_pairMember pq, emb, move.2.2.1, pq, fun l hl => move.2.2.2.2.2 l (le l hl)⟩
  · have by' := ja_value_mem_l K₀ lt lb ly
    have qy := ja_value_trans_l K₀ ly B by' q qb
    obtain_dep ⟨z, pair⟩ := I.total B q
    have zy := (ja_value_closed_l K₀ om ly).1 .opair B q B by' qy by' z (rd_opair_value_l Z.1 pair)
    obtain_dep ⟨j, jd, _, b, T, N, e, S, f, w, sj, move, wz⟩ :=
      h.compress_l Z hw ux lim bd bg (.inr bi) si zy
    have st := (h.stages j b T N e S sj).1
    have nt := (h.trace_model_l Z ux sj).2.2.1
    obtain_dep ⟨A, E, g, p, init', ba, pa, emb, ga, pq, fix⟩ :=
      move.initial_l Z st sy nt wy ⟨ν, μ, on', om, nm, lb, ly, cp⟩ ab qb pair wz
    exact ⟨j, b, T, N, A, E, g, p, jd, h.iterate_l Z sj, init', ba, pa, emb, ga, pq,
      fun l hl => fix l (le l hl)⟩
  · exact (KP.mem_irrefl_d k μ (nm μ gt)).elim

end Dj_history_d

/-- 只比较共同迭代终点的 Jensen 高度，不比较生成界和有限参数。 -/
def Dj_height_le_d (l : M.Models KP) (ω s t : M.Domain) : Prop :=
  ∃ θ F x y a r p b u q, Dj_mouse_key_d l ω θ F s x ∧ Dj_mouse_key_d l ω θ F t y ∧
    Rd_triple_d x a r p ∧ Rd_triple_d y b u q ∧ M.MemberSubset a b

theoremₛ Dj_mouse_lt_d.height_l {l : M.Models KP} {ω s t : M.Domain}
    (lt : Dj_mouse_lt_d l ω s t) : Dj_height_le_d l ω s t := by
  obtain_dep ⟨θ, F, x, y, _, left, right, cmp⟩ := lt
  obtain_dep ⟨a, ρ, p, u, _⟩ := left.tuple_l
  obtain_dep ⟨b, σ, q, v, ob, _⟩ := right.tuple_l
  exact ⟨θ, F, x, y, a, ρ, p, b, σ, q, left, right, u, v,
    ((dj_tuple_lt_read_l u v).mp cmp).elim (ob.transitive a) (fun h => h.1 ▸ fun _ h => h)⟩

/-- 同高度时也能用短迭代恢复，参数在字典序中的相对位置无关。 -/
theoremₛ Dj_height_le_d.local_l {ω s t D X U γ ρ p δ} (hw : M.IsOmega ω)
    (lt : Dj_height_le_d k ω s t) (sc : Rd_triple_d s D X U) (gen : Dj_gen1_d k ω D X U ρ p)
    (step : M.SuccessorOf ρ γ) (lim : M.IsLimitOrdinal δ) (rd : M.mem ρ δ) :
    ∃ E B W i a Y V C P q, Rd_triple_d t E B W ∧ M.mem i δ ∧
      Dj_iterate_d k E B W i a Y V ∧ Dj_initial_d C P Y V ∧ M.mem a C ∧ M.mem γ a ∧
      M.mem q C ∧ Finite_d I ω q ∧ (∀ x, M.mem x q → M.IsOrdinal x) ∧
      Dj_origin_d k ω a C P ρ q s := by
  obtain_dep ⟨κ, F, _, _, _, _, _, _, _, _, left, right, a, b, uv⟩ := lt
  obtain_dep ⟨_, _, _, code, m, _, u, _, _, su, ku⟩ := left
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l sc code
  obtain_dep ⟨E, B, W, tc, n, _, v, _, _, tv, kv⟩ := right
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l su a
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l tv b
  obtain_dep ⟨ou, _, _, _, α, L, Q, G, K, V, o, f, A, R, c, S, _, suc, hist, zero,
    leg, sk, _, cut, la⟩ := ku
  obtain_dep ⟨ov, _, _, _, β, l, r, g, b, w, _, _, Y, T, d, J, _, _, hist', _, _,
    tk, _, cut', ly⟩ := kv
  have h := (dj_history0_iff_l k).mp hist
  have h' := (dj_history0_iff_l k).mp hist'
  obtain_dep ⟨e, Z', so⟩ := h.root_at_l ⟨κ, suc.predecessor_mem⟩ zero
  obtain_dep ⟨q, _, _, _, _, _, _, rr, pq, fin, ord, _⟩ := h.generator_range_l Z hw leg so sk gen
  have sk₀ := h.trace_model_l Z m.2.2.1 sk
  have so₀ := h.trace_model_l Z m.2.2.1 so
  have st := (h.stages κ κ A R c S sk).1
  have ff := (h.elementary_l Z).arrows o κ f e X U Z' c A R S leg so.2.2.1 sk.2.2.1 so₀.2 sk₀.2
  have dk := h.critical o κ f D κ leg so.1 sk.1
  have orig : Dj_origin_d k ω κ A R ρ q s :=
    ⟨D, X, U, p, f, sc, m.2.1.stage_l Z, m.2.2.1, gen, ⟨e, Z', c, S, so₀.2, sk₀.2, ff⟩,
      dk, pq, fun x hx => h.fixed_l Z leg so.1 ((m.2.1.stage_l Z).ordinal.transitive ρ gen.1 x hx)⟩
  have rk := (h.mem_iff_l leg rr dk).mp gen.1
  have init := dj_initial_of_cut_l Z ou ov uv la ly cut cut'
  obtain_dep ⟨i, a, N, H, C, P, j, p', id, move, sub, ac, _, emb, ak, image, fix⟩ :=
    h'.capture_l Z hw n.2.1 n.2.2.1 lim rd rk tk init st.index (ff.inject.1.output_mem_of_pairMember pq)
  have it := (move.iterable_l Z n.2.1).initial_l Z sub ac
  have pc : M.MemberSubset P C := by
    obtain_dep ⟨_, _, _, _, _, _, _, cp⟩ := sub
    exact fun x hx => (cp.1 x hx).1
  exact ⟨E, B, W, i, a, N, H, C, P, p', tc, id, move, sub, ac, by balance [orig.pull_l]⟩

end YesMetaZFC.SetTheory.InnerModel
