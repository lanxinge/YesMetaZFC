import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerMouse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseConstruct

/-! # 临界点以下参数壳的坍塌可由鼠模型构造

取一只真正的生成鼠模型覆盖所有低序数和指定参数，在其中重作原来的小壳。
两个壳之间的逆坍塌图保持谓词，故它们的传递坍塌相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

private theorem dj_subcollapse_l {C A Y V c R d S j H G X U F : M.Domain}
    (sc : Spred_d I c C A R) (sy : Spred_d I d Y V S)
    (m : Spred_s0map_d I c R d S j sc.1 sy.1)
    (gc : M.MemberSubset G C) (im : ∀ y, M.mem y H ↔ ∃ x, M.mem x G ∧ Rd_entry_d x y j)
    (iso : Mc_iso_d H X F) (read : ∀ x, M.mem x U ↔ ∃ y, M.mem y V ∧ Rd_entry_d y x F) :
    ∃ g, Mc_iso_d G X g ∧ ∀ x, M.mem x U ↔ ∃ u, M.mem u A ∧ Rd_entry_d u x g := by
  obtain_dep ⟨r, res⟩ := ZF.exists_restriction Z I j G
  have rf := res.isSetFunctionFromTo m.inject.1 gc
  have rh : Fn0_d G H r := (fn0_of_function_l k rf).retarget_l (by
    intro x y xy
    exact (im y).mpr ⟨x, (res.2 x y).mp xy⟩)
  obtain_dep ⟨g, gf, graph⟩ := ZF.exists_compositionFunction Z I (fn0_function_l k rh) (fn0_function_l k iso.function)
  have rows {x z} (xz : Rd_entry_d x z g) : ∃ y, Rd_entry_d x y j ∧ Rd_entry_d y z F := by
    obtain_dep ⟨_, y, xy, yz⟩ := (graph x z).mp xz
    exact ⟨y, ((res.2 x y).mp xy).2, yz⟩
  have back {y z} (yz : Rd_entry_d y z F) : ∃ x, Rd_entry_d x y j ∧ Rd_entry_d x z g := by
    obtain_dep ⟨x, xg, xy⟩ := (im y).mp (iso.function.bound_l yz).1
    exact ⟨x, xy, (graph x z).mpr ⟨xg, y, (res.2 x y).mpr ⟨xg, xy⟩, yz⟩⟩
  refine ⟨g, ⟨⟨fn0_of_function_l k gf, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro z zx
    obtain_dep ⟨y, yz⟩ := iso.onto z zx
    exact (back yz).imp fun _ h => h.2
  · intro a b x y ax by'
    obtain_dep ⟨u, au, ux⟩ := rows ax
    obtain_dep ⟨v, bv, vy⟩ := rows by'
    exact (m.mem_l k sc sy au bv).trans (iso.member u v x y ux vy)
  · intro a b x ax bx
    obtain_dep ⟨u, au, ux⟩ := rows ax
    obtain_dep ⟨v, bv, vx⟩ := rows bx
    exact m.inject.2 a b v (iso.injective u v x ux vx ▸ au) bv
  · intro x
    refine (read x).trans ⟨?_, ?_⟩
    · rintro ⟨y, yv, yx⟩
      obtain_dep ⟨u, uy, ux⟩ := back yx
      exact ⟨u, (m.pred_l k sc sy uy).mpr yv, ux⟩
    · rintro ⟨u, ua, ux⟩
      obtain_dep ⟨y, uy, yx⟩ := rows ux
      exact ⟨y, (m.pred_l k sc sy uy).mp ua, yx⟩

theorem Dj_iterable_d.hull_collapse_l {ω b Y V γ q β L T H X U F : M.Domain}
    (hw : M.IsOmega ω) (it : Dj_iterable_d k b Y V) (vy : M.MemberSubset V Y)
    (gb : M.mem γ b) (qy : M.mem q Y) (ob : M.IsOrdinal β) (ord : Ra_order_value_d V β Y L)
    (seed : ∀ x, M.mem x T ↔ M.mem x γ ∨ x = q) (hull : Ra_sw_hull_d k ω V Y L T H)
    (tx : M.TransitiveSet X) (iso : Mc_iso_d H X F)
    (read : ∀ x, M.mem x U ↔ ∃ y, M.mem y V ∧ Rd_entry_d y x F) :
    ∃ s, Dj_mouse_code_d k ω s ∧ Dj_mouse_construct_d s X ∧ Dj_mouse_construct_d s U := by
  obtain_dep ⟨a, C, A, j, d, V', S, c, R, mouse, ga, _, sy, sc, m, ⟨p, pq⟩, fix⟩ :=
    it.name_core_l Z hw gb qy
  have eq : V' = V := Z.1.eq_of_same_members _ _ fun y =>
    (ra_cut_iff_l.mp sy.1 y).trans ⟨And.right, fun h => ⟨vy y h, h⟩⟩
  subst V'
  have st := mouse.2.1.stage_l Z
  obtain_dep ⟨α, oa, lc⟩ := st.level
  obtain_dep ⟨δ, od, ly⟩ := (it.stage_l Z).level
  have tr := ja_value_trans_l K lc
  have sub : M.MemberSubset γ C := tr γ (tr a st.index γ ga)
  have pc := m.inject.1.input_mem_of_pairMember pq
  obtain_dep ⟨D, ν, P, G, add, on', order, small⟩ := ra_sw_projectum_hull_l Z oa hw lc sub pc
  have seeds y : M.mem y T ↔ ∃ x, M.mem x D ∧ Rd_entry_d x y j := by
    refine (seed y).trans ⟨?_, ?_⟩
    · rintro (lo | rfl)
      · exact ⟨y, (add y).mpr (.inl lo), fix y (.inl lo)⟩
      · exact ⟨p, (add p).mpr (.inr rfl), pq⟩
    · rintro ⟨x, xd, xy⟩
      rcases (add x).mp xd with lo | rfl
      · exact .inl (m.inject.1.1.2 x x y (fix x (.inl lo)) xy ▸ lo)
      · exact .inr (m.inject.1.1.2 _ y q xy pq)
  obtain_dep ⟨H', big, im⟩ := small.image_l Z hw oa lc od ly on' order ob ord sc.2 sy.2 m seeds
  obtain rfl := hull.unique_l k big
  obtain_dep ⟨g, coll, val⟩ := dj_subcollapse_l Z sc.2 sy.2 (m.s0_l I) small.2.1.1 im iso read
  obtain_dep ⟨s, code⟩ := pc_triple_exists_l k a C A
  obtain_dep ⟨B, tc⟩ := ZF.tc_exists_l I Z s
  have known {x} (xb : M.mem x B) := Relative.la_transitive_l B K tc.1 (Relative.la_seed_l B K) xb
  obtain ⟨_, cb, ab⟩ := rd_triple_mem_l code tc.1 tc.2.1
  have ca := known cb
  have aa := known ab
  have pl := Relative.la_transitive_l B K tc.1 ca pc
  have dl := Relative.la_insert_l Z (Relative.la_ordinal_l B K tc.1 (st.ordinal.mem ga)) pl add
  have gl := Relative.la_sw_hull_l Z tc.1 hw on' aa dl order small
  obtain ⟨xl, gf⟩ := Relative.la_mostowski_l Z tc.1 gl tx coll
  let η : Env M 2 := ⟨Fin.cases g (fun _ => A), fun _ => A⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  have sat x : φ.toUnarySchema.denote η x ↔ ∃ y, M.mem y A ∧ Rd_entry_d y x g := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨W, wl, cut⟩ := Relative.la_separation_l B K tc.1 φ η (Fin.cases gf (fun _ => aa)) xl
  have eq : W = U := Z.1.eq_of_same_members W U fun x => (cut x).trans
    ((and_congr Iff.rfl (sat x)).trans ((and_iff_right_of_imp (fun h => h.elim fun y hy =>
      (coll.function.bound_l hy.2).2)).trans (val x).symm))
  exact ⟨s, ⟨a, C, A, code, mouse⟩, ⟨B, tc, xl⟩, B, tc, eq ▸ wl⟩

end YesMetaZFC.SetTheory.InnerModel
