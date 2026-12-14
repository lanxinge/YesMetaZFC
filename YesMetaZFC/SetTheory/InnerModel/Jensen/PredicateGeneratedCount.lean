import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermBuild
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration

/-! # 在任一后层中给生成壳编号

先验证可命名部分本身就是一个闭壳，再用后层的有界选择逐点选取一个项号。
单值性保证所选的编号是单射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω κ A X L p Q h T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "TermOf" => Ra_term_d k κ A L p Q h X
variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (kx : M.mem κ X)
include hw lim kx

private theoremₛ ra_term_all_l (pair : Ra_pairing_d k κ Q h)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (px : M.mem p X)
    (seed : ∀ x, M.mem x T → M.mem x κ ∨ x = κ ∨ x = p) (gen : Ra_sw_hull_d k ω A X L T X)
    (x : M.Domain) (xx : M.mem x X) : ∃ i, TermOf i x := by
  obtainₛ S, read := ⟪y ∈ X | ∃ i, Ra_term_d(κ, A, L, p, Q, h, X, i, y)⟫
  have sub : M.MemberSubset S X := fun y ys => ((read y).mp ys).1
  have name y ys := ((read y).mp ys).2
  have wk := hw.subset_limitOrdinal k lim
  have low := tr κ kx
  have start {y} (yx : M.mem y X) (base : M.mem y κ ∨ y = κ ∨ y = p) : M.mem y S :=
    (read y).mpr ⟨yx, ra_term_leaf_l Z hw wk low cl pair tr kx px base⟩
  have nat : M.MemberSubset ω S := fun n nw => start (low _ (wk _ nw)) (.inl (wk _ nw))
  have rud : Rd_closed_d S := by
    intro r u v w us vs ws y val
    obtain_dep ⟨t, tag⟩ := num_exists_l k (pc_tag_l r)
    have yx := cl r u v w (sub _ us) (sub _ vs) (sub _ ws) y val
    exact (read y).mpr ⟨yx, ra_term_node_l Z hw wk low cl pair (wk _ (num_mem_l Z.1 hw tag)) yx
      (name u us) (name v vs) (name w ws) (.inr ⟨r, rd_menu_mem_l r, tag, val⟩)⟩
  apply name x
  apply gen.2.2 S (fun y yt => start (gen.1 y yt) (seed y yt)) _ x xx
  refine ⟨sub, ?_⟩
  intro u us a n F r code i iw b bw s fn y yx val
  have ac := rd_sformula_mem_l Z hw rud nat code.1
  have sc := rd_finite_seq_mem_l Z hw rud us bw fn
  obtain_dep ⟨t, tag⟩ := I.total u a
  have tc := rud .opair u a u us ac us t (rd_opair_value_l Z.1 tag)
  obtain_dep ⟨o, zero⟩ := hw.1.1
  exact (read y).mpr ⟨yx, ra_term_node_l Z hw wk low cl pair (wk o zero.2) yx
    (name t tc) (name i (nat i iw)) (name s sc)
    (.inl ⟨zero.1, u, sub u us, a, sub a ac, tag, (ra_sw_val0_iff_l k).mpr val⟩)⟩

theoremₛ Ra_generated_d.number_l {α B b r} (oa : M.IsOrdinal α)
    (lx : Ja_value_d A α X) (ob : M.IsOrdinal b) (lb : Ja_value_d A b B) (xb : M.mem X B)
    (bound : ∀ i, M.mem i r → M.mem i κ ∨ i = κ) (gen : Ra_generated_d k ω A X r p) :
    ∃ f, M.mem f B ∧ M.IsSetInjectionFromTo I f X κ := by
  obtain_dep ⟨V, a, L, T, cut, o, order, seed, hull⟩ := gen
  have px := hull.1 p ((seed p).mpr (.inr rfl))
  have tx := ja_value_trans_l K lx
  have tb := ja_value_trans_l K lb
  have cl := ja_value_closed_l K ob lb
  have vb := cl.2 X xb V cut
  have lb' := order.mem_l K cl.1 tb vb xb o
  have kb := tb X xb κ kx
  obtain_dep ⟨Q, h, qb, hb, sq, pair⟩ := ja_square_into_l Z hw ob lb lim kb
  have code : Ra_pairing_d k κ Q h := ⟨sq, pair⟩
  have total := ra_term_all_l Z hw lim kx code tx (ja_value_closed_l K oa lx).1 px
    (fun y yt => ((seed y).mp yt).elim (fun h => (bound y h).imp_right Or.inl) (fun he => .inr (.inr he))) hull
  let φ : Delta0BinarySchema 7 := {
    code := closedₛ ra_term_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ ra_term_delta_l .. }
  let ρ : Env M 7 := ⟨fun i => [κ,V,L,p,Q,h,X].get i, fun _ => X⟩
  have sat i y : φ.toBinarySchema.denote ρ i y ↔ Ra_term_d k κ V L p Q h X i y := readₛ ra_term_sat_l k ..
  obtain_dep ⟨f, fb, fn, choose⟩ := ja_uniform_l Z ob lb xb kb φ ρ
    (Fin.cases kb (Fin.cases vb (Fin.cases lb' (Fin.cases (tb X xb p px)
      (Fin.cases qb (Fin.cases hb (Fin.cases xb (fun i => i.elim0)))))))) (by
      intro y yx
      obtain_dep ⟨i, hit⟩ := total y yx
      exact ⟨i, hit.1, (sat i y).mpr hit⟩)
  have wo := (ra_order_coherence_l K o order).2.1
  exact ⟨f, fb, fn0_function_l k fn, fun x y i xi yi =>
    ((sat i x).mp (choose x i xi)).unique_l Z code wo ((sat i y).mp (choose y i yi))⟩

end YesMetaZFC.SetTheory.InnerModel
