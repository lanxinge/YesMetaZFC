import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermTrace

/-! # 在原层内拼接项证书

合并三张行表后，在比三个根都高的一行执行指令。只需原层的有限基闭包。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω κ J X p Q h F G n m c x y z v : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Sheet" => Ra_sheet_d κ J p Q h X
local_alias "Line" => Ra_line_d κ J p Q h X
local_alias "TermOf" => Ra_term_d κ J p Q h X
variable (hw : M.IsOmega ω) (wk : M.MemberSubset ω κ) (kx : M.MemberSubset κ X)
  (cl : Rd_closed_d X) (pair : Ra_pairing_d k κ Q h)

include Z cl in
private theoremₛ ra_merge_l (s : Sheet F) (t : Sheet G) :
    ∃ B, Sheet B ∧ M.MemberSubset F B ∧ M.MemberSubset G B := by
  obtain_dep ⟨B, bx, both⟩ := cl.union_l k s.graph t.graph
  have fb : M.MemberSubset F B := fun r hr => (both r).mpr (.inl hr)
  have gb : M.MemberSubset G B := fun r hr => (both r).mpr (.inr hr)
  refine ⟨B, ⟨s.trans, bx, fun r hr => ?_⟩, fb, gb⟩
  rcases (both r).mp hr with rf | rg
  · obtain_dep ⟨a, ax, i, ix, u, ux, tag, na, line⟩ := s.row r rf
    exact ⟨a, ax, i, ix, u, ux, tag, na, line.mono_l fb⟩
  · obtain_dep ⟨a, ax, i, ix, u, ux, tag, na, line⟩ := t.row r rg
    exact ⟨a, ax, i, ix, u, ux, tag, na, line.mono_l gb⟩

include Z hw wk kx cl in
private theoremₛ ra_append_l (s) (hn : KP.N0_d n) (ck : M.mem c κ) (xx : M.mem x X)
    (step : Line F n c x) : TermOf c x := by
  have nx := kx n (wk n (KPi.n0_in_inductive_l K hw.1 hn))
  have cx := kx c ck
  obtain_dep ⟨r, tag⟩ := pc_triple_exists_l k n c x
  have rx := cl .triple n c x nx cx xx r (rd_triple_value_l Z.1 tag)
  obtain_dep ⟨B, bx, put⟩ := rd_insert_closed_l k cl s.graph rx
  have fb : M.MemberSubset F B := fun t ht => (put t).mpr (.inl ht)
  refine ⟨ck, B, bx, n, nx, ⟨s.trans, bx, ?_⟩, r, (put r).mpr (.inr rfl), tag⟩
  intro t ht
  rcases (put t).mp ht with tf | rfl
  · obtain_dep ⟨a, ax, i, ix, u, ux, val, na, line⟩ := s.row t tf
    exact ⟨a, ax, i, ix, u, ux, val, na, line.mono_l fb⟩
  · exact ⟨n, nx, c, cx, x, xx, tag, hn, step.mono_l fb⟩

include hw wk kx cl pair

theoremₛ ra_term_leaf_l (tr : M.TransitiveSet X) (xx : M.mem x X)
    (seed : M.mem x κ ∨ x = κ ∨ x = p) :
    ∃ c, TermOf c x := by
  obtainₛ o, zero := ⟪∅[M]⟫
  have no := KP.n0_empty_l zero
  have ok := wk o (KPi.n0_in_inductive_l K hw.1 no)
  have ox := kx o ok
  have base : Sheet o := ⟨tr, ox, fun r hr => (zero r hr).elim⟩
  rcases seed with xk | extra
  · obtain_dep ⟨i, tag⟩ := num_exists_l k 0
    have ik := wk i (num_mem_l Z.1 hw tag)
    obtain_dep ⟨c, ck, code⟩ := pair.label_l ik xk
    exact ⟨c, ra_append_l Z hw wk kx cl base no ck xx ⟨i, ik, x, xk, code, .inl ⟨tag, rfl⟩⟩⟩
  · obtain_dep ⟨i, tag⟩ := num_exists_l k 1
    have ik := wk i (num_mem_l Z.1 hw tag)
    rcases extra with rfl | rfl
    · obtain_dep ⟨c, ck, code⟩ := pair.label_l ik ok
      exact ⟨c, ra_append_l Z hw wk kx cl base no ck xx
        ⟨i, ik, o, ok, code, .inr (.inl ⟨tag, .inl ⟨zero, rfl⟩⟩)⟩⟩
    · obtain_dep ⟨c, ck, code⟩ := pair.label_l ik ik
      exact ⟨c, ra_append_l Z hw wk kx cl base no ck xx
        ⟨i, ik, i, ik, code, .inr (.inl ⟨tag, .inr ⟨tag, rfl⟩⟩)⟩⟩

theoremₛ ra_term_node_l {q} (qk : M.mem q κ) (vx : M.mem v X)
    (sx : ∃ i, TermOf i x) (sy : ∃ j, TermOf j y) (sz : ∃ l, TermOf l z)
    (op : Ra_instr_d J q x y z v) : ∃ c, TermOf c v := by
  obtain_dep ⟨i, ik, E, _, a, _, left, ax⟩ := sx
  obtain_dep ⟨j, jk, D, _, b, _, mid, by'⟩ := sy
  obtain_dep ⟨l, lk, W, _, d, _, right, dz⟩ := sz
  have xrow := left.at_l ax
  have yrow := mid.at_l by'
  have zrow := right.at_l dz
  obtain_dep ⟨n, hn, limit⟩ := pc_height_bound_l K [a,b,d] (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact xrow.2.2.2.1
    · exact yrow.2.2.2.1
    · exact zrow.2.2.2.1)
  obtain_dep ⟨B, merge, eb, db⟩ := ra_merge_l Z cl left mid
  obtain_dep ⟨G, base, bg, wg⟩ := ra_merge_l Z cl merge right
  obtain_dep ⟨r, rk, pack⟩ := pair.pack_l qk ik jk lk
  obtain_dep ⟨t, tag⟩ := num_exists_l k 2
  have tk := wk t (num_mem_l Z.1 hw tag)
  obtain_dep ⟨c, ck, code⟩ := pair.label_l tk rk
  have read {F h i x} (sub : M.MemberSubset F G) (hi : M.mem h n) (at' : Pc_at_d F h i x) :
      Pc_read_d G n i x := ⟨h, hi, at'.elim fun r hr => ⟨r, sub r hr.1, hr.2⟩⟩
  exact ⟨c, ra_append_l Z hw wk kx cl base hn ck vx ⟨t, tk, r, rk, code, .inr (.inr
    ⟨tag, q, qk, i, ik, j, jk, l, lk, pack, x, xrow.2.2.1, y, yrow.2.2.1, z, zrow.2.2.1,
      read (fun t ht => bg t (eb t ht)) (limit a (by simp)) ax,
      read (fun t ht => bg t (db t ht)) (limit b (by simp)) by',
      read wg (limit d (by simp)) dz, op⟩)⟩⟩

/-- 所有可由项命名的值组成一个 rudimentary 闭集。序数界本身可以在层外。 -/
theoremₛ ra_term_set_l (tr : M.TransitiveSet X) (J p : M.Domain) :
    ∃ S, (∀ y, M.mem y S ↔ M.mem y X ∧ ∃ i, Ra_term_d κ J p Q h X i y) ∧ Rd_closed_d S ∧
      (∀ x, M.mem x S → ∀ y, M.mem y X → Rd_entry_d x y J → M.mem y S) ∧
      ∀ {y}, M.mem y X → (M.mem y κ ∨ y = κ ∨ y = p) → M.mem y S := by
  obtainₛ S, read := ⟪y ∈ X | ∃ i, Ra_term_d(κ, J, p, Q, h, X, i, y)⟫
  have sub : M.MemberSubset S X := fun y ys => ((read y).mp ys).1
  have name y ys := ((read y).mp ys).2
  refine ⟨S,read,?_,?_,fun {y} yx base => (read y).mpr ⟨yx,
    ra_term_leaf_l Z hw wk kx cl pair tr yx base⟩⟩
  · intro r u v w us vs ws y val
    obtain_dep ⟨t, tag⟩ := num_exists_l k (pc_tag_l r)
    have yx := cl r u v w (sub _ us) (sub _ vs) (sub _ ws) y val
    exact (read y).mpr ⟨yx, ra_term_node_l Z hw wk kx cl pair (wk _ (num_mem_l Z.1 hw tag)) yx
      (name u us) (name v vs) (name w ws) (.inr ⟨r, rd_menu_mem_l r, tag, val⟩)⟩
  · intro x xs y yx xy
    obtain_dep ⟨o,zero,ow⟩ := hw.1.1
    have sx := name x xs
    exact (read y).mpr ⟨yx,ra_term_node_l Z hw wk kx cl pair (wk o ow) yx sx sx sx (.inl ⟨zero,xy⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
