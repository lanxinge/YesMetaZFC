import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTerm
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Construction

/-! # 有界项求值的证书与单值性

每行标注推导高度、κ 内的项号和真正的取值。两个证书的行次序和高度可以不同，
只按第一份证书的推导高度归纳即可比较同一个项的结果。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ A X L p Q h F G n m c x y : M.Domain}

variable (k : M.Models KP) in
set_predicate Ra_line_d / ra_line_m (κ A L p Q h X F n c x) in M using k, k.1 :=
  ⟪∃ t ∈ κ, ∃ a ∈ κ, Ra_label_d(Q,h,t,a,c) ∧
    ((num0_sat_l[0] (t) ∧ Formula.satisfies_extensionalEq_iff_eq(x,a)) ∨
     (num0_sat_l[1] (t) ∧ ((num0_sat_l[0] (a) ∧ Formula.satisfies_extensionalEq_iff_eq(x,κ)) ∨
        (num0_sat_l[1] (a) ∧ Formula.satisfies_extensionalEq_iff_eq(x,p)))) ∨
     (num0_sat_l[2] (t) ∧ ∃ q ∈ κ, ∃ i ∈ κ, ∃ j ∈ κ, ∃ l ∈ κ,
      Ra_pack_d(κ,Q,h,q,i,j,l,a) ∧ ∃ u ∈ X, ∃ v ∈ X, ∃ w ∈ X,
        Pc_read_d(F,n,i,u) ∧ Pc_read_d(F,n,j,v) ∧ Pc_read_d(F,n,l,w) ∧ Ra_instr_d(A,X,L,q,u,v,w,x)))⟫

theoremₛ ra_line_delta_l {d} (κ A L p Q h X F n c x : Term d) :
    (ra_line_m κ A L p Q h X F n c x).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.conj (ra_label_delta_l ..)
    (.disj (.conj (num0_delta_l ..) (.atom ..))
      (.disj (.conj (num0_delta_l ..) (.disj (.conj (num0_delta_l ..) (.atom ..))
        (.conj (num0_delta_l ..) (.atom ..)))) (.conj (num0_delta_l ..) ?_)))))
  repeat apply Formula.IsDelta0.existsMem
  refine .conj (ra_pack_delta_l ..) ?_
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (pc_read_delta_l ..) (.conj (pc_read_delta_l ..)
    (.conj (pc_read_delta_l ..) (ra_instr_delta_l ..)))

abbrev Ra_sheet_d (k : M.Models KP) (κ A L p Q h X F : M.Domain) : Prop :=
  Pc_trace_d (Ra_line_d k κ A L p Q h) F X

variable (k : M.Models KP) in
set_predicate Ra_sheet_fields_d / ra_sheet_m (κ A L p Q h X F) in M using k, k.1 satisfies ra_sheet_read_l :=
  ⟪Formula.satisfies_isTransitive_iff(X) ∧ F ∈ X ∧ ∀ r ∈ F, ∃ n ∈ X, ∃ i ∈ X, ∃ x ∈ X,
    rd_triple0_sat_l(r,n,i,x) ∧ KP.n0_sat_l(n) ∧ Ra_line_d(κ,A,L,p,Q,h,X,F,n,i,x)⟫

theoremₛ ra_sheet_delta_l {d} (κ A L p Q h X F : Term d) : (ra_sheet_m κ A L p Q h X F).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) (.forallMem _ (.existsMem _ (.existsMem _
    (.existsMem _ (.conj (rd_triple0_delta_l ..) (.conj (KP.n0_delta_l _) (ra_line_delta_l ..))))))))

theoremₛ ra_sheet_sat_l (k : M.Models KP) {d} (ρ : Env M d) (κ A L p Q h X F : Term d) :
    Formula.satisfies ρ (ra_sheet_m κ A L p Q h X F) ↔
      Ra_sheet_d k (κ.eval ρ) (A.eval ρ) (L.eval ρ) (p.eval ρ) (Q.eval ρ) (h.eval ρ) (X.eval ρ) (F.eval ρ) :=
  (ra_sheet_read_l k ρ ..).trans ⟨fun v => ⟨v.1, v.2.1, v.2.2⟩, fun v => ⟨v.trans, v.graph, v.row⟩⟩

variable (k : M.Models KP) in
set_predicate Ra_term_d / ra_term_m (κ A L p Q h X c x) in M using k, k.1 :=
  ⟪c ∈ κ ∧ ∃ F ∈ X, ∃ n ∈ X, ra_sheet_sat_l(κ,A,L,p,Q,h,X,F) ∧ Pc_at_d(F,n,c,x)⟫

theoremₛ ra_term_delta_l {d} (κ A L p Q h X c x : Term d) : (ra_term_m κ A L p Q h X c x).IsDelta0 :=
  .conj (.mem ..) (.existsMem _ (.existsMem _ (.conj (ra_sheet_delta_l ..) (pc_at_delta_l ..))))

variable {k : M.Models KP}

theoremₛ Ra_line_d.mono_l (r : Ra_line_d k κ A L p Q h X F n c x) (fg : M.MemberSubset F G) :
    Ra_line_d k κ A L p Q h X G n c x := by
  obtain_dep ⟨t, tk, a, ak, tag, val⟩ := r
  refine ⟨t, tk, a, ak, tag, val.imp_right (Or.imp_right ?_)⟩
  rintro ⟨e, q, qk, i, ik, j, jk, l, lk, pack, u, ux, v, vx, w, wx, ru, rv, rw, op⟩
  exact ⟨e, q, qk, i, ik, j, jk, l, lk, pack, u, ux, v, vx, w, wx, ru.mono_l fg, rv.mono_l fg, rw.mono_l fg, op⟩

private set_predicate Ra_sheet_same_d / ra_sheet_same_m (F G n) in M :=
  ⟪∀ c x y m, Pc_at_d(F,n,c,x) → Pc_at_d(G,m,c,y) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

theoremₛ Ra_term_d.unique_l (Z : M.Models ZF) (pair : Ra_pairing_d k κ Q h)
    (ord : M.IsSetCodedWellOrder (kp_pair_l k) L X)
    (s : Ra_term_d k κ A L p Q h X c x) (t : Ra_term_d k κ A L p Q h X c y) : x = y := by
  obtain_dep ⟨_, F, _, n, _, left, nx⟩ := s
  obtain_dep ⟨_, G, _, m, _, right, my⟩ := t
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => G), fun _ => X⟩
  let φ : UnarySchema 2 := {code := closedₛ ra_sheet_same_m (.bound 1) (.bound 2) .newest}
  have sat a : φ.denote ρ a ↔ Ra_sheet_same_d F G a := readₛ ra_sheet_same_sat_l Z.1 ..
  refine (sat n).mp (ZF.mem_ind_l M Z (kp_pair_l k) φ ρ ?_ n) c x y m nx my
  intro b ih
  apply (sat b).mpr
  intro i u v a bu av
  have child {j r s} (jr : Pc_read_d F b j r) (js : Pc_read_d G a j s) : r = s := by
    obtain_dep ⟨l, lb, lr⟩ := jr
    obtain_dep ⟨q, _, qs⟩ := js
    exact (sat l).mp (ih l lb) j r s q lr qs
  obtain_dep ⟨r, _, d, _, tag, law⟩ := (left.at_l bu).2.2.2.2
  obtain_dep ⟨r', _, d', _, tag', law'⟩ := (right.at_l av).2.2.2.2
  obtain ⟨rfl, rfl⟩ := pair.label_inj_l tag tag'
  rcases law with ⟨hn, e⟩ | ⟨hn, e⟩ | ⟨hn, e⟩ <;>
    rcases law' with ⟨hm, f⟩ | ⟨hm, f⟩ | ⟨hm, f⟩ <;>
    try exact e.trans f.symm
  all_goals try exact (by have bad := num_injective_l k hn hm; contradiction)
  · rcases e with ⟨e, ex⟩ | ⟨e, ex⟩ <;> rcases f with ⟨f, fy⟩ | ⟨f, fy⟩
    · exact ex.trans fy.symm
    · exact (Nat.zero_ne_one (num_injective_l k e f)).elim
    · exact (Nat.zero_ne_one (num_injective_l k f e)).elim
    · exact ex.trans fy.symm
  obtain_dep ⟨_, _, _, _, _, _, _, _, code, _, _, _, _, _, _, x₁, y₁, z₁, op⟩ := e
  obtain_dep ⟨_, _, _, _, _, _, _, _, code', _, _, _, _, _, _, x₂, y₂, z₂, op'⟩ := f
  obtain ⟨rfl, rfl, rfl, rfl⟩ := pair.pack_inj_l code code'
  obtain rfl := child x₁ x₂
  obtain rfl := child y₁ y₂
  obtain rfl := child z₁ z₂
  exact op.unique_l ord op'

end YesMetaZFC.SetTheory.InnerModel
