import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullDerivation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Uniqueness

/-! # 在生成界内给规范壳的项编号

用 κ² 到 κ 的单射组合项。十三个非零运算号沿用 Jensen 构造码，
零号执行一次规范 Skolem 选择，默认值与程序码共用第一个输入槽。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ A X L p Q h : M.Domain}

/-- 只要求编号函数是单射，不要求它枚举 κ。 -/
structure Ra_pairing_d (k : M.Models KP) (κ Q h : M.Domain) : Prop where
  square : M.IsCartesianProduct (kp_pair_l k) Q κ κ
  inj : M.IsSetInjectionFromTo (kp_pair_l k) h Q κ

set_predicate Ra_label_d / ra_label_m (Q h i j t) in M :=
  ⟪∃ p ∈ Q, kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(p,t,h)⟫

theoremₛ ra_label_delta_l {n} (Q h i j t : Term n) : (ra_label_m Q h i j t).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

set_predicate Ra_pack_d / ra_pack_m (κ Q h t i j l a) in M :=
  ⟪∃ b ∈ κ, ∃ d ∈ κ, Ra_label_d(Q,h,t,i,b) ∧ Ra_label_d(Q,h,j,l,d) ∧ Ra_label_d(Q,h,b,d,a)⟫

theoremₛ ra_pack_delta_l {n} (κ Q h t i j l a : Term n) : (ra_pack_m κ Q h t i j l a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ra_label_delta_l ..) (.conj (ra_label_delta_l ..) (ra_label_delta_l ..))))

variable (k : M.Models KP) in
set_predicate Ra_instr_d / ra_instr_m (A X L t x y z v) in M using k, k.1 :=
  ⟪(num0_sat_l[0] (t) ∧ ∃ u ∈ X, ∃ a ∈ X, kpair0_sat_l(x,u,a) ∧ Ra_sw_val0_d(A,X,L,u,a,y,z,v)) ∨
    (⋁ˡ r ∈ rd_menu_l, num0_sat_l[pc_tag_l r] (t) ∧ rd_graph_sat_l[r] (x,y,z,v))⟫

theoremₛ ra_instr_delta_l {n} (A X L t x y z v : Term n) : (ra_instr_m A X L t x y z v).IsDelta0 :=
  .disj (.conj (num0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ra_sw_val0_delta_l ..)))))
    (rd_any_delta_l _ _ (fun _r => .conj (num0_delta_l ..) (rd_graph_delta_l ..)))

variable {k : M.Models KP} {i j l t a x y z v : M.Domain}

theoremₛ Ra_pairing_d.label_l (s : Ra_pairing_d k κ Q h) (ik : M.mem i κ) (jk : M.mem j κ) :
    ∃ a, M.mem a κ ∧ Ra_label_d Q h i j a := by
  obtain_dep ⟨p, pair⟩ := (kp_pair_l k).total i j
  have pq := (s.square p).mpr ⟨i, ik, j, jk, pair⟩
  obtain_dep ⟨u, uk, pu⟩ := s.inj.1.2.2 p pq
  exact ⟨u, uk, p, pq, pair, pu⟩

theoremₛ Ra_pairing_d.pack_l (s)
    (tk : M.mem t κ) (ik jk) (lk : M.mem l κ) :
    ∃ a, M.mem a κ ∧ Ra_pack_d κ Q h t i j l a := by
  obtain_dep ⟨b, bk, ti⟩ := s.label_l tk ik
  obtain_dep ⟨d, dk, jl⟩ := s.label_l jk lk
  obtain_dep ⟨a, ak, bd⟩ := s.label_l bk dk
  exact ⟨a, ak, b, bk, d, dk, ti, jl, bd⟩

theoremₛ Ra_pairing_d.label_inj_l {i' j'} (s)
    (u : Ra_label_d Q h i j a) (v : Ra_label_d Q h i' j' a) : i = i' ∧ j = j' := by
  obtain_dep ⟨p, _, px, pa⟩ := u
  obtain_dep ⟨q, _, qx, qa⟩ := v
  obtain rfl := s.inj.2 p q a pa qa
  exact kpair_injective_l M px qx

theoremₛ Ra_pairing_d.pack_inj_l {t' i' j' l'} (s)
    (u : Ra_pack_d κ Q h t i j l a) (v : Ra_pack_d κ Q h t' i' j' l' a) :
    t = t' ∧ i = i' ∧ j = j' ∧ l = l' := by
  obtain_dep ⟨_, _, _, _, ti, jl, bd⟩ := u
  obtain_dep ⟨_, _, _, _, ti', jl', bd'⟩ := v
  obtain ⟨rfl, rfl⟩ := s.label_inj_l bd bd'
  obtain ⟨rfl, rfl⟩ := s.label_inj_l ti ti'
  exact ⟨rfl, rfl, s.label_inj_l jl jl'⟩

theoremₛ Ra_instr_d.unique_l {w} (ord : M.IsSetCodedWellOrder (kp_pair_l k) L X)
    (a : Ra_instr_d k A X L t x y z v) (b : Ra_instr_d k A X L t x y z w) : v = w := by
  rcases a with ⟨n, u, _, q, _, pack, val⟩ | ⟨r, _, n, val⟩ <;>
    rcases b with ⟨m, u', _, q', _, pack', val'⟩ | ⟨s, _, m, val'⟩
  · obtain ⟨rfl, rfl⟩ := kpair_injective_l M pack pack'
    exact ((ra_sw_val0_iff_l k).mp val).unique_l ((ra_sw_val0_iff_l k).mp val') ord
  · exact (Nat.ne_of_gt (pc_tag_pos_l s) (num_injective_l k m n)).elim
  · exact (Nat.ne_of_gt (pc_tag_pos_l r) (num_injective_l k n m)).elim
  · obtain rfl := pc_tag_inj_l (num_injective_l k n m)
    exact rd_fun_unique_l k.1 val val'

end YesMetaZFC.SetTheory.InnerModel
