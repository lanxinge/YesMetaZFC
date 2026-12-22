import YesMetaZFC.SetTheory.Ord.GapShift
import YesMetaZFC.Tactic.Witness.Let

/-! # 在同一个终点配对两条尾段的编号
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {κ a b f g x y i j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

include Z

/-- 在 λ 的后继上保留末项，和迭代历史的下标约定一致。 -/
theoremₛ ot_gap_pair_l {α u v} (ok : M.IsOrdinal κ) (ab : M.mem a b) (bk : M.mem b κ)
    (sa : M.SuccessorOf α κ) (l : Ot_reindex_d I α a α u) (r : Ot_reindex_d I α b α v)
    (ku : M.PairMember I κ κ u) (kv : M.PairMember I κ κ v) :
    ∃ f, Ot_shift_d I κ a b f ∧
      ∀ n x y, M.mem n κ → M.PairMember I n x u → M.PairMember I n y v → M.PairMember I x y f := by
  have ak := ok.transitive b bk a ab
  have lowL {n x} (nx : M.PairMember I n x u) : M.mem n κ ↔ M.mem x κ := l.order n κ x κ nx ku
  have lowR {n y} (ny : M.PairMember I n y v) : M.mem n κ ↔ M.mem y κ := r.order n κ y κ ny kv
  have early {n x} (nx : M.PairMember I n x u) (xa : M.mem x a) : False := by
    rcases ((l.range x).mp ⟨n, nx⟩).2 with eq | ax
    · exact KP.mem_irrefl_d k x (eq ▸ xa)
    · exact KP.mem_irrefl_d k a ((ok.mem ak).transitive x xa a ax)
  have sub := l.ordinal.transitive κ sa.predecessor_mem
  letₛ f := ⟪x ∈ κ ↦ y ∈ κ | (x ∈ a ∧ x = y) ∨
    (∃ n, ⟨n,x⟩[_] ∈ u ∧ ⟨n,y⟩[_] ∈ v)⟫ using I with fn, read
  case total =>
    intro x xk
    have jump (dx : a = x ∨ M.mem a x) :
        ∃ y, (M.mem x a ∧ x = y) ∨ ∃ n, M.PairMember I n x u ∧ M.PairMember I n y v := by
      obtain_dep ⟨n, nx⟩ := (l.range x).mpr ⟨sub x xk, dx⟩
      obtain_dep ⟨y, _, ny⟩ := r.inject.1.2.2 n (l.inject.1.input_mem_of_pairMember nx)
      exact ⟨y, .inr ⟨n, nx, ny⟩⟩
    rcases ok.compare_eq_l Z.1 xk ak with eq | lt | gt
    · balance [jump]
    · exact ⟨x, .inl ⟨lt, rfl⟩⟩
    · balance [jump]
  case unique =>
    rintro x _ y z (⟨xa, rfl⟩ | ⟨n, nx, ny⟩) (⟨xa', rfl⟩ | ⟨m, mx, mz⟩)
    · rfl
    · exact (early mx xa).elim
    · exact (early nx xa').elim
    · balance [r.inject.1.1.2, l.inject.2]
  case bound =>
    rintro x y xk (⟨_, rfl⟩ | ⟨n, nx, ny⟩)
    · exact xk
    · balance [lowR]
  have edge n x y (nk : M.mem n κ) (nx : M.PairMember I n x u) (ny : M.PairMember I n y v) :=
    (read x y).mpr ⟨(lowL nx).mp nk, .inr ⟨n, nx, ny⟩⟩
  refine ⟨f, ⟨ab, bk, fn, fun x xa => (read x x).mpr ⟨ok.transitive a ak x xa, .inl ⟨xa, rfl⟩⟩,
    ?_, ?_, ?_⟩, edge⟩
  · letₛ z := ⟪∅[M]⟫
    have zk := ok.empty_mem_of_nonempty k ⟨b, bk⟩ hz
    obtain_dep ⟨x, _, zx⟩ := l.inject.1.2.2 z (sub z zk)
    obtain_dep ⟨y, _, zy⟩ := r.inject.1.2.2 z (sub z zk)
    balance [l.root_l, r.root_l]
  · intro i j x y ix jy
    obtain_dep ⟨ik, left⟩ := (read i x).mp ix
    obtain_dep ⟨jk, right⟩ := (read j y).mp jy
    have small {i j y n} (ia : M.mem i a) (nj : M.PairMember I n j u) (ny : M.PairMember I n y v) :
        M.mem i j ∧ M.mem i y := by
      have oj := l.ordinal.mem (l.inject.1.output_mem_of_pairMember nj)
      have oy := r.ordinal.mem (r.inject.1.output_mem_of_pairMember ny)
      have ib := (ok.mem bk).transitive a ab i ia
      exact ⟨((l.range j).mp ⟨n, nj⟩).2.elim (· ▸ ia) (fun aj => oj.transitive a aj i ia),
        ((r.range y).mp ⟨n, ny⟩).2.elim (· ▸ ib) (fun by' => oy.transitive b by' i ib)⟩
    rcases left with ⟨ia, rfl⟩ | ⟨n, ni, nx⟩ <;> rcases right with ⟨ja, rfl⟩ | ⟨m, mj, my⟩
    · rfl
    · balance [iff_of_true]
    · obtain_dep ⟨ji, jx⟩ := small ja ni nx
      exact iff_of_false (fun ij => KP.mem_irrefl_d k j ((ok.mem jk).transitive i ij j ji))
        (fun xj => KP.mem_irrefl_d k j ((ok.mem jk).transitive x xj j jx))
    · balance [l.order, r.order]
  · intro y yk by'
    obtain_dep ⟨n, ny⟩ := (r.range y).mpr ⟨sub _ yk, .inr by'⟩
    obtain_dep ⟨x, _, nx⟩ := l.inject.1.2.2 n (r.inject.1.input_mem_of_pairMember ny)
    balance via []

theoremₛ ot_gap_reindex_l .. (reg : M.IsRegularCardinal I κ) (ab bk sa) :
    ∃ f u v, Ot_shift_d I κ a b f ∧ Ot_reindex_d I α a α u ∧ Ot_reindex_d I α b α v ∧
      M.PairMember I κ κ u ∧ M.PairMember I κ κ v ∧
      ∀ n x y, M.mem n κ → M.PairMember I n x u → M.PairMember I n y v → M.PairMember I x y f := by
  obtain_dep ⟨u, l, ku⟩ := ot_cardinal_tail_l I Z reg (reg.isCardinal.1.transitive b bk a ab) sa
  obtain_dep ⟨v, r, kv⟩ := ot_cardinal_tail_l I Z reg bk sa
  balance via [(fillₛ ot_gap_pair_l via [reg.isCardinal.1])]

theoremₛ Ot_shift_d.fixed_tail_l {t} (reg) (s : Ot_shift_d I κ a b f)
    (bt : M.mem b t) (tt : M.PairMember I t t f) (xk : M.mem x κ) (xt : ¬ M.mem x t) :
    M.PairMember I x x f := by
  have tk := (s.map_l I).input_mem_of_pairMember tt
  have at' := (reg.isCardinal.1.mem tk).transitive b bt a s.1
  letₛ α := ⟪succₛ(κ)⟫
  obtain_dep ⟨g, _, _, r, _⟩ := ot_gap_reindex_l I Z reg at' tk hα
  obtain_dep ⟨h, u, edge⟩ := s.comp_l I Z reg.isCardinal.1 r (.inl rfl) (.inr at') tt
  have eq := u.unique_l I Z reg.isCardinal.1 r
  subst h
  rcases reg.isCardinal.1.compare_eq_l Z.1 xk tk with eq | lt | gt
  · exact eq.symm ▸ tt
  · exact (xt lt).elim
  obtain_dep ⟨z,zx⟩ := r.onto_l I xk gt
  obtain_dep ⟨_, y, zy, yx⟩ := (edge z x).mp zx
  balance [r.map_l]

end YesMetaZFC.SetTheory
