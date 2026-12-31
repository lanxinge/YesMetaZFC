import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Layer

/-! # 按内部自然数融合所有层 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable (I : kpair_convention_l.Interpretation M)

set_predicate Lc_step_d / lc_step_m (B 𝒟 C n T Q) in M using I :=
  ⟪Q ⊆ T ∧ Lc_keep_d(T, Q, n) ∧ ∃ a ∈ 𝒟, Lc_stop_d(B, C, Q, n, a)⟫

namespace SplitCase
variable {I} {ω J F B 𝒟 C p : M.Domain}
variable (H : SplitCase I ω J F B 𝒟 C p)
include H

private theorem run_l {T s} (b : M.mem T B) (l : T ⊑ p) (r : Lt_at_d M T s) :
    ∃ D, M.IsSetFunctionFromTo I D ω B ∧
      (∀ i P, M.PairMember I i P D → P ⊑ T ∧ Lt_at_d M P s) ∧
      ∀ i j P Q, M.SuccessorOf j i → M.PairMember I i P D → M.PairMember I j Q D →
        Lc_step_d I B 𝒟 C i P Q := by
  have z := H.zf
  letₛ X := ⟪P ∈ B | P ⊆ T ∧ Lt_at_d(P, s)⟫
  let ρ : Env M 3 := (((⟨fun _ => B, fun _ => B⟩ : Env M 1).push 𝒟).push C)
  let φ : UnarySchema 5 := {
    code := closedₛ (lc_step_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat i P Q : φ.denote ((ρ.push i).push P) Q ↔ Lc_step_d I B 𝒟 C i P Q :=
    readₛ lc_step_sat_l I H.ext _ _ _ _ _ _ _
  obtain ⟨D, f, _, g⟩ := ZFC.indexed_choice_l I H.zfc φ ρ H.nat
    ((hX T).mpr ⟨b, sub_refl_l _, r⟩) (by
      intro i P _ m
      obtain ⟨c, e, t⟩ := (hX P).mp m
      obtain ⟨Q, q, u, v, d, h⟩ := H.layer_l c (sub_trans_l e l) t i
      exact ⟨Q, (hX Q).mpr ⟨q, sub_trans_l u e, v⟩, (sat i P Q).mpr ⟨u, d, h⟩⟩)
  have row (i P) (m : M.PairMember I i P D) := (hX P).mp (f.output_mem_of_pairMember m)
  refine ⟨D, ⟨f.1, f.2.1, ?_⟩, fun i P m => (row i P m).2,
    fun i j P Q d x y => (sat i P Q).mp (g i j P Q d x y)⟩
  intro i hi
  obtain ⟨P, _, m⟩ := f.2.2 i hi
  exact ⟨P, (row i P m).1, m⟩

private theorem stable_l {D} (f : M.IsSetFunctionFromTo I D ω B)
    (step : ∀ i j P Q, M.SuccessorOf j i → M.PairMember I i P D → M.PairMember I j Q D →
      Lc_step_d I B 𝒟 C i P Q)
    {n P v} (m : M.PairMember I n P D) (a : M.mem v P) (d : M.IsDomainOf I n v) :
    ∀ i, M.mem i ω → ∀ Y, M.PairMember I i Y D → M.mem v Y := by
  have z := H.zf
  let θ : BinarySchema 0 := {code := closedₛ set! (y x) ⟪y ⊆ x⟫}
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have sat x y : θ.denote ρ x y ↔ y ⊑ x := readₛ Formula.satisfies_subset_iff _ _ _
  have chain := ZF.rel_chain_l I z θ ρ H.nat f
    (fun x y w _ _ _ h g => (sat x w).mpr (sub_trans_l ((sat y w).mp g) ((sat x y).mp h)))
    (fun i j x y e h g => (sat x y).mpr (step i j x y e h g).1)
  have hn := f.input_mem_of_pairMember m
  have earlier (i Y) (e : M.PairMember I i Y D) (h : i ⊑ n) : M.mem v Y := by
    rcases H.ord.compare_eq_l H.ext (f.input_mem_of_pairMember e) hn with eq | lt | gt
    · subst i
      exact f.1.2 _ P Y m e ▸ a
    · exact (sat Y P).mp (chain i n Y P lt e m) _ a
    · exact (KP.mem_irrefl_d H.kp n (h n gt)).elim
  apply H.nat.induction (fun i => ∀ Y, M.PairMember I i Y D → M.mem v Y)
  · letₛ S := ⟪i ∈ ω | ∀ Y, ⟨i, Y⟩[_] ∈ D → v ∈ Y⟫ using I
    exact ⟨S, hS⟩
  · exact fun o ho Y e => earlier o Y e (fun i h => (ho i h).elim)
  · intro i hi ih j ij Y e
    rcases ord_cases_l H.ord hn hi with ni | lt
    · obtain ⟨Z, _, g⟩ := f.2.2 i hi
      exact (step i j Z Y ij g e).2.1 v (ih Z g) n d ni
    · apply earlier j Y e
      intro k hk
      rcases (ij k).mp hk with ki | eq
      · exact (H.ord.mem hn).transitive i lt k ki
      · exact H.ext.eq_of_same_members k i eq ▸ lt

private theorem common_l {D} (f : M.IsSetFunctionFromTo I D ω B)
    (step : ∀ i j P Q, M.SuccessorOf j i → M.PairMember I i P D → M.PairMember I j Q D →
      Lc_step_d I B 𝒟 C i P Q) :
    ∃ a, M.mem a 𝒟 ∧ ∀ n, M.mem n ω → ∃ Q, M.mem Q B ∧
      (∃ j, M.PairMember I j Q D) ∧ Lc_stop_d I B C Q n a := by
  have z := H.zf
  letₛ R := ⟪n, a ∈ (ω ∪ 𝒟 as W) | ∃ Q ∈ B,
    (∃ j, ⟨j, Q⟩[_] ∈ D) ∧ Lc_stop_d(B, C, Q, n, a)⟫ using I with hR, g
  refine bound_l H.zfc H.batches H.count_nat_l hW g ?_ ?_
  · intro n hn
    obtain ⟨j, hj, jw⟩ := H.nat.1.2 n hn
    obtain ⟨P, _, v⟩ := f.2.2 n hn
    obtain ⟨Q, m, w⟩ := f.2.2 j jw
    obtain ⟨a, ma, h⟩ := (step n j P Q hj v w).2.2
    exact ⟨a, ma, Q, m, ⟨j, w⟩, h⟩
  · rintro n _ a b _ _ d ⟨Q, m, h, k⟩
    exact ⟨Q, m, h, fun t y g => block_up_l (k t y g) d⟩

/-- 内部融合定理。每个节点的直接后继在下一绝对长度层后永久保留。
在交树中任意一个加强的树干都落在已处理过的某一内部层上。 -/
theoremₛ fusion_l {T} (b : M.mem T B) (l : T ⊑ p) :
    ∃ Q, M.mem Q B ∧ Q ⊑ T ∧ ∃ a, M.mem a 𝒟 ∧
      ∀ R, M.mem R B → R ⊑ Q → ¬Lc_dec_d M C R a := by
  have z := H.zf
  obtain ⟨s, r⟩ := H.at_l b
  obtain ⟨D, f, all, step⟩ := H.run_l b l r
  obtain ⟨a, ma, stop⟩ := H.common_l f step
  letₛ Q := ⟪v ∈ T | ∀ i P, ⟨i, P⟩[_] ∈ D → v ∈ P⟫ using I
  have sub : Q ⊑ T := fun v m => ((hQ v).mp m).1
  have root := (hQ s).mpr ⟨r.1, fun i P e => (all i P e).2.1⟩
  refine ⟨Q, (H.trees Q).mpr ⟨s, root, fun v m => H.node_l b (sub v m),
    fun v m => r.2 v (sub v m), ?_, ?_⟩, sub, a, ma, ?_⟩
  · intro t m u n su ut
    obtain ⟨x, y⟩ := (hQ t).mp m
    exact (hQ u).mpr ⟨(H.data_l b r).2.2.2.1 t x u n su ut,
      fun i P e => (H.data_l (f.output_mem_of_pairMember e) (all i P e).2).2.2.2.1 t
        (y i P e) u n su ut⟩
  · intro t m A d
    obtain ⟨n, hn, g⟩ := (H.seq t).mp (H.node_l b (sub t m))
    obtain ⟨j, hj, jw⟩ := H.nat.1.2 n hn
    obtain ⟨P, u, e⟩ := f.2.2 j jw
    obtain ⟨k, w, y, v, h, c⟩ := H.split_l u (((hQ t).mp m).2 j P e) d
    obtain ⟨i, _, fv⟩ := (H.seq v).mp (H.node_l u h)
    have si := H.end_len_l g.2.1 fv.2.1 c
    have eq := H.ext.eq_of_same_members i j (fun x => (si x).trans (hj x).symm)
    subst i
    refine ⟨k, w, y, v, (hQ v).mpr ⟨(all j P e).1 v h, ?_⟩, c⟩
    exact fun k R o => H.stable_l f step e h fv.2.1 k (f.input_mem_of_pairMember o) R o
  · intro R h g
    obtain ⟨t, y⟩ := H.at_l h
    obtain ⟨n, hn, u⟩ := (H.seq _).mp (H.node_l h y.1)
    obtain ⟨P, _, ⟨j, e⟩, d⟩ := stop n hn
    have le : R ⊑ P := fun v m => ((hQ v).mp (g v m)).2 j P e
    exact d t (le t y.1) u.2.1 R h le y

end SplitCase

end YesMetaZFC.Model.Forcing.Internal.Laver
