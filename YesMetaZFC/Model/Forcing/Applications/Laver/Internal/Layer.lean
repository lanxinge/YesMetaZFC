import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Block

/-! # 内部绝对长度层上的并行修剪 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable (I : kpair_convention_l.Interpretation M)

set_predicate Lc_keep_d / lc_keep_m (T Q n) in M using I :=
  ⟪∀ t ∈ T, ∀ m, Formula.satisfies_isDomain_iff(m, t) → m ⊆ n → t ∈ Q⟫

set_predicate Lc_stop_d / lc_stop_m (B C Q n a) in M using I :=
  ⟪∀ t ∈ Q, Formula.satisfies_isDomain_iff(n, t) → Lc_block_d(B, C, Q, t, a)⟫

set_predicate Lc_layer_d[M] / lc_layer_m (B C T t a) in M :=
  ⟪∃ Q ∈ B, Q ⊆ T ∧ Lt_at_d(Q, t) ∧ Lc_block_d(B, C, Q, t, a)⟫

variable {I} {ω J F B 𝒟 C p : M.Domain}
namespace SplitCase
variable (H : SplitCase I ω J F B 𝒟 C p)
include H

/-- 同一层的可比节点相同。 -/
private theorem same_l {u v t n} (uF : M.mem u F) (vF : M.mem v F) (tF : M.mem t F)
    (a : M.IsDomainOf I n u) (b : M.IsDomainOf I n v)
    (h : u ⊑ t) (g : v ⊑ t) : u = v :=
  sub_eq_l H.ext (sub_fn_l (H.node_fn_l uF) (H.node_fn_l tF) a b h g (sub_refl_l _))
    (sub_fn_l (H.node_fn_l vF) (H.node_fn_l tF) b a g h (sub_refl_l _))

/-- 逐层处理绝对长度 n。比树干短时，该层为空，原条件原样保留。 -/
theoremₛ layer_l {T s} (b : M.mem T B) (l : T ⊑ p) (r : Lt_at_d M T s) (n : M.Domain) :
    ∃ Q, M.mem Q B ∧ Q ⊑ T ∧ Lt_at_d M Q s ∧ Lc_keep_d I T Q n ∧
      ∃ a, M.mem a 𝒟 ∧ Lc_stop_d I B C Q n a := by
  have z := H.zf
  letₛ D := ⟪t ∈ T | Formula.satisfies_isDomain_iff(n, t)⟫ using I
  letₛ A := ⟪t, a ∈ (D ∪ 𝒟 as W) | Lc_layer_d(B, C, T, t, a)⟫ using I with hA, rel
  have subD : D ⊑ T := fun t m => ((hD t).mp m).1
  have count := count_subset_l z (A := D) (fun t m => H.node_l b (subD t m)) H.count_l
  obtain ⟨a, ma, all⟩ := bound_l H.zfc H.batches count hW rel (by
    intro t m
    obtain ⟨U, u, x, g⟩ := H.cut_l b (subD t m)
    have d : U ⊑ T := fun v h => ((g v).mp h).1
    obtain ⟨a, ha, Q, q, w, tq, stop⟩ := H.block_l u (sub_trans_l d l) x
    exact ⟨a, ha, Q, q, sub_trans_l w d, tq, stop⟩) (by
    rintro t _ a a' _ _ e ⟨Q, q, w, tq, h⟩
    exact ⟨Q, q, w, tq, block_up_l h e⟩)
  letₛ R := ⟪t, Q ∈ (D ∪ B as Y) | Q ⊆ T ∧ Lt_at_d(Q, t) ∧ Lc_block_d(B, C, Q, t, a)⟫
    using I with hR, graph
  obtain ⟨G, f, edge⟩ := pick_l H.zfc hY graph all
  letₛ Q := ⟪v ∈ T | ∀ t ∈ D, t ⊆ v → ∀ U, ⟨t, U⟩[_] ∈ G → v ∈ U⟫ using I
  have sub : Q ⊑ T := fun t m => ((hQ t).mp m).1
  have base : M.mem s Q := by
    refine (hQ s).mpr ⟨r.1, ?_⟩
    intro t m d U u
    have eq := sub_eq_l H.ext d (r.2 _ (subD _ m))
    exact eq ▸ (edge t U u).2.1.1
  have along {t U} (e : M.PairMember I t U G) : U ⊑ Q := by
    intro v h
    have vT := (edge _ _ e).1 _ h
    have tm := f.input_mem_of_pairMember e
    refine (hQ v).mpr ⟨vT, ?_⟩
    intro i m d V g
    obtain rfl := H.same_l (H.node_l b (subD t tm)) (H.node_l b (subD i m))
      (H.node_l b vT) ((hD t).mp tm).2 ((hD i).mp m).2 ((edge _ _ e).2.1.2 _ h) d
    exact f.1.2 _ _ _ e g ▸ h
  refine ⟨Q, (H.trees Q).mpr ⟨s, base, fun v m => H.node_l b (sub v m),
    fun v m => r.2 v (sub v m), ?_, ?_⟩, sub, ⟨base, fun v m => r.2 v (sub v m)⟩, ?_, a, ma, ?_⟩
  · intro v h u hu su uv
    refine (hQ u).mpr ⟨(H.data_l b r).2.2.2.1 v (sub v h) u hu su uv, ?_⟩
    intro t tm tu U g
    have y := (edge t U g).2.1
    exact (H.data_l (f.output_mem_of_pairMember g) y).2.2.2.1 v
      (((hQ v).mp h).2 t tm (sub_trans_l tu uv) U g) u hu tu uv
  · intro v h A m
    by_cases hit : ∃ t, M.mem t D ∧ t ⊑ v
    · obtain ⟨t, tm, d⟩ := hit
      obtain ⟨U, u, e⟩ := f.2.2 t tm
      obtain ⟨k, w, nk, x, y, c⟩ := H.split_l u (((hQ v).mp h).2 t tm d U e) m
      exact ⟨k, w, nk, x, along e x y, c⟩
    · obtain ⟨k, w, nk, x, y, c⟩ := H.split_l b (sub v h) m
      refine ⟨k, w, nk, x, (hQ x).mpr ⟨y, ?_⟩, c⟩
      intro t tm d U e
      rcases H.step_cases_l c (H.node_l b (subD t tm)) d with tv | eq
      · exact (hit ⟨t, tm, tv⟩).elim
      · exact eq ▸ (edge t U e).2.1.1
  · intro v h i d m
    refine (hQ v).mpr ⟨h, ?_⟩
    intro t tm tv U e
    have vt := sub_fn_l (H.node_fn_l (H.node_l b h)) (H.node_fn_l (H.node_l b h))
      d ((hD t).mp tm).2 (sub_refl_l _) tv m
    exact sub_eq_l H.ext tv vt ▸ (edge t U e).2.1.1
  · intro t h d V m e tv
    have tm := (hD t).mpr ⟨sub t h, d⟩
    obtain ⟨U, _, g⟩ := f.2.2 t tm
    apply (edge t U g).2.2 V m _ tv
    exact fun v hv => ((hQ v).mp (e v hv)).2 t tm (tv.2 v hv) U g

end SplitCase

end YesMetaZFC.Model.Forcing.Internal.Laver
