import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Comparison

/-! # 泛型中完整树的树干之并及后继长度的排除 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open InnerModel
variable {I : kpair_convention_l.Interpretation M} {ω J F D B R T P s b : M.Domain}

/-- 补回真前缀后，树干恰为对应锥的最短节点。 -/
theoremₛ Site.stem_iff_l (L : Site I ω J F D) (m : M.mem T D) (c : Lp_close_d M F T P) :
    Lt_at_d M T s ↔ Lp_tree_d I ω J F P s := by
  constructor
  · intro h
    obtain ⟨Q, t, v⟩ := L.complete_l m h
    have eq := sub_eq_l L.ext ((L.close_iff_l m m v c).mp (sub_refl_l _))
      ((L.close_iff_l m m c v).mp (sub_refl_l _))
    exact eq ▸ t
  · intro h
    obtain ⟨V, n, a, v⟩ := L.cone_l h
    have eq := sub_eq_l L.ext ((L.close_iff_l n m v c).mpr (sub_refl_l _))
      ((L.close_iff_l m n c v).mpr (sub_refl_l _))
    exact eq ▸ a

/-- 把树干的逐位标签和新鲜性沿同一张内部同构表送到完整树。 -/
theoremₛ Lv_site_d.stems_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    (all : Lp_family_d I ω J F B) (m : M.mem P B) :
    ∃ C, Lv_fresh_d M B ω ω C P ∧ ∀ Q, M.mem Q B → ∀ i x, Lc_val_d M C Q i x ↔
      ∃ t, Lp_tree_d I ω J F Q t ∧ M.PairMember I i x t := by
  obtain ⟨D, L⟩ := site.cones_l Z
  obtain ⟨H, iso, read⟩ := L.full_iso_read_l all
  obtain ⟨T, u, e⟩ := iso.back P m
  obtain ⟨C, label⟩ := L.branch_table_l
  obtain ⟨Y, y, link⟩ := iso.copy_gap_l L.zf m e (L.branch_fresh_l label u)
  refine ⟨Y, y, ?_⟩
  intro Q q i x
  obtain ⟨V, n, v⟩ := iso.back Q q
  have c := (read V Q n q).mp v
  rw [← link V Q n q v, label]
  constructor
  · rintro ⟨_, _, _, t, a, d⟩
    exact ⟨t, (L.stem_iff_l n c).mp a, d⟩
  · rintro ⟨t, a, d⟩
    have g := (L.stem_iff_l n c).mpr a
    obtain ⟨k, w, f⟩ := (L.seq _).mp (L.node_l n g.1)
    exact ⟨n, L.ord.transitive k w i (f.input_mem_of_pairMember d),
      f.output_mem_of_pairMember d, t, g, d⟩

variable {U : M.Domain → Prop} {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U

/-- 实际泛型商中的见证。函数图每个输入输出对都来自某棵泛型树的树干，
反之每条树干上的输入输出对也都在该图中。 -/
theoremₛ World.stem_union_l (W : World z B R U b e) (Z : M.Models ZFC)
    (site : Lv_site_d I ω J F B R) (all : Lp_family_d I ω J F B) :
    let K := kp_pair_l (ZF.modelsKP W.zf)
    (E).IsOmega (e ω) ∧ ∃ f, (E).IsSetFunctionFromTo K f (e ω) (e ω) ∧
      Fresh_l M E K (Gval_d M B R B U) ω f ∧
      ∀ i x, Entry_d E (e i) (e x) f ↔
        ∃ P, U P ∧ ∃ t, Lp_tree_d I ω J F P t ∧ M.PairMember I i x t := by
  obtain ⟨C, fresh, label⟩ := site.stems_l Z all W.inB
  obtain ⟨f, read⟩ := W.realize_l fresh.1 W.chosen
  have ord := (site.site_l Z).ord
  have cut := (W.cuts_iff_l read ord).mpr ⟨b, W.chosen, sub_refl_l _, fresh⟩
  refine ⟨W.omega_l site.1, f, fn0_function_l (ZF.modelsKP W.zf) read.fn,
    W.fresh_iff_l.mpr ⟨⟨ω, ord, read.fn⟩, cut⟩, ?_⟩
  intro i x
  rw [← read.entry]
  exact ⟨fun ⟨P, g, a⟩ => ⟨P, g, (label P (W.generic.proper _ g).1 i x).mp a⟩,
    fun ⟨P, g, a⟩ => ⟨P, g, (label P (W.generic.proper _ g).1 i x).mpr a⟩⟩

/-- 后继序数上的新鲜性不可能成立。先读出最后一个真前缀，再决定末位即可。
这个论证适用于任意内部包含序，特别排除了 ω+1。 -/
theoremₛ no_fresh_successor_l (z : M.Models ZF) (O : Lv_order_d M B R)
    (G : Generic_d M B R B U) {α δ} (ord : M.IsOrdinal α) (succ : M.SuccessorOf δ α) :
    ¬ InGeneric_l z (O.cond_l z) G δ := by
  obtain ⟨d, h, s⟩ := KP.ordinal_successor_l (ZF.modelsKP z) ord
  have eq := z.1.eq_of_same_members d δ (fun i => (s i).trans (succ i).symm)
  intro fresh
  have domain : M.IsOrdinal δ := eq ▸ h
  obtain ⟨X, C, p, _, _, cut⟩ := (generic_iff_l z O G domain).mp fresh
  obtain ⟨i, m, a⟩ := (cut.limit_l z domain).2.2 α (succ_mem_l succ)
  apply KP.mem_irrefl_d (ZF.modelsKP z) α
  rcases (succ i).mp m with b | b
  · exact ord.transitive i b α a
  · exact z.1.eq_of_same_members i α b ▸ a

end YesMetaZFC.Model.Forcing.Internal.Laver
