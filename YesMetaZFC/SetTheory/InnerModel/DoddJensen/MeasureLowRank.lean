import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRankTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity
import YesMetaZFC.SetTheory.InnerModel.Jensen.RankTableLocal
import YesMetaZFC.SetTheory.Ord.Code.Parity

/-! # 单测度迭代保留临界点下的完整低部

原层中的秩表沿有界初等图传递，故任一固定序数给出的秩界在两侧一致。
在该秩界以下同时归纳成员资格和逐点固定；反向利用已经构造的成员逆像迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_history_d.low_rank_image_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a A N c R b B W d S f x y r H : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S)
    (xy : Rd_entry_d x y f) (ra : M.mem r a) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) r H) :
    M.mem x H ↔ M.mem y H := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨u, ou, level⟩ := (h.stages i a A N c R si).1.level
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) level
  have fn := h.arrow_function_l ij si sj
  obtain_dep ⟨T, tA, E, eA, g, gA, xT, tab⟩ := ja_rank_local_l Z ou level (fn.input_mem_of_pairMember xy)
  obtain_dep ⟨s, se, xs⟩ := tab.2.2.1.2.1 x xT
  obtain_dep ⟨T', _, tt⟩ := fn.2.2 T tA
  obtain_dep ⟨E', _, ee⟩ := fn.2.2 E eA
  obtain_dep ⟨g', _, gg⟩ := fn.2.2 g gA
  obtain_dep ⟨s', _, ss⟩ := fn.2.2 s (tr E eA s se)
  let env (T E g x s : M.Domain) : Env M 5 :=
    ⟨Fin.cases T (Fin.cases E (Fin.cases g (Fin.cases x (fun _ => s)))), fun _ => g⟩
  let φ : Formula 1 5 := (rk_table_m (.bound 0) (.bound 1) (.bound 2)).conj
    (rd_entry0_m (.bound 3) (.bound 4) (.bound 2))
  have sat T E g x s : Formula.satisfies (env T E g x s) φ ↔ Rk_table_d T E g ∧ Rd_entry_d x s g := by
    simp only [φ, Formula.satisfies_conj_iff, rk_table_sat_l k, rd_entry0_sat_l k.1]; rfl
  have bd : φ.IsDelta0 := .conj (rk_table_delta_l ..) (rd_entry0_delta_l ..)
  have cl : φ.FreeClosed := by simp only [φ, Definitional.Formula.FreeClosed]; exact
    ⟨rk_table_m_freeClosed _ _ _ rfl rfl rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  obtain ⟨tab', ys⟩ := (sat T' E' g' y s').mp ((h.delta_l Z ij si sj bd cl (env T E g x s) (env T' E' g' y s')
    (Fin.cases tt (Fin.cases ee (Fin.cases gg (Fin.cases xy (fun _ => ss)))))).mp ((sat T E g x s).mpr ⟨tab,xs⟩))
  exact (tab.rank_mem_l Z xs rank).trans ((h.mem_iff_l ij ss (h.fixed_l Z ij si.1 ra)).trans
    (tab'.rank_mem_l Z ys rank).symm)

variable (k : M.Models KP) in
private set_predicate Dj_rank_row_d / dj_rank_row_m (a A B f r) in M using (kp_pair_l k), k.1 :=
  ⟪(r ∈ a ∨ Formula.satisfies_extensionalEq_iff_eq(r,a)) → ∀ H, v_sat_l(r,H) →
    ∀ x ∈ H, (x ∈ A ↔ x ∈ B) ∧ (x ∈ A → rd_entry0_sat_l(x,x,f))⟫

/-- 临界点及以下的整个累积秩段在两层中相同，迭代图在其中逐点恒等。 -/
theorem Dj_history_d.low_rank_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a A N c R b B W d S f r H : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S)
    (ra : M.mem r a ∨ r = a) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) r H) :
    ∀ x, M.mem x H → (M.mem x A ↔ M.mem x B) ∧ (M.mem x A → Rd_entry_d x x f) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Kp := ZF.models_kpi_l Z
  let ρ : Env M 4 := ⟨fun i => [a,A,B,f].get i, fun _ => a⟩
  let φ : UnarySchema 4 := ⟨closedₛ dj_rank_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  have sat r : φ.denote ρ r ↔ Dj_rank_row_d k a A B f r := by
    simp only [φ, schema_eval, dj_rank_row_sat_l k]; rfl
  have st := (h.stages i a A N c R si).1
  have en := (h.stages j b B W d S sj).1
  obtain_dep ⟨_, _, lev₀⟩ := st.level
  obtain_dep ⟨_, _, lev⟩ := en.level
  have trA := ja_value_trans_l Kp lev₀
  have trB := ja_value_trans_l Kp lev
  have fn := h.arrow_function_l ij si sj
  apply (sat r).mp (ZF.mem_ind_l M Z I φ ρ ?_ r) ra H rank
  intro r ih
  apply (sat r).mpr
  intro ra H rank x hx
  obtain_dep ⟨t, E, tr, rank₀, sub⟩ := (ZF.v_unfold_l I Z rank x).mp hx
  have ta := ra.elim (fun lt => st.ordinal.transitive r lt t tr) (fun eq => eq ▸ tr)
  have prev := (sat t).mp (ih t tr) (.inl ta) E rank₀
  have back (xB : M.mem x B) : M.mem x A := by
    apply h.of_fixed_members_l Z ij si sj xB
    intro z hz
    have info := prev z (sub z hz)
    exact info.2 (info.1.mpr (trB x xB z hz))
  have fix (xA : M.mem x A) : Rd_entry_d x x f := by
    obtain_dep ⟨s, os, suc⟩ := KP.ordinal_successor_l k (st.ordinal.mem ta)
    have sa := oc_succ_in_lim_l k st.limit_l ta suc
    obtain_dep ⟨F, rank₁⟩ := ZF.v_exists_l I Z os
    have small := ZF.v_successor_l I Z rank₀ rank₁ suc
    obtain_dep ⟨y, _, xy⟩ := fn.2.2 x xA
    have ysub := (small y).mp ((h.low_rank_image_l Z ij si sj xy sa rank₁).mp ((small x).mpr sub))
    have eq : x = y := by
      apply Z.1.eq_of_same_members x y
      intro z
      constructor
      · intro hz
        have zz := (prev z (sub z hz)).2 (trA x xA z hz)
        exact (h.mem_iff_l ij zz xy).mp hz
      · intro hz
        have info := prev z (ysub z hz)
        have zz := info.2 (info.1.mpr (trB y (fn.output_mem_of_pairMember xy) z hz))
        exact (h.mem_iff_l ij zz xy).mpr hz
    exact eq.symm ▸ xy
  exact ⟨⟨fun xA => fn.output_mem_of_pairMember (fix xA), back⟩, fix⟩

end YesMetaZFC.SetTheory.InnerModel
