import YesMetaZFC.Model.SetTheory.Relations.NumericColumnRead

/-! # 整个数字程序的实际禁止词与原子图读法 -/
namespace YesMetaZFC.SetTheory.Internal
open Descriptive InnerModel
universe u
variable {M : Structure.{u}}

/-- 一个程序的全部节点共用同一批实际禁止词。通过检验时，载体及边由同一全长表分离，
    根行按这两个实际集合的原语义解释。 -/
theorem nr_program_words_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k L one dt rt : M.Domain} {X Y : Nat → M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (words : ∀ u, M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (grid : Nr_grid_d ω X Y) {d : Nat} (hd : 1 ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (dtw : M.mem dt ω) (rtw : M.mem rt ω)
    {n} (φ : Nr_formula n) (t : M.Domain) (c : Nr_trace M φ)
    (height : n + φ.height_l ≤ d) (tw : ∀ s ∈ nr_tags_l M φ t c, M.mem s ω) :
    ∃ B, M.MemberSubset B L ∧
      (∀ f, Fn0_d ω ω f → (Af_avoid_d B f ↔ ∀ r ∈ nr_program_m ω A k one dt rt X φ t c, ¬ r.reject_d f)) ∧
      ∀ f, Fn0_d ω ω f → Af_avoid_d B f →
        ∃ D R, M.MemberSubset D ω ∧
          (∀ x, M.mem x D ↔ M.mem x ω ∧ Nr_tag_value_d A k f dt x one) ∧
          (∀ p, M.mem p R ↔ M.mem p (X 1) ∧ Nr_tag_value_d A k f rt p one) ∧
          ∀ (e : Rt_env ω n) p, Rt_tuple_d (fun i => (e i).val) p →
            (Nr_tag_value_d A k f t p one ↔ nr_eval_d ω D R φ e) := by
  obtain_dep ⟨B,sub,pass⟩ := af_rules_forbidden_l ext sep hw ord words (nr_program_m ω A k one dt rt X φ t c)
  refine ⟨B,sub,pass,fun f ff hf => ?_⟩
  obtain_dep ⟨D,R,dw,hD,hR,edge⟩ := nr_program_atoms_l (f := f) (dt := dt) (rt := rt) (one := one) ext sep ref grid
  refine_pack ⟨D,R,dw,hD,hR,fun e p ep => ?_⟩
  have truth := nr_program_read_l ext pair ew ref ωA ff grid hd rows keys dtw rtw φ t c height tw
    ((pass f ff).mp hf) e ep
  exact truth.trans (Nr_formula.denote_congr_l (fun x xw => ⟨fun h => (hD x).mpr ⟨xw,h⟩,
    fun h => ((hD x).mp h).2⟩) (fun x y xw yw => (edge x y xw yw).symm) φ _ fun i => (e i.castSucc).property)

end YesMetaZFC.SetTheory.Internal
