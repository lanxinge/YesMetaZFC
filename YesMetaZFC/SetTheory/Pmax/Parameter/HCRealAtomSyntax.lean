import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealBisimulation

/-! # 双模拟检查及有根等号和成员的实数模板 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

private def kc_match_row_m {n} (f g b c s i j : Term n) : Formula 1 n :=
  .imp (kc_bit_m f g s i j) (.conj
    (kc_all_m f (.imp (kc_edge_m f.weaken g.weaken b.weaken .newest i.weaken)
      (kc_some_m f.weaken (.conj
        (kc_edge_m f.weaken.weaken g.weaken.weaken c.weaken.weaken .newest j.weaken.weaken)
        (kc_bit_m f.weaken.weaken g.weaken.weaken s.weaken.weaken (.bound 1) .newest)))))
    (kc_all_m f (.imp (kc_edge_m f.weaken g.weaken c.weaken .newest j.weaken)
      (kc_some_m f.weaken (.conj
        (kc_edge_m f.weaken.weaken g.weaken.weaken b.weaken.weaken .newest i.weaken.weaken)
        (kc_bit_m f.weaken.weaken g.weaken.weaken s.weaken.weaken .newest (.bound 1)))))))

private def kc_match_m {n} (f g b c s : Term n) : Formula 1 n :=
  kc_all_m f (kc_all_m f.weaken (kc_match_row_m f.weaken.weaken g.weaken.weaken
    b.weaken.weaken c.weaken.weaken s.weaken.weaken (.bound 1) .newest))

private theorem kc_match_delta_l {n} (f g b c s : Term n) : (kc_match_m f g b c s).IsDelta0 := by
  refine kc_all_delta_l (kc_all_delta_l (.imp (kc_bit_delta_l ..) (.conj ?_ ?_)))
  all_goals exact kc_all_delta_l (.imp (kc_edge_delta_l ..)
    (kc_some_delta_l (.conj (kc_edge_delta_l ..) (kc_bit_delta_l ..))))

private theorem kc_match_row_closed_l {n} (f g b c s i j : Term n) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hb : b.freeSupport = []) (hc : c.freeSupport = [])
    (hs : s.freeSupport = []) (hi : i.freeSupport = []) (hj : j.freeSupport = []) :
    (kc_match_row_m f g b c s i j).FreeClosed := by
  refine ⟨kc_bit_closed_l _ _ _ _ _ hf hg hs hi hj,kc_all_closed_l _ _ hf ⟨?_,?_⟩,
    kc_all_closed_l _ _ hf ⟨?_,?_⟩⟩
  · exact kc_edge_closed_l _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hb) rfl (by simpa using hi)
  · exact kc_some_closed_l _ _ (by simpa using hf) ⟨kc_edge_closed_l _ _ _ _ _ (by simpa using hf)
      (by simpa using hg) (by simpa using hc) rfl (by simpa using hj),
      kc_bit_closed_l _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hs) rfl rfl⟩
  · exact kc_edge_closed_l _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hc) rfl (by simpa using hj)
  · exact kc_some_closed_l _ _ (by simpa using hf) ⟨kc_edge_closed_l _ _ _ _ _ (by simpa using hf)
      (by simpa using hg) (by simpa using hb) rfl (by simpa using hi),
      kc_bit_closed_l _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hs) rfl rfl⟩

private theorem kc_match_closed_l {n} (f g b c s : Term n) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hb : b.freeSupport = []) (hc : c.freeSupport = [])
    (hs : s.freeSupport = []) : (kc_match_m f g b c s).FreeClosed :=
  kc_all_closed_l _ _ hf (kc_all_closed_l _ _ (by simpa using hf)
    (kc_match_row_closed_l _ _ _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hb)
      (by simpa using hc) (by simpa using hs) rfl rfl))

private theorem kc_match_row_sat_l (E : Extensional M) {n} (ρ : Env M n) (f g b c s i j : Term n)
    {ω : M.Domain} (ff : Fn0_d ω ω (f.eval ρ)) :
    Formula.satisfies ρ (kc_match_row_m f g b c s i j) ↔
      (Kc_bit_d (f.eval ρ) (g.eval ρ) (s.eval ρ) (i.eval ρ) (j.eval ρ) →
        (∀ k, M.mem k ω → Kc_edge_d (f.eval ρ) (g.eval ρ) (b.eval ρ) k (i.eval ρ) →
          ∃ l, M.mem l ω ∧ Kc_edge_d (f.eval ρ) (g.eval ρ) (c.eval ρ) l (j.eval ρ) ∧
            Kc_bit_d (f.eval ρ) (g.eval ρ) (s.eval ρ) k l) ∧
        (∀ l, M.mem l ω → Kc_edge_d (f.eval ρ) (g.eval ρ) (c.eval ρ) l (j.eval ρ) →
          ∃ k, M.mem k ω ∧ Kc_edge_d (f.eval ρ) (g.eval ρ) (b.eval ρ) k (i.eval ρ) ∧
            Kc_bit_d (f.eval ρ) (g.eval ρ) (s.eval ρ) k l)) := by
  have fw (x : M.Domain) : Fn0_d ω ω (f.weaken.eval (ρ.push x)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  simp only [kc_match_row_m,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,kc_all_sat_l ρ _ _ ff,
    kc_some_sat_l _ _ _ (fw _),kc_bit_sat_l E,kc_edge_sat_l E,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
  rfl

private theorem kc_match_sat_l (E : Extensional M) {n} (ρ : Env M n) (f g b c s : Term n)
    {ω : M.Domain} (ff : Fn0_d ω ω (f.eval ρ)) :
    Formula.satisfies ρ (kc_match_m f g b c s) ↔ Kc_match_d ω (f.eval ρ) (g.eval ρ) (b.eval ρ) (c.eval ρ) (s.eval ρ) := by
  have fw (x : M.Domain) : Fn0_d ω ω (f.weaken.eval (ρ.push x)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  have fw' (x y : M.Domain) : Fn0_d ω ω (f.weaken.weaken.eval ((ρ.push x).push y)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  simp only [kc_match_m,kc_all_sat_l ρ _ _ ff,kc_all_sat_l _ _ _ (fw _),
    kc_match_row_sat_l E _ _ _ _ _ _ _ _ (fw' _ _),Definitional.Term.eval_newest,Definitional.Term.eval_weaken,Kc_match_d]
  rfl

/-- 有根测试的第一个绑定槽总取唯一的空集自然数。 -/
def kc_point_m {n} (f : Term n) (φ : Formula 1 (n+1)) : Formula 1 n :=
  kc_some_m f (.conj (Formula.forallMem .newest .falsum) φ)

theorem kc_point_delta_l {n} (f : Term n) {φ : Formula 1 (n+1)} (h : φ.IsDelta0) :
    (kc_point_m f φ).IsDelta0 := kc_some_delta_l (.conj (.forallMem _ .falsum) h)

theorem kc_point_closed_l {n} (f : Term n) {φ : Formula 1 (n+1)}
    (hf : f.freeSupport = []) (h : φ.FreeClosed) : (kc_point_m f φ).FreeClosed :=
  kc_some_closed_l _ _ hf ⟨⟨⟨rfl,rfl⟩,trivial⟩,h⟩

theorem kc_point_sat_l (E : Extensional M) {n} (ρ : Env M n) (f : Term n) (φ : Formula 1 (n+1))
    {ω z : M.Domain} (ff : Fn0_d ω ω (f.eval ρ)) (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω) :
    Formula.satisfies ρ (kc_point_m f φ) ↔ Formula.satisfies (ρ.push z) φ := by
  simp only [kc_point_m,kc_some_sat_l ρ _ _ ff,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_falsum_iff,Definitional.Term.eval_newest]
  exact ⟨fun ⟨i,_,hi,h⟩ => (E.eq_of_same_members i z fun t => iff_of_false (hi t) (hz t)) ▸ h,
    fun h => ⟨z,zw,hz,h⟩⟩

private def kc_eq_point_m : Formula 1 5 :=
  kc_point_m (.bound 1) (kc_bit_m (.bound 2) (.bound 3) (.bound 1) .newest .newest)

private def kc_mem_point_m : Formula 1 5 :=
  kc_point_m (.bound 1) (kc_some_m (.bound 2)
    (.conj (kc_bit_m (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest)
      (kc_edge_m (.bound 3) (.bound 4) (.bound 6) .newest (.bound 1))))

private def kc_atom_t (q : Formula 1 5) (qc : q.FreeClosed) (qd : q.IsDelta0) : Rt_form_m 4 :=
  .existsR (.conj (.bounded (kc_match_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest)
      (kc_match_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl) (kc_match_delta_l ..))
    (.bounded q qc qd))

/-- 槽依次为配对坐标的两列、左码、右码。 -/
def kc_eq_t : Rt_form_m 4 :=
  kc_atom_t kc_eq_point_m (kc_point_closed_l _ rfl (kc_bit_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl))
    (kc_point_delta_l _ (kc_bit_delta_l ..))

/-- 左根匹配于右根的某个直接前驱。 -/
def kc_mem_t : Rt_form_m 4 :=
  kc_atom_t kc_mem_point_m (kc_point_closed_l _ rfl (kc_some_closed_l _ _ rfl
      ⟨kc_bit_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl,kc_edge_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl⟩))
    (kc_point_delta_l _ (kc_some_delta_l (.conj (kc_bit_delta_l ..) (kc_edge_delta_l ..))))

private theorem kc_atom_sat_l (E : Extensional M) {ω A B f g b c : M.Domain} (ff : Fn0_d ω ω f)
    (q : Formula 1 5) (qc : q.FreeClosed) (qd : q.IsDelta0) :
    Rt_truth_d A B (kc_atom_t q qc qd) (fun i => [f,g,b,c].get i) ↔
      ∃ s, M.mem s B ∧ Kc_match_d ω f g b c s ∧
        Formula.satisfies (⟨Fin.cases s (fun i => [f,g,b,c].get i),fun _ => A⟩ : Env M 5) q := by
  let ξ (s : M.Domain) : Env M 5 := ⟨Fin.cases s (fun i => [f,g,b,c].get i),fun _ => A⟩
  have test s : Formula.satisfies (ξ s) (kc_match_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest) ↔
      Kc_match_d ω f g b c s :=
    kc_match_sat_l E (ξ s) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest ff
  change (∃ s, M.mem s B ∧ Formula.satisfies (ξ s) (kc_match_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest) ∧
    Formula.satisfies (ξ s) q) ↔ _
  exact exists_congr fun s => and_congr_right fun _ => and_congr_left fun _ => test s

private theorem kc_eq_point_sat_l (E : Extensional M) {ω z A f g b c s : M.Domain}
    (ff : Fn0_d ω ω f) (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω) :
    Formula.satisfies (⟨Fin.cases s (fun i => [f,g,b,c].get i),fun _ => A⟩ : Env M 5) kc_eq_point_m ↔
      Kc_bit_d f g s z z := by
  let ξ : Env M 5 := ⟨Fin.cases s (fun i => [f,g,b,c].get i),fun _ => A⟩
  exact (kc_point_sat_l E ξ (.bound 1) _ ff hz zw).trans (kc_bit_sat_l E (ξ.push z) ..)

private theorem kc_mem_point_sat_l (E : Extensional M) {ω z A f g b c s : M.Domain}
    (ff : Fn0_d ω ω f) (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω) :
    Formula.satisfies (⟨Fin.cases s (fun i => [f,g,b,c].get i),fun _ => A⟩ : Env M 5) kc_mem_point_m ↔
      ∃ j, M.mem j ω ∧ Kc_bit_d f g s z j ∧ Kc_edge_d f g c j z := by
  let ξ : Env M 5 := ⟨Fin.cases s (fun i => [f,g,b,c].get i),fun _ => A⟩
  have fw : Fn0_d ω ω ((.bound 2 : Term 6).eval (ξ.push z)) := ff
  refine (kc_point_sat_l E ξ (.bound 1) _ ff hz zw).trans ((kc_some_sat_l (ξ.push z) (.bound 2) _ fw).trans ?_)
  refine exists_congr fun j => and_congr_right fun _ => ?_
  exact (Formula.satisfies_conj_iff ..).trans (and_congr
    (kc_bit_sat_l E ((ξ.push z).push j) ..) (kc_edge_sat_l E ((ξ.push z).push j) ..))

variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同型值即使由两张不同的码表示，仍由实数等号模板识别。 -/
theorem kc_eq_truth_l {ω z A B f g b c D T F x E Y G y : M.Domain}
    (hw : M.IsOmega ω) (index : Kc_index_d I ω f g) (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω)
    (Breal : ∀ r, Fn0_d ω ω r → M.mem r B)
    (left : Kc_iso_d ω z f g b D T F x) (right : Kc_iso_d ω z f g c E Y G y) :
    Rt_truth_d A B kc_eq_t (fun i => [f,g,b,c].get i) ↔ x = y := by
  refine (kc_atom_sat_l Z.1 index.fst _ _ _).trans ?_
  constructor
  · rintro ⟨s,_,hm,test⟩
    exact kc_match_sound_l Z left right hm left.root_l right.root_l
      ((kc_eq_point_sat_l Z.1 index.fst hz zw).mp test)
  · intro eq
    obtain ⟨s,bin,hm,bits⟩ := kc_match_complete_l Z hw index left right
    exact ⟨s,Breal s bin.1,hm,(kc_eq_point_sat_l Z.1 index.fst hz zw).mpr
      ((bits z z).mpr ⟨x,left.root_l,eq.symm ▸ right.root_l⟩)⟩

/-- 成员模板通过实际双模拟识别右根的一个直接前驱。 -/
theorem kc_mem_truth_l {ω z A B f g b c D T F x E Y G y : M.Domain}
    (hw : M.IsOmega ω) (index : Kc_index_d I ω f g) (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω)
    (Breal : ∀ r, Fn0_d ω ω r → M.mem r B)
    (left : Kc_iso_d ω z f g b D T F x) (right : Kc_iso_d ω z f g c E Y G y) :
    Rt_truth_d A B kc_mem_t (fun i => [f,g,b,c].get i) ↔ M.mem x y := by
  refine (kc_atom_sat_l Z.1 index.fst _ _ _).trans ?_
  constructor
  · rintro ⟨s,_,hm,test⟩
    obtain ⟨j,jw,zj,jz⟩ := (kc_mem_point_sat_l Z.1 index.fst hz zw).mp test
    obtain ⟨v,_,jv⟩ := right.fn_l.2.1 j ((right.2.1 j jw).mpr jz.1)
    have eq := kc_match_sound_l Z left right hm left.root_l jv zj
    exact eq.symm ▸ (right.edge_l jv right.root_l).mp jz
  · intro xy
    obtain ⟨j,jw,jx,jz⟩ := right.child_l right.root_l xy
    obtain ⟨s,bin,hm,bits⟩ := kc_match_complete_l Z hw index left right
    exact ⟨s,Breal s bin.1,hm,(kc_mem_point_sat_l Z.1 index.fst hz zw).mpr
      ⟨j,jw,(bits z j).mpr ⟨x,left.root_l,jx⟩,jz⟩⟩

end YesMetaZFC.SetTheory.Pmax
