import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject

section _merged_0_HCRealBisimulation
/-! # 两份实数码的实际双模拟 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 匹配位的前驱在左右双方均可回收，两个载体允许使用完全不同的编号。 -/
noncomputable def Kc_match_d (ω f g b c s : M.Domain) : Prop :=
  ∀ i, M.mem i ω → ∀ j, M.mem j ω → Kc_bit_d f g s i j →
    (∀ k, M.mem k ω → Kc_edge_d f g b k i →
      ∃ l, M.mem l ω ∧ Kc_edge_d f g c l j ∧ Kc_bit_d f g s k l) ∧
    (∀ l, M.mem l ω → Kc_edge_d f g c l j →
      ∃ k, M.mem k ω ∧ Kc_edge_d f g b k i ∧ Kc_bit_d f g s k l)

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

include Z in
/-- 在实际集合上作内部隶属归纳，双模拟匹配的两个节点坍塌为同一个集合。 -/
theorem kc_match_sound_l {ω z f g b c s D T F x E Y G y : M.Domain}
    (left : Kc_iso_d ω z f g b D T F x) (right : Kc_iso_d ω z f g c E Y G y)
    (h : Kc_match_d ω f g b c s) {i j a v : M.Domain}
    (ia : Rd_entry_d i a F) (jv : Rd_entry_d j v G) (ij : Kc_bit_d f g s i j) : a = v := by
  obtain_dep ⟨R,wf,mems⟩ := wf_membership_l Z T
  let ρ : Env M 5 := ⟨fun i => [F,G,f,g,s].get i,fun _ => T⟩
  let φ : UnarySchema 5 := {
    code := closedₛ .forallE (.forallE (.forallE
      (.imp (rd_entry0_m (.bound 2) (.bound 3) (.bound 4))
        (.imp (rd_entry0_m (.bound 1) .newest (.bound 5))
          (.imp (kc_bit_m (.bound 6) (.bound 7) (.bound 8) (.bound 2) (.bound 1))
            (Formula.extensionalEq (.bound 3) .newest)))))) }
  have sat a : φ.denote ρ a ↔ ∀ i j v, Rd_entry_d i a F → Rd_entry_d j v G → Kc_bit_d f g s i j → a = v := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,kc_bit_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have step a (aT : M.mem a T)
      (ih : ∀ c, M.mem c T → Rd_entry_d c a R → φ.denote ρ c) : φ.denote ρ a := by
    apply (sat a).mpr
    intro i j v ia jv ij
    have h₁ := left.fn_l.bound_l ia
    have h₂ := right.fn_l.bound_l jv
    obtain_dep ⟨forth,back⟩ := h i (left.1 i h₁.1) j (right.1 j h₂.1) ij
    apply Z.1.eq_of_same_members a v
    intro c
    constructor
    · intro ca
      obtain_dep ⟨k,kw,kc,ki⟩ := left.child_l ia ca
      obtain_dep ⟨l,lw,lj,kl⟩ := forth k kw ki
      obtain_dep ⟨d,_,ld⟩ := right.fn_l.2.1 l ((right.2.1 l lw).mpr lj.1)
      have cT := (left.fn_l.bound_l kc).2
      have eq := (sat c).mp (ih c cT ((mems c a).mpr ⟨cT,aT,ca⟩)) k l d kc ld kl
      exact eq.symm ▸ (right.edge_l ld jv).mp lj
    · intro cv
      obtain_dep ⟨l,lw,lc,lj⟩ := right.child_l jv cv
      obtain_dep ⟨k,kw,ki,kl⟩ := back l lw lj
      obtain_dep ⟨d,dT,kd⟩ := left.fn_l.2.1 k ((left.2.1 k kw).mpr ki.1)
      have da := (left.edge_l kd ia).mp ki
      have eq := (sat d).mp (ih d dT ((mems d a).mpr ⟨dT,aT,da⟩)) k l c kd lc kl
      exact eq ▸ da
  exact (sat a).mp (wf_rel_ind_l Z wf φ ρ step a (left.fn_l.bound_l ia).2) i j v ia jv ij

/-- 实际分离左右坍塌图中的相等值对，并以原二值编码把该关系放进实数。 -/
theorem kc_match_complete_l {ω z f g b c D T F x E Y G y : M.Domain}
    (hw : M.IsOmega ω) (index : Kc_index_d I ω f g)
    (left : Kc_iso_d ω z f g b D T F x) (right : Kc_iso_d ω z f g c E Y G y) :
    ∃ s, Bc_binary_d ω s ∧ Kc_match_d ω f g b c s ∧
      ∀ i j, Kc_bit_d f g s i j ↔ ∃ a, Rd_entry_d i a F ∧ Rd_entry_d j a G := by
  let ρ : Env M 2 := ⟨fun i => [F,G].get i, fun _ => F⟩
  let φ : BinarySchema 2 := {
    code := closedₛ .existsE
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))}
  have sat i j : φ.denote ρ i j ↔ ∃ a, Rd_entry_d i a F ∧ Rd_entry_d j a G := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨R,rel,read⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ ω
  obtain_dep ⟨s,bin,bits,_⟩ := bc_edges_encode_l Z hw rel
  have bit i j : Kc_bit_d f g s i j ↔ ∃ a, Rd_entry_d i a F ∧ Rd_entry_d j a G := by
    refine (kc_bit_read_l index bin.1 bits i j).trans ((read i j).trans ⟨fun h => (sat i j).mp h.2.2,?_⟩)
    rintro ⟨a,ia,ja⟩
    exact ⟨left.1 i (left.fn_l.bound_l ia).1,right.1 j (right.fn_l.bound_l ja).1,(sat i j).mpr ⟨a,ia,ja⟩⟩
  refine ⟨s,bin,?_,bit⟩
  intro i _ j _ ij
  obtain_dep ⟨a,ia,ja⟩ := (bit i j).mp ij
  constructor
  · intro k kw ki
    obtain_dep ⟨d,_,kd⟩ := left.fn_l.2.1 k ((left.2.1 k kw).mpr ki.1)
    obtain_dep ⟨l,lw,ld,lj⟩ := right.child_l ja ((left.edge_l kd ia).mp ki)
    exact ⟨l,lw,lj,(bit k l).mpr ⟨d,kd,ld⟩⟩
  · intro l lw lj
    obtain_dep ⟨d,_,ld⟩ := right.fn_l.2.1 l ((right.2.1 l lw).mpr lj.1)
    obtain_dep ⟨k,kw,kd,ki⟩ := left.child_l ia ((right.edge_l ld ja).mp lj)
    exact ⟨k,kw,ki,(bit k l).mpr ⟨d,kd,ld⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_HCRealBisimulation

section _merged_1_HCRealAtomSyntax
/-! # 双模拟检查及有根等号和成员的实数模板 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

private noncomputable def kc_match_row_m {n} (f g b c s i j : Term n) : Formula 1 n :=
  .imp (kc_bit_m f g s i j) (.conj
    (kc_all_m f (.imp (kc_edge_m f.weaken g.weaken b.weaken .newest i.weaken)
      (kc_some_m f.weaken (.conj
        (kc_edge_m f.weaken.weaken g.weaken.weaken c.weaken.weaken .newest j.weaken.weaken)
        (kc_bit_m f.weaken.weaken g.weaken.weaken s.weaken.weaken (.bound 1) .newest)))))
    (kc_all_m f (.imp (kc_edge_m f.weaken g.weaken c.weaken .newest j.weaken)
      (kc_some_m f.weaken (.conj
        (kc_edge_m f.weaken.weaken g.weaken.weaken b.weaken.weaken .newest i.weaken.weaken)
        (kc_bit_m f.weaken.weaken g.weaken.weaken s.weaken.weaken .newest (.bound 1)))))))

private noncomputable def kc_match_m {n} (f g b c s : Term n) : Formula 1 n :=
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
noncomputable def kc_point_m {n} (f : Term n) (φ : Formula 1 (n+1)) : Formula 1 n :=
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

private noncomputable def kc_eq_point_m : Formula 1 5 :=
  kc_point_m (.bound 1) (kc_bit_m (.bound 2) (.bound 3) (.bound 1) .newest .newest)

private noncomputable def kc_mem_point_m : Formula 1 5 :=
  kc_point_m (.bound 1) (kc_some_m (.bound 2)
    (.conj (kc_bit_m (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest)
      (kc_edge_m (.bound 3) (.bound 4) (.bound 6) .newest (.bound 1))))

private noncomputable def kc_atom_t (q : Formula 1 5) (qc : q.FreeClosed) (qd : q.IsDelta0) : Rt_form_m 4 :=
  .existsR (.conj (.bounded (kc_match_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest)
      (kc_match_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl) (kc_match_delta_l ..))
    (.bounded q qc qd))

/-- 槽依次为配对坐标的两列、左码、右码。 -/
noncomputable def kc_eq_t : Rt_form_m 4 :=
  kc_atom_t kc_eq_point_m (kc_point_closed_l _ rfl (kc_bit_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl))
    (kc_point_delta_l _ (kc_bit_delta_l ..))

/-- 左根匹配于右根的某个直接前驱。 -/
noncomputable def kc_mem_t : Rt_form_m 4 :=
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
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
    obtain_dep ⟨s,bin,hm,bits⟩ := kc_match_complete_l Z hw index left right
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
    obtain_dep ⟨j,jw,zj,jz⟩ := (kc_mem_point_sat_l Z.1 index.fst hz zw).mp test
    obtain_dep ⟨v,_,jv⟩ := right.fn_l.2.1 j ((right.2.1 j jw).mpr jz.1)
    have eq := kc_match_sound_l Z left right hm left.root_l jv zj
    exact eq.symm ▸ (right.edge_l jv right.root_l).mp jz
  · intro xy
    obtain_dep ⟨j,jw,jx,jz⟩ := right.child_l right.root_l xy
    obtain_dep ⟨s,bin,hm,bits⟩ := kc_match_complete_l Z hw index left right
    exact ⟨s,Breal s bin.1,hm,(kc_mem_point_sat_l Z.1 index.fst hz zw).mpr
      ⟨j,jw,(bits z j).mpr ⟨x,left.root_l,jx⟩,jz⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_HCRealAtomSyntax
