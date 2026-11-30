import YesMetaZFC.Model.SetTheory.Internal.Support
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.KP.Natural
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.SetTheory.FinitaryHullSyntax
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部公式的两个实参

依次更新两个坐标，把统一满足关系作为实际二元公式使用。原程序和参数赋值
都保留为模型内集合，供内部收集与见证统一化消费。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule ssk_env_update := senv_update_sat_l
set_predicate_rule ssk_sat := ssat_sat_l

set_predicate Sbin_d / sbin_m (X R E F n r i j f x y) in M using I :=
  ⟪∃ g h, ssk_env_update(f, i, x, g) ∧ ssk_env_update(g, j, y, h) ∧ ssk_sat(X, R, E, F, n, r, h)⟫

theorem sbin_update_l (hE : Extensional M) {X R E F n r i j f x y g} (hu : Senv_update_d I f i x g) :
    Sbin_d I X R E F n r i j f x y ↔ ∃ h, Senv_update_d I g j y h ∧ Ssat_d I X R E F n r h := by
  refine ⟨?_, fun ⟨h, hh, ht⟩ => ⟨g, h, hu, hh, ht⟩⟩
  rintro ⟨g', h, hg, hh, ht⟩
  exact ⟨h, senv_update_unique_l I hE hg hu ▸ hh, ht⟩

theorem sbin_value_l (hE : Extensional M) {X R E F n r i j f x y g h}
    (hu : Senv_update_d I f i x g) (hv : Senv_update_d I g j y h) :
    Sbin_d I X R E F n r i j f x y ↔ Ssat_d I X R E F n r h :=
  (sbin_update_l I hE hu).trans ⟨fun ⟨_, hh, ht⟩ => senv_update_unique_l I hE hh hv ▸ ht,
    fun ht => ⟨h, hv, ht⟩⟩

theorem sbin_agree_l (hZF : M.Models ZF) {ω X R E F n r i j f g b x y}
    (hF : Sfm_d I ω n F) (hb : Sbound_d I F b) (hr : M.mem r n)
    (hi : M.mem i ω) (hj : M.mem j ω) (hE : M.IsFunctionSpace I E ω X)
    (hf : M.mem f E) (hg : M.mem g E) (ha : Senv_agree_d I b f g) (hx : M.mem x X) (hy : M.mem y X) :
    Sbin_d I X R E F n r i j f x y ↔ Sbin_d I X R E F n r i j g x y := by
  obtain ⟨u, hu, huf⟩ := senv_update_exists_l I hZF ((hE f).mp hf) hi hx
  obtain ⟨v, hv, hvf⟩ := senv_update_exists_l I hZF huf hj hy
  obtain ⟨w, hw, hwf⟩ := senv_update_exists_l I hZF ((hE g).mp hg) hi hx
  obtain ⟨z, hz, hzf⟩ := senv_update_exists_l I hZF hwf hj hy
  exact (sbin_value_l I hZF.1 hu hv).trans ((ssat_agree_l I hZF hF hb hE hr
    ((hE v).mpr hvf) ((hE z).mpr hzf) ((ha.update_l I hu hw).update_l I hv hz)).trans
      (sbin_value_l I hZF.1 hw hz).symm)

def Scollect_d (X R E F n r i j f D C : M.Domain) : Prop := ∀ x, M.mem x D →
  ∃ y, M.mem y C ∧ Sbin_d I X R E F n r i j f x y

theorem scollect_agree_l (hZF : M.Models ZF) {ω X R E F n r i j f g b D C}
    (hF : Sfm_d I ω n F) (hb : Sbound_d I F b) (hr : M.mem r n)
    (hi : M.mem i ω) (hj : M.mem j ω) (hE : M.IsFunctionSpace I E ω X)
    (hf : M.mem f E) (hg : M.mem g E) (ha : Senv_agree_d I b f g)
    (hD : M.MemberSubset D X) (hC : M.MemberSubset C X) :
    Scollect_d I X R E F n r i j f D C ↔ Scollect_d I X R E F n r i j g D C :=
  forall_congr' fun x => imp_congr_right fun hx => exists_congr fun y => and_congr_right fun hy =>
    sbin_agree_l I hZF hF hb hr hi hj hE hf hg ha (hD x hx) (hC y hy)

end YesMetaZFC.SetTheory.Internal

/-! ## 不同变量域上的同一内部公式

赋值空间只需包含程序实际读取的坐标。对原指令作内部强归纳，有限赋值
与完整 ω 赋值具有相同真值；量词步同时更新两份赋值，不引入外部递归。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ssat_spaces_l (hZF : M.Models ZF) {ω X R E D V W F n b r f g : M.Domain}
    (hF : Sfm_d I ω n F) (hb : Sbound_d I F b)
    (hE : M.IsFunctionSpace I E V X) (hD : M.IsFunctionSpace I D W X)
    (hV : M.MemberSubset b V) (hW : M.MemberSubset b W) (hr : M.mem r n)
    (hf : M.mem f E) (hg : M.mem g D) (agree : Senv_agree_d I b f g) :
    Ssat_d I X R E F n r f ↔ Ssat_d I X R D F n r g := by
  obtain ⟨H, hH⟩ := seval_exists_l I hZF X R E F hF.2.1.1
  obtain ⟨J, hJ⟩ := seval_exists_l I hZF X R D F hF.2.1.1
  let ρ : Env M 7 := ⟨Fin.cases b (Fin.cases n (Fin.cases F (Fin.cases D
    (Fin.cases E (Fin.cases R (fun _ => X)))))), fun _ => X⟩
  let φ : UnarySchema 7 := {
    code := closedₛ Formula.forallMem (.bound 5) (Formula.forallMem (.bound 5)
      (.imp (senv_agree_m (𝒞 := 𝒞) (.bound 3) (.bound 1) .newest)
        (.iff (ssat_m (𝒞 := 𝒞) (.bound 9) (.bound 8) (.bound 7) (.bound 5) (.bound 4) (.bound 2) (.bound 1))
          (ssat_m (𝒞 := 𝒞) (.bound 9) (.bound 8) (.bound 6) (.bound 5) (.bound 4) (.bound 2) .newest)))) }
  have sat k : φ.denote ρ k ↔ ∀ f, M.mem f E → ∀ g, M.mem g D → Senv_agree_d I b f g →
      (Ssat_d I X R E F n k f ↔ Ssat_d I X R D F n k g) := by
    simp only [φ, schema_eval, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, senv_agree_sat_l I, ssat_sat_l I hZF.1]; rfl
  apply (sat r).mp (sfm_induction_l I hZF hF φ ρ ?_ hr) f hf g hg agree
  intro k hk ih
  apply (sat k).mpr
  intro f hf g hg ha
  obtain ⟨c, hc⟩ := (hF.2.1.2.2 k).mp hk
  rcases hF.2.2 k c hc with ⟨i, j, hs, _, _⟩ | ⟨i, j, hs, _, _⟩ |
    ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, _, hj⟩
  · obtain ⟨hi, hj⟩ := hb.operands_l I hc hs
    obtain ⟨x, _, hx⟩ := ((hE f).mp hf).2.2 i (hV i hi)
    obtain ⟨y, _, hy⟩ := ((hE f).mp hf).2.2 j (hV j hj)
    exact (ssat_rel_l I hZF hF hH hc hs hE hf hx hy).trans
      (ssat_rel_l I hZF hF hJ hc hs hD hg ((ha i x hi).mp hx) ((ha j y hj).mp hy)).symm
  · obtain ⟨hi, hj⟩ := hb.operands_l I hc hs
    obtain ⟨x, _, hx⟩ := ((hE f).mp hf).2.2 i (hV i hi)
    obtain ⟨y, _, hy⟩ := ((hE f).mp hf).2.2 j (hV j hj)
    exact (ssat_eq_l I hZF hF hH hc hs hE hf hx hy).trans
      (ssat_eq_l I hZF hF hJ hc hs hD hg ((ha i x hi).mp hx) ((ha j y hj).mp hy)).symm
  · rw [ssat_nor_l I hZF hF hH hc hs hf, ssat_nor_l I hZF hF hJ hc hs hg]
    exact not_congr (or_congr ((sat i).mp (ih i hi) f hf g hg ha) ((sat j).mp (ih j hj) f hf g hg ha))
  · have hi := (hb.operands_l I hc hs).1
    rw [ssat_exists_l I hZF hF hH hc hs hf, ssat_exists_l I hZF hF hJ hc hs hg]
    constructor
    · rintro ⟨x, u, hx, hu, truth⟩
      obtain ⟨v, hv, hvf⟩ := senv_update_exists_l I hZF ((hD g).mp hg) (hW i hi) hx
      exact ⟨x, v, hx, hv, ((sat j).mp (ih j hj) u
        ((hE u).mpr (hu.function_l I ((hE f).mp hf) (hV i hi) hx)) v ((hD v).mpr hvf)
        (ha.update_l I hu hv)).mp truth⟩
    · rintro ⟨x, v, hx, hv, truth⟩
      obtain ⟨u, hu, huf⟩ := senv_update_exists_l I hZF ((hE f).mp hf) (hV i hi) hx
      exact ⟨x, u, hx, hu, ((sat j).mp (ih j hj) u ((hE u).mpr huf) v
        ((hD v).mpr (hv.function_l I ((hD g).mp hg) (hW i hi) hx)) (ha.update_l I hu hv)).mpr truth⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 完整初等嵌入作用于有限赋值

有限参数列先延拓，再沿实际嵌入复合；有限支撑真值比较消去所选尾部。
结论量化全部内部程序，为尝试树每个节点的初等检验提供真实实例。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

theorem Smap_d.finite_sat_l {ω c d A R B S j b E D F n r s t : M.Domain}
    (hω : M.IsOmega ω) (hm : Smdl_d I c A R) (hn : Smdl_d I d B S) (hj : Smap_d I ω c d A B j)
    (hb : M.mem b ω) (hF : Sfm_d I ω n F) (bound : Sbound_d I F b) (hr : M.mem r n)
    (hE : M.IsFunctionSpace I E b A) (hD : M.IsFunctionSpace I D b B)
    (hs : Fn0_d b A s) (ht : Cp0_d b A B s j t) :
    Ssat_d I A R E F n r s ↔ Ssat_d I B S D F n r t := by
  obtain ⟨a, ha⟩ := hm.2.1
  obtain ⟨f, fill, hf⟩ := senv_fill_exists_l I hZF (ω := ω) (fn0_function_l (ZF.modelsKP hZF) hs) ha
  obtain ⟨g, hg, assign⟩ := smap_assign_exists_l I hZF hj.1.1 hf
  obtain ⟨E₀, hE₀⟩ := ZF.exists_functionSpace hZF I ω A
  obtain ⟨D₀, hD₀⟩ := ZF.exists_functionSpace hZF I ω B
  have agree : Senv_agree_d I b f s := fun i x hi => (fill.2 i x).trans
    ⟨fun h => h.2.elim And.right (fun h => (h.1 hi).elim), fun h => ⟨hω.transitive (ZF.modelsKP hZF) b hb i hi, Or.inl ⟨hi, h⟩⟩⟩
  have agree' : Senv_agree_d I b g t := by
    intro i y hi
    obtain ⟨x, hx, hix⟩ := hs.2.1 i hi
    obtain ⟨v, hv, hiv⟩ := ht.1.2.1 i hi
    have hxv := (ht.value_l hs (fn0_of_function_l (ZF.modelsKP hZF) hj.1.1) hix).mp hiv
    have hig := assign i (hω.transitive (ZF.modelsKP hZF) b hb i hi) x v ((agree i x hi).mpr hix) hxv
    exact ⟨fun h => hg.1.2 i v y hig h ▸ hiv,
      fun h => ht.1.2.2 i hi v hv y (ht.1.bound_l h).2 hiv h ▸ hig⟩
  have left := ssat_spaces_l I hZF (R := R) hF bound hE₀ hE (hω.transitive (ZF.modelsKP hZF) b hb) (fun _ h => h)
    hr ((hE₀ f).mpr hf) ((hE s).mpr (fn0_function_l (ZF.modelsKP hZF) hs)) agree
  have right := ssat_spaces_l I hZF (R := S) hF bound hD₀ hD (hω.transitive (ZF.modelsKP hZF) b hb) (fun _ h => h)
    hr ((hD₀ g).mpr hg) ((hD t).mpr (fn0_function_l (ZF.modelsKP hZF) ht.1)) agree'
  exact left.symm.trans ((hj.ssat_l I hZF.1 hm hn hF hr hE₀ hD₀ ((hE₀ f).mpr hf) ((hD₀ g).mpr hg) assign).trans right)

end YesMetaZFC.SetTheory.Internal

/-! ## 有限求值证书的有界语法

标签与指令从原 Kuratowski 码读取，程序保持原编号。给定坐标界和实际值域界，
合法性可由 Δ₀ 公式检查，覆盖模型内部的非标准有限程序。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate_rule ssk_fn := fn0_sat_l
set_predicate_rule ssk_entry := rd_entry0_sat_l
set_predicate_rule ssk_pair := kpair0_sat_l
set_predicate_rule ssk_eq := Formula.satisfies_extensionalEq_iff_eq

def num0_m : (k : Nat) → {n : Nat} → Term n → Formula 1 n
  | 0, _, x => Formula.forallMem x .falsum
  | k+1, _, x => Formula.existsMem x (.conj (num0_m k .newest) (KP.succ0_m x.weaken .newest))

@[simp] theorem num0_closed_l (k : Nat) {n} (x : Term n) (hx : x.freeSupport = []) : (num0_m k x).FreeClosed := by
  induction k generalizing n with
  | zero => simp -implicitDefEqProofs [num0_m, Definitional.Formula.FreeClosed, hx]
  | succ k ih => simp -implicitDefEqProofs [num0_m, Definitional.Formula.FreeClosed, hx, ih]

theorem num0_delta_l (k : Nat) {n} (x : Term n) : (num0_m k x).IsDelta0 := by
  induction k generalizing n with
  | zero => exact .forallMem _ .falsum
  | succ k ih => exact .existsMem _ (.conj (ih _) (KP.succ0_delta_l ..))

theorem num0_sat_l (hE : Extensional M) (k : Nat) {n} (ρ : Env M n) (x : Term n) :
    Formula.satisfies ρ (num0_m k x) ↔ Num_d k (x.eval ρ) := by
  induction k generalizing n with
  | zero => simp only [num0_m, Num_d, Formula.satisfies_forallMem_iff, Formula.satisfies_falsum_iff]
  | succ k ih =>
    simp only [num0_m, Num_d, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      ih, KP.succ0_sat_l hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy, hs⟩ => ⟨y, hs.predecessor_mem, hy, hs⟩⟩

def sop0_m (k : Nat) {n} (c i j : Term n) : Formula 1 n :=
  Formula.existsMem c (Formula.existsMem .newest (Formula.existsMem c.weaken.weaken
    (Formula.existsMem .newest (.conj (num0_m k .newest) (.conj
      (kpair0_m (.bound 2) i.weaken.weaken.weaken.weaken j.weaken.weaken.weaken.weaken)
      (kpair0_m c.weaken.weaken.weaken.weaken .newest (.bound 2)))))))
derive_free_closed sop0_m

theorem sop0_delta_l (k : Nat) {n} (c i j : Term n) : (sop0_m k c i j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (num0_delta_l ..)
    (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))))))

theorem sop0_sat_l (hKP : M.Models KP) (k : Nat) {n} (ρ : Env M n) (c i j : Term n) :
    Formula.satisfies ρ (sop0_m k c i j) ↔ Sop_d (kp_pair_l hKP) k (c.eval ρ) (i.eval ρ) (j.eval ρ) := by
  simp only [sop0_m, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    num0_sat_l hKP.1, kpair0_sat_l hKP.1, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  refine ⟨fun ⟨_, _, a, _, _, _, o, _, ho, ha, hc⟩ => ⟨a, o, ho, ha, hc⟩, ?_⟩
  rintro ⟨a, o, ho, ha, hc⟩
  obtain ⟨s, hs, has⟩ := (kpair_union_l M hc a).mpr (Or.inr rfl)
  obtain ⟨t, ht, hot⟩ := (kpair_union_l M hc o).mpr (Or.inl rfl)
  exact ⟨s, hs, a, has, t, ht, o, hot, ho, ha, hc⟩

set_predicate_rule ssk_op := sop0_sat_l

variable (hKP : M.Models KP) in
set_predicate Fb_node_d / fb_node_m (b r c) in M using hKP :=
  ⟪∃ i ∈ b, ∃ j ∈ b, ssk_op[0] (c, i, j) ∨ ssk_op[1] (c, i, j) ∨
    (ssk_op[2] (c, i, j) ∧ i ∈ r ∧ j ∈ r) ∨ (ssk_op[3] (c, i, j) ∧ j ∈ r)⟫

theorem Fb_node_d.operands_l (hKP : M.Models KP) {b r c i j : M.Domain} {k : Nat}
    (h : Fb_node_d hKP b r c) (hs : Sop_d (kp_pair_l hKP) k c i j) : M.mem i b ∧ M.mem j b := by
  obtain ⟨a, ha, d, hd, code⟩ := h
  have same {l} (ht : Sop_d (kp_pair_l hKP) l c a d) : M.mem i b ∧ M.mem j b := by
    obtain ⟨_, rfl, rfl⟩ := sop_injective_l _ hKP hs ht
    exact ⟨ha, hd⟩
  rcases code with h | h | h | h
  · exact same h
  · exact same h
  · exact same h.1
  · exact same h.1

theorem fb_node_delta_l {n} (b r c : Term n) : (fb_node_m b r c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.disj (sop0_delta_l ..) (.disj (sop0_delta_l ..)
    (.disj (.conj (sop0_delta_l ..) (.conj (.mem _ _) (.mem _ _))) (.conj (sop0_delta_l ..) (.mem _ _))))))

variable (hKP : M.Models KP) in
set_predicate Fb_program_d / fb_program_m (ω b l L F) in M using hKP, hKP.1 :=
  ⟪b ∈ ω ∧ l ∈ ω ∧ ssk_fn(l, L, F) ∧ ∀ r ∈ l, ∀ c ∈ L, ssk_entry(r, c, F) → Fb_node_d(b, r, c)⟫

theorem fb_program_delta_l {n} (ω b l L F : Term n) : (fb_program_m ω b l L F).IsDelta0 :=
  .conj (.mem _ _) (.conj (.mem _ _) (.conj (fn0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (fb_node_delta_l ..))))))

theorem fb_program_of_l (hKP : M.Models KP) {ω b n L F : M.Domain}
    (hF : Sfm_d (kp_pair_l hKP) ω n F) (hb : M.mem b ω) (bound : Sbound_d (kp_pair_l hKP) F b)
    (hf : Fn0_d n L F) : Fb_program_d hKP ω b n L F := by
  refine ⟨hb, hF.1, hf, fun r _ c _ hc => ?_⟩
  rcases hF.2.2 r c hc with ⟨i, j, hs, _, _⟩ | ⟨i, j, hs, _, _⟩ |
    ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, _, hj⟩
  · exact ⟨i, (bound.operands_l _ hc hs).1, j, (bound.operands_l _ hc hs).2, Or.inl hs⟩
  · exact ⟨i, (bound.operands_l _ hc hs).1, j, (bound.operands_l _ hc hs).2, Or.inr (Or.inl hs)⟩
  · exact ⟨i, (bound.operands_l _ hc hs).1, j, (bound.operands_l _ hc hs).2, Or.inr (Or.inr (Or.inl ⟨hs, hi, hj⟩))⟩
  · exact ⟨i, (bound.operands_l _ hc hs).1, j, (bound.operands_l _ hc hs).2, Or.inr (Or.inr (Or.inr ⟨hs, hj⟩))⟩

theorem Fb_program_d.read_l (hZF : M.Models ZF) {ω b n L F : M.Domain} (hω : M.IsOmega ω)
    (h : Fb_program_d (ZF.modelsKP hZF) ω b n L F) : Sfm_d (kp_pair_l (ZF.modelsKP hZF)) ω n F ∧
      Sbound_d (kp_pair_l (ZF.modelsKP hZF)) F b := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have row r c (hc : Rd_entry_d r c F) := h.2.2.2 r (h.2.2.1.bound_l hc).1 c (h.2.2.1.bound_l hc).2 hc
  refine ⟨⟨h.2.1, ⟨(hω.isOrdinal (ZF.modelsKP hZF)).mem h.2.1, (fn0_function_l (ZF.modelsKP hZF) h.2.2.1).1,
    (fn0_function_l (ZF.modelsKP hZF) h.2.2.1).2.1⟩, fun r c hc => ?_⟩, fun r i j coord => ?_⟩
  · obtain ⟨i, hi, j, hj, hs | hs | hs | hs⟩ := row r c hc
    · exact Or.inl ⟨i, j, hs, hω.transitive (ZF.modelsKP hZF) b h.1 i hi, hω.transitive (ZF.modelsKP hZF) b h.1 j hj⟩
    · exact Or.inr (Or.inl ⟨i, j, hs, hω.transitive (ZF.modelsKP hZF) b h.1 i hi, hω.transitive (ZF.modelsKP hZF) b h.1 j hj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, hs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, hs.1, hω.transitive (ZF.modelsKP hZF) b h.1 i hi, hs.2⟩))
  · obtain ⟨c, o, a, hc, hco, ha⟩ := coord
    have finish {k i' j'} (hi : M.mem i' b) (hj : M.mem j' b) (hs : Sop_d I k c i' j') :
        M.mem i b ∧ M.mem j b := by
      obtain ⟨a', o', _, ha', hc'⟩ := hs
      obtain ⟨_, e⟩ := I.injective hco hc'
      obtain ⟨rfl, rfl⟩ := I.injective ha (e.symm ▸ ha')
      exact ⟨hi, hj⟩
    obtain ⟨i', hi, j', hj, hs | hs | hs | hs⟩ := row r c hc
    · exact finish hi hj hs
    · exact finish hi hj hs
    · exact finish hi hj hs.1
    · exact finish hi hj hs.1

end YesMetaZFC.SetTheory.Internal

/-! ## 有限真值表的 Δ₀ 检验证书

量词只遍历有限赋值空间、对象域和已有真值集。表仍解释原四种指令，
并明确保留全部行的函数图、值域界及 Tarski 方程。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Se_update0_d / se_update0_m (b A f i x g) in M :=
  ⟪ssk_fn(b, A, g) ∧ ∀ j ∈ b, ∀ y ∈ A,
    ssk_entry(j, y, g) ↔ (ssk_eq(j, i) ∧ ssk_eq(y, x)) ∨ (¬ ssk_eq(j, i) ∧ ssk_entry(j, y, f))⟫

theorem se_update0_delta_l {n} (b A f i x g : Term n) : (se_update0_m b A f i x g).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
    (.disj (.conj (.atom _ _ _) (.atom _ _ _)) (.conj (.neg (.atom _ _ _)) (rd_entry0_delta_l ..))))))

theorem se_update0_l (hKP : M.Models KP) {b A f i x g : M.Domain}
    (hf : Fn0_d b A f) (hi : M.mem i b) (hx : M.mem x A) :
    Se_update0_d b A f i x g ↔ Senv_update_d (kp_pair_l hKP) f i x g := by
  refine ⟨fun ⟨hg, h⟩ => ⟨(fn0_function_l hKP hg).1.1, fun j y => ⟨?_, ?_⟩⟩, fun h => ?_⟩
  · intro hjy
    exact (h j (hg.bound_l hjy).1 y (hg.bound_l hjy).2).mp hjy
  · intro hy
    have bound : M.mem j b ∧ M.mem y A := hy.elim (fun ⟨rfl, rfl⟩ => ⟨hi, hx⟩) (fun h => hf.bound_l h.2)
    exact (h j bound.1 y bound.2).mpr hy
  · exact ⟨fn0_of_function_l hKP (h.function_l _ (fn0_function_l hKP hf) hi hx), fun j _ y _ => h.2 j y⟩

variable (hE : Extensional M) (k : Nat) in
set_predicate Fv_arg_d / fv_arg_m (b A R E C H f i j) in M using hE, k :=
  ⟪if (k == 0) then (∃ x ∈ A, ∃ y ∈ A, ssk_entry(i, x, f) ∧ ssk_entry(j, y, f) ∧ ssk_entry(x, y, R))
    else if (k == 1) then (∃ x ∈ A, ssk_entry(i, x, f) ∧ ssk_entry(j, x, f))
    else if (k == 2) then (∃ Y ∈ C, ∃ Z ∈ C, ssk_entry(i, Y, H) ∧ ssk_entry(j, Z, H) ∧ ¬ (f ∈ Y ∨ f ∈ Z))
    else ∃ Y ∈ C, ssk_entry(j, Y, H) ∧ ∃ x ∈ A, ∃ g ∈ E, Se_update0_d(b, A, f, i, x, g) ∧ g ∈ Y⟫

theorem fv_arg_delta_l (k : Nat) {n} (b A R E C H f i j : Term n) : (fv_arg_m k b A R E C H f i j).IsDelta0 := by
  rcases k with _ | (_ | (_ | k))
  · exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
  · exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
  · exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.neg (.disj (.mem _ _) (.mem _ _))))))
  · exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (se_update0_delta_l ..) (.mem _ _)))))

def Fv_node_d (hKP : M.Models KP) (b A R E C H c f : M.Domain) : Prop :=
  ∃ k : Fin 4, ∃ i, M.mem i b ∧ ∃ j, M.mem j b ∧
    Sop_d (kp_pair_l hKP) k.val c i j ∧ Fv_arg_d k.val b A R E C H f i j

variable (hKP : M.Models KP) (k : Nat) in
private set_predicate Fv_case_d / fv_case_m (b A R E C H c f) in M using hKP, hKP.1, k :=
  ⟪∃ i ∈ b, ∃ j ∈ b, sop0_sat_l(c, i, j) ∧ fv_arg_sat_l(b, A, R, E, C, H, f, i, j)⟫

variable (hKP : M.Models KP) in
set_predicate Fv_node_check_d / fv_node_m (b A R E C H c f) in M using hKP, hKP.1 satisfies fv_node_read_l :=
  ⟪fv_case_sat_l[0] (b, A, R, E, C, H, c, f) ∨ fv_case_sat_l[1] (b, A, R, E, C, H, c, f) ∨ fv_case_sat_l[2] (b, A, R, E, C, H, c, f) ∨ fv_case_sat_l[3] (b, A, R, E, C, H, c, f)⟫

theorem fv_node_delta_l {n} (b A R E C H c f : Term n) : (fv_node_m b A R E C H c f).IsDelta0 := by
  have h k : (fv_case_m k b A R E C H c f).IsDelta0 :=
    .existsMem _ (.existsMem _ (.conj (sop0_delta_l ..) (fv_arg_delta_l ..)))
  exact .disj (h 0) (.disj (h 1) (.disj (h 2) (h 3)))

theorem fv_node_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (b A R E C H c f : Term n) :
    Formula.satisfies ρ (fv_node_m b A R E C H c f) ↔
      Fv_node_d hKP (b.eval ρ) (A.eval ρ) (R.eval ρ) (E.eval ρ) (C.eval ρ) (H.eval ρ) (c.eval ρ) (f.eval ρ) := by
  simp only [fv_node_read_l hKP, Fv_node_check_d, Fv_case_d, Fv_node_d,
    Fin.exists_fin_succ, Fin.exists_fin_zero, or_false] <;> rfl

set_predicate_rule Fv_node_d := fv_node_sat_l

variable (hKP : M.Models KP) in
set_predicate Fv_eval_d / fv_eval_m (b A R E n L F C H) in M using hKP, hKP.1 :=
  ⟪ssk_fn(n, C, H) ∧ ∀ r ∈ n, ∀ c ∈ L, ∀ Y ∈ C, ssk_entry(r, c, F) → ssk_entry(r, Y, H) →
    Y ⊆ E ∧ ∀ f ∈ E, f ∈ Y ↔ Fv_node_d(b, A, R, E, C, H, c, f)⟫

theorem fv_eval_delta_l {d} (b A R E n L F C H : Term d) : (fv_eval_m b A R E n L F C H).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (rd_entry0_delta_l ..) (.conj (.atom _ _ _) (.forallMem _ (.iff (.mem _ _) (fv_node_delta_l ..)))))))))

/-- 用已有全部有限列作界，精确检查某一长度的赋值空间。 -/
set_predicate Fv_space_d / fv_space_m (b A J E) in M :=
  ⟪E ⊆ J ∧ ∀ f ∈ J, f ∈ E ↔ ssk_fn(b, A, f)⟫

theorem fv_space_delta_l {n} (b A J E : Term n) : (fv_space_m b A J E).IsDelta0 :=
  .conj (.atom _ _ _) (.forallMem _ (.iff (.mem _ _) (fn0_delta_l ..)))

set_predicate Fv_at_d / fv_at_m (C H r f) in M :=
  ⟪∃ Y ∈ C, ssk_entry(r, Y, H) ∧ f ∈ Y⟫

theorem fv_at_delta_l {n} (C H r f : Term n) : (fv_at_m C H r f).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _))

end YesMetaZFC.SetTheory.Internal

/-! ## 有限真值证书与原满足关系的双向对应

有界证书精确恢复原递归图；它不是一份额外假定正确的真值表。
合法程序在有限赋值空间上的实际求值给出证书，证书也唯一决定所有行。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

theorem fv_arg_l (hKP : M.Models KP) {b A R E n C H f i j : M.Domain}
    (hE : M.IsFunctionSpace (kp_pair_l hKP) E b A) (hf : M.mem f E) (hi : M.mem i b)
    (hH : Fn0_d n C H) (rows : ∀ r Y, Rd_entry_d r Y H → M.MemberSubset Y E) (k : Nat) :
    Fv_arg_d k b A R E C H f i j ↔ Sarg_d (kp_pair_l hKP) k A R H f i j := by
  have fn := (hE f).mp hf
  rcases k with _ | (_ | (_ | k))
  · exact ⟨fun ⟨x, _, y, _, hx, hy, h⟩ => ⟨x, y, hx, hy, h⟩,
      fun ⟨x, y, hx, hy, h⟩ => ⟨x, fn.output_mem_of_pairMember hx, y, fn.output_mem_of_pairMember hy, hx, hy, h⟩⟩
  · exact ⟨fun ⟨x, _, hx, hy⟩ => ⟨x, hx, hy⟩,
      fun ⟨x, hx, hy⟩ => ⟨x, fn.output_mem_of_pairMember hx, hx, hy⟩⟩
  · exact ⟨fun ⟨Y, _, Z, _, hY, hZ, h⟩ => ⟨Y, Z, hY, hZ, h⟩,
      fun ⟨Y, Z, hY, hZ, h⟩ => ⟨Y, (hH.bound_l hY).2, Z, (hH.bound_l hZ).2, hY, hZ, h⟩⟩
  · exact ⟨fun ⟨Y, _, hY, x, hx, g, _, hg, h⟩ =>
      ⟨Y, hY, x, g, hx, (se_update0_l hKP (fn0_of_function_l hKP fn) hi hx).mp hg, h⟩,
      fun ⟨Y, hY, x, g, hx, hg, h⟩ => ⟨Y, (hH.bound_l hY).2, hY, x, hx, g, rows j Y hY g h,
        (se_update0_l hKP (fn0_of_function_l hKP fn) hi hx).mpr hg, h⟩⟩

theorem fv_node_l (hKP : M.Models KP) {b A R E n C H c f r : M.Domain}
    (hE : M.IsFunctionSpace (kp_pair_l hKP) E b A) (hf : M.mem f E) (hc : Fb_node_d hKP b r c)
    (hH : Fn0_d n C H) (rows : ∀ r Y, Rd_entry_d r Y H → M.MemberSubset Y E) :
    Fv_node_d hKP b A R E C H c f ↔ Snode_d (kp_pair_l hKP) A R H c f := by
  refine ⟨fun ⟨k, i, hi, j, _, hs, h⟩ => ⟨k, i, j, hs, (fv_arg_l hKP hE hf hi hH rows k.val).mp h⟩, ?_⟩
  rintro ⟨k, i, j, hs, h⟩
  obtain ⟨hi, hj⟩ := hc.operands_l hKP hs
  exact ⟨k, i, hi, j, hj, hs, (fv_arg_l hKP hE hf hi hH rows k.val).mpr h⟩

theorem fv_eval_of_l (hZF : M.Models ZF) {ω b A R E n L F C H : M.Domain}
    (hω : M.IsOmega ω) (program : Fb_program_d (ZF.modelsKP hZF) ω b n L F)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP hZF)) E b A)
    (hH : Seval_d (kp_pair_l (ZF.modelsKP hZF)) A R E F n H) (fn : Fn0_d n C H) :
    Fv_eval_d (ZF.modelsKP hZF) b A R E n L F C H := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have hF := (program.read_l hZF hω).1
  have rows r Y (hY : Rd_entry_d r Y H) : M.MemberSubset Y E := by
    obtain ⟨c, hc⟩ := (hF.2.1.2.2 r).mp (fn.bound_l hY).1
    exact fun f hf => ((seval_row_l I hZF hF hH hc hY f).mp hf).1
  refine ⟨fn, fun r hr c hc Y _ hrc hrY => ⟨rows r Y hrY, fun f hf => ?_⟩⟩
  exact (seval_row_l I hZF hF hH hrc hrY f).trans ((and_iff_right hf).trans
    (fv_node_l (ZF.modelsKP hZF) hE hf (program.2.2.2 r hr c hc hrc) fn rows).symm)

theorem Fv_eval_d.seval_l (hZF : M.Models ZF) {ω b A R E n L F C H : M.Domain}
    (hω : M.IsOmega ω) (program : Fb_program_d (ZF.modelsKP hZF) ω b n L F)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP hZF)) E b A)
    (h : Fv_eval_d (ZF.modelsKP hZF) b A R E n L F C H) :
    Seval_d (kp_pair_l (ZF.modelsKP hZF)) A R E F n H := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have hF := (program.read_l hZF hω).1
  have rows r Y (hY : Rd_entry_d r Y H) : M.MemberSubset Y E := by
    obtain ⟨c, hc, hrc⟩ := program.2.2.1.2.1 r (h.1.bound_l hY).1
    exact (h.2 r (h.1.bound_l hY).1 c hc Y (h.1.bound_l hY).2 hrc hY).1
  have fn := fn0_function_l (ZF.modelsKP hZF) h.1
  refine ⟨⟨hF.2.1.1, fn.1, fn.2.1⟩, fun r hr Y hrY => ?_⟩
  obtain ⟨c, hc, hrc⟩ := program.2.2.1.2.1 r hr
  obtain ⟨P, hP⟩ := ZF.exists_restriction hZF I H r
  have dom := (hP.isSetFunctionFromTo fn (hF.2.1.1.transitive r hr)).2.1
  have node := h.2 r hr c hc Y (h.1.bound_l hrY).2 hrc hrY
  refine ⟨P, hP, fun f => ?_⟩
  have read : M.mem f Y ↔ M.mem f E ∧ Snode_d I A R H c f :=
    ⟨fun hf => ⟨node.1 f hf, (fv_node_l (ZF.modelsKP hZF) hE (node.1 f hf)
      (program.2.2.2 r hr c hc hrc) h.1 rows).mp ((node.2 f (node.1 f hf)).mp hf)⟩,
      fun ⟨hf, ht⟩ => (node.2 f hf).mpr ((fv_node_l (ZF.modelsKP hZF) hE hf
        (program.2.2.2 r hr c hc hrc) h.1 rows).mpr ht)⟩
  apply read.trans
  apply and_congr_right
  intro _
  refine ⟨fun ht => ⟨r, c, dom, hrc, (snode_restrict_l I (ZF.modelsKP hZF) (hF.2.2 r c hrc) hP f).mpr ht⟩, ?_⟩
  rintro ⟨k, d, hd, hkd, ht⟩
  have eq := hd.eq hZF.1 dom
  subst k
  have eq := hF.2.1.2.1.2 r d c hkd hrc
  subst d
  exact (snode_restrict_l I (ZF.modelsKP hZF) (hF.2.2 r c hrc) hP f).mp ht

theorem fv_space_l (hKP : M.Models KP) {ω b A J E : M.Domain} (hb : M.mem b ω)
    (hJ : Fseq_space_d (kp_pair_l hKP) ω A J) : Fv_space_d b A J E ↔ M.IsFunctionSpace (kp_pair_l hKP) E b A := by
  refine ⟨fun h f => ⟨fun hf => fn0_function_l hKP ((h.2 f (h.1 f hf)).mp hf), fun hf =>
    (h.2 f ((hJ f).mpr ⟨b, hb, hf⟩)).mpr (fn0_of_function_l hKP hf)⟩, fun h => ⟨?_, ?_⟩⟩
  · exact fun f hf => (hJ f).mpr ⟨b, hb, (h f).mp hf⟩
  · exact fun f _ => (h f).trans ⟨fn0_of_function_l hKP, fn0_function_l hKP⟩

theorem Fv_eval_d.truth_l (hZF : M.Models ZF) {ω b A R E n L F C H r f : M.Domain}
    (hω : M.IsOmega ω) (program : Fb_program_d (ZF.modelsKP hZF) ω b n L F)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP hZF)) E b A)
    (h : Fv_eval_d (ZF.modelsKP hZF) b A R E n L F C H) (hr : M.mem r n) :
    Fv_at_d C H r f ↔ Ssat_d (kp_pair_l (ZF.modelsKP hZF)) A R E F n r f := by
  obtain ⟨Y, hY, hrY⟩ := h.1.2.1 r hr
  refine Iff.trans ?_ (ssat_value_l _ hZF (h.seval_l hZF hω program hE) hrY f).symm
  exact ⟨fun ⟨Y', hY', hrY', hf⟩ => h.1.2.2 r hr Y' hY' Y hY hrY' hrY ▸ hf,
    fun hf => ⟨Y, hY, hrY, hf⟩⟩

end YesMetaZFC.SetTheory.Internal

/-! ## Skolem 见证的有限真值证书

只记录更新后赋值在程序支撑上的值。参数列长度和被更新坐标不必落在该
支撑内，因此同一证书覆盖全部内部公式及全部有限参数列。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Fw_env_d / fw_env_m (b A u n s i x t) in M :=
  ⟪ssk_fn(b, A, t) ∧ ∀ v ∈ b, ∀ y ∈ A, ssk_entry(v, y, t) ↔
    (ssk_eq(v, i) ∧ ssk_eq(y, x)) ∨
      (¬ ssk_eq(v, i) ∧ ((v ∈ n ∧ ssk_entry(v, y, s)) ∨ (v ∉ n ∧ ssk_eq(y, u))))⟫

theorem fw_env_delta_l {d} (b A u n s i x t : Term d) : (fw_env_m b A u n s i x t).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
    (.disj (.conj (.atom _ _ _) (.atom _ _ _)) (.conj (.neg (.atom _ _ _))
      (.disj (.conj (.mem _ _) (rd_entry0_delta_l ..)) (.conj (.neg (.mem _ _)) (.atom _ _ _))))))))

theorem fw_env_read_l (hKP : M.Models KP) {ω b A u n s i x t f g : M.Domain}
    (hb : M.MemberSubset b ω) (hf : Senv_fill_d (kp_pair_l hKP) ω u n s f)
    (hg : Senv_update_d (kp_pair_l hKP) f i x g) (hG : M.IsSetFunctionFromTo (kp_pair_l hKP) g ω A)
    (ht : Fn0_d b A t) : Fw_env_d b A u n s i x t ↔ Senv_agree_d (kp_pair_l hKP) b g t := by
  have value v y (hv : M.mem v b) := (hg.2 v y).trans (or_congr Iff.rfl
    (and_congr Iff.rfl ((hf.2 v y).trans (and_iff_right (hb v hv)))))
  exact ⟨fun h v y hv => ⟨fun hgy => (h.2 v hv y (hG.output_mem_of_pairMember hgy)).mpr ((value v y hv).mp hgy),
    fun hty => (value v y hv).mpr ((h.2 v hv y (ht.bound_l hty).2).mp hty)⟩,
    fun h => ⟨ht, fun v hv y _ => (h v y hv).symm.trans (value v y hv)⟩⟩

variable (hKP : M.Models KP) in
set_predicate Fw_cert_d / fw_cert_m (ω A R J u a i s x n b l L F E C H t r) in M using hKP, hKP.1 :=
  ⟪n ∈ ω ∧ ssk_fn(n, A, s) ∧ ssk_pair(a, F, r) ∧ r ∈ l ∧ Fb_program_d(ω, b, l, L, F) ∧
    Fv_space_d(b, A, J, E) ∧ Fv_eval_d(b, A, R, E, l, L, F, C, H) ∧ Fw_env_d(b, A, u, n, s, i, x, t) ∧
      Fv_at_d(C, H, r, t)⟫

theorem fw_cert_delta_l {d} (ω A R J u a i s x n b l L F E C H t r : Term d) :
    (fw_cert_m ω A R J u a i s x n b l L F E C H t r).IsDelta0 :=
  .conj (.mem _ _) (.conj (fn0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (.mem _ _)
    (.conj (fb_program_delta_l ..) (.conj (fv_space_delta_l ..) (.conj (fv_eval_delta_l ..)
      (.conj (fw_env_delta_l ..) (fv_at_delta_l ..))))))))

variable (hKP : M.Models KP) in
set_predicate Fw_witness_d / fw_witness_m (ω A R J u a i s x) in M using hKP :=
  ⟪∃ n b l L F E C H t r, Fw_cert_d(ω, A, R, J, u, a, i, s, x, n, b, l, L, F, E, C, H, t, r)⟫

theorem Fw_cert_d.witness_l (hZF : M.Models ZF) {ω c A R J u a i s x n b l L F E C H t r : M.Domain}
    (hω : M.IsOmega ω) (hm : Smdl_d (kp_pair_l (ZF.modelsKP hZF)) c A R)
    (hJ : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω A J) (hu : M.mem u A) (hi : M.mem i ω) (hx : M.mem x A)
    (h : Fw_cert_d (ZF.modelsKP hZF) ω A R J u a i s x n b l L F E C H t r) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP hZF)) ω c A u a i s x := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨hn, hs, code, hr, program, space, ev, env, ht⟩ := h
  obtain ⟨hF, bound⟩ := program.read_l hZF hω
  have hE := (fv_space_l (ZF.modelsKP hZF) program.1 hJ).mp space
  obtain ⟨f, hf, fn⟩ := senv_fill_exists_l I hZF (fn0_function_l (ZF.modelsKP hZF) hs) hu
  obtain ⟨g, hg, gn⟩ := senv_update_exists_l I hZF fn hi hx
  obtain ⟨E₀, hE₀⟩ := ZF.exists_functionSpace hZF I ω A
  have same := ssat_spaces_l I hZF (R := R) hF bound hE₀ hE (hω.transitive (ZF.modelsKP hZF) b program.1) (fun _ h => h) hr
    ((hE₀ g).mpr gn) ((hE t).mpr (fn0_function_l (ZF.modelsKP hZF) env.1))
    ((fw_env_read_l (ZF.modelsKP hZF) (hω.transitive (ZF.modelsKP hZF) b program.1) hf hg gn env.1).mp env)
  exact ⟨n, f, g, hn, fn0_function_l (ZF.modelsKP hZF) hs, hf, hg,
    (satisfies_decode_l I hZF.1 hm ⟨code, hF, hr⟩ hE₀).mpr (same.mpr ((ev.truth_l hZF hω program hE hr).mp ht))⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 小 Skolem 壳的有界结构数据

运算闭性只检查已有的有限参数空间与选择图。枚举是实际双射图；其
有界公式能在传递源与背景之间直接读取，不诉诸外部基数正确性。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Sh_product_check_d / sh_product_m (P A B) in M satisfies sh_product_read_l :=
  ⟪(∀ p ∈ P, ∃ a ∈ A, ∃ b ∈ B, ssk_pair(p, a, b)) ∧
    ∀ a ∈ A, ∀ b ∈ B, ∃ p ∈ P, ssk_pair(p, a, b)⟫

theorem sh_product_delta_l {d} (P A B : Term d) : (sh_product_m P A B).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))

theorem sh_product_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (P A B : Term d) :
    Formula.satisfies ρ (sh_product_m P A B) ↔
      M.IsCartesianProduct (kp_pair_l hKP) (P.eval ρ) (A.eval ρ) (B.eval ρ) := by
  simp only [sh_product_read_l hKP.1, Sh_product_check_d]
  refine ⟨fun h p => ⟨h.1 p, ?_⟩, fun h => ⟨fun p hp => (h p).mp hp, ?_⟩⟩
  · rintro ⟨a, ha, b, hb, hp⟩
    obtain ⟨q, hq, code⟩ := h.2 a ha b hb
    exact kpair_unique_l M hKP.1 code hp ▸ hq
  · intro a ha b hb
    obtain ⟨p, hp⟩ := (kp_pair_l hKP).total a b
    exact ⟨p, (h p).mpr ⟨a, ha, b, hb, hp⟩, hp⟩

set_predicate Sh_bijection_check_d / sh_bijection_m (f A B) in M satisfies sh_bijection_read_l :=
  ⟪ssk_fn(A, B, f) ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ B, ssk_entry(a, x, f) → ssk_entry(b, x, f) → ssk_eq(a, b)) ∧
    ∀ x ∈ B, ∃ a ∈ A, ssk_entry(a, x, f)⟫

theorem sh_bijection_delta_l {d} (f A B : Term d) : (sh_bijection_m f A B).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom _ _ _))))))
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))))

theorem sh_bijection_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (f A B : Term d) :
    Formula.satisfies ρ (sh_bijection_m f A B) ↔
      M.IsSetBijectionFromTo (kp_pair_l hKP) (f.eval ρ) (A.eval ρ) (B.eval ρ) := by
  simp only [sh_bijection_read_l hKP.1, Sh_bijection_check_d]
  exact ⟨fun ⟨hf, hi, ho⟩ => ⟨⟨fn0_function_l hKP hf,
    fun a b x ha hb => hi a (hf.bound_l ha).1 b (hf.bound_l hb).1 x (hf.bound_l ha).2 ha hb⟩, ho⟩,
    fun hf => ⟨fn0_of_function_l hKP hf.1.1, fun a _ b _ x _ => hf.1.2 a b x, hf.2⟩⟩

set_predicate Sh_value_d / sh_value_m (ω J T D K B x) in M :=
  ⟪∃ n ∈ ω, ∃ s ∈ J, ∃ t ∈ T, ∃ p ∈ D, ssk_fn(n, B, s) ∧ ssk_pair(p, t, s) ∧ ssk_entry(p, x, K)⟫

theorem sh_value_delta_l {d} (ω J T D K B x : Term d) : (sh_value_m ω J T D K B x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (fn0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))))

set_predicate Sh_closed_check_d / sh_closed_m (ω A J T D K B) in M satisfies sh_closed_read_l :=
  ⟪∀ x ∈ A, Sh_value_d(ω, J, T, D, K, B, x) → x ∈ B⟫

theorem sh_closed_delta_l {d} (ω A J T D K B : Term d) : (sh_closed_m ω A J T D K B).IsDelta0 :=
  .forallMem _ (.imp (sh_value_delta_l ..) (.mem _ _))

theorem sh_closed_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (ω A J T D K B : Term d)
    (hJ : Fseq_space_d (kp_pair_l hKP) (ω.eval ρ) (A.eval ρ) (J.eval ρ))
    (hD : M.IsCartesianProduct (kp_pair_l hKP) (D.eval ρ) (T.eval ρ) (J.eval ρ))
    (hK : M.IsSetFunctionFromTo (kp_pair_l hKP) (K.eval ρ) (D.eval ρ) (A.eval ρ))
    (hB : M.MemberSubset (B.eval ρ) (A.eval ρ)) :
    Formula.satisfies ρ (sh_closed_m ω A J T D K B) ↔
      Fc_closed_d (kp_pair_l hKP) (ω.eval ρ) (T.eval ρ) (K.eval ρ) (B.eval ρ) := by
  simp only [sh_closed_read_l hKP.1, Sh_closed_check_d, Sh_value_d]
  refine ⟨fun h x hx => ?_, fun h x _ ⟨n, hn, s, _, t, ht, p, _, hs, hp, hx⟩ =>
    h x ⟨n, s, t, p, hn, fn0_function_l hKP hs, ht, hp, hx⟩⟩
  obtain ⟨n, s, t, p, hn, hs, ht, hp, hx⟩ := hx
  have hsJ := (hJ s).mpr ⟨n, hn, hs.mono_target_l _ hB⟩
  exact h x (hK.output_mem_of_pairMember hx)
    ⟨n, hn, s, hsJ, t, ht, p, (hD p).mpr ⟨t, ht, s, hsJ, hp⟩, fn0_of_function_l hKP hs, hp, hx⟩

variable (hKP : M.Models KP) in
set_predicate Sh_codes_check_d / sh_codes_m (ω C) in M using hKP, hKP.1 :=
  ⟪∀ a, a ∈ C ↔ ∃ b n L F r, Fb_program_d(ω, b, n, L, F) ∧ r ∈ n ∧ ssk_pair(a, F, r)⟫

set_predicate Sh_sequences_check_d / sh_sequences_m (ω A J) in M :=
  ⟪∀ s, s ∈ J ↔ ∃ n ∈ ω, ssk_fn(n, A, s)⟫

variable (hKP : M.Models KP) in
set_predicate Sh_choice_check_d / sh_choice_m (ω A R J u a i s x) in M using hKP :=
  ⟪Fw_witness_d(ω, A, R, J, u, a, i, s, x) ∨
    (∀ y ∈ A, ¬ Fw_witness_d(ω, A, R, J, u, a, i, s, y)) ∧ x = u⟫

variable (hKP : M.Models KP) in
set_predicate Sh_select_check_d / sh_select_m (ω A R u C J T D K) in M using hKP, hKP.1 :=
  ⟪∀ a ∈ C, ∀ i ∈ ω, ∀ t ∈ T, ∀ s ∈ J, ∀ p ∈ D, ∀ x ∈ A,
    ssk_pair(t, a, i) → ssk_pair(p, t, s) → ssk_entry(p, x, K) → Sh_choice_check_d(ω, A, R, J, u, a, i, s, x)⟫

variable (hKP : M.Models KP) in
set_predicate Sh_skolem_check_d / sh_skolem_m (ω A R u C J T D K) in M using hKP, hKP.1 :=
  ⟪u ∈ A ∧ Sh_codes_check_d(ω, C) ∧ Sh_sequences_check_d(ω, A, J) ∧
    Sh_product_check_d(T, C, ω) ∧ Sh_product_check_d(D, T, J) ∧ ssk_fn(D, A, K) ∧
    Sh_select_check_d(ω, A, R, u, C, J, T, D, K)⟫

def Sh_hull_d (hKP : M.Models KP) (Z ω A T K U N : M.Domain) : Prop :=
  M.MemberSubset U N ∧ M.MemberSubset N A ∧ Fc_closed_d (kp_pair_l hKP) ω T K N ∧
    ∀ B, M.mem B Z → M.MemberSubset U B → M.MemberSubset B A →
      Fc_closed_d (kp_pair_l hKP) ω T K B → M.MemberSubset N B

set_predicate Sh_hull_check_d / sh_hull_m (ω A J T D K U N) in M :=
  ⟪U ⊆ N ∧ N ⊆ A ∧ Sh_closed_check_d(ω, A, J, T, D, K, N) ∧
    ∀ B, U ⊆ B → B ⊆ A → Sh_closed_check_d(ω, A, J, T, D, K, B) → N ⊆ B⟫

variable (hKP : M.Models KP) in
set_predicate Sh_input_check_d / sh_input_m (ω A R U κ f) in M using hKP, hKP.1 satisfies sh_input_read_l :=
  ⟪KP.ord0_sat_l(κ) ∧ ω ⊆ κ ∧ U ⊆ A ∧ sh_bijection_sat_l(f, κ, U) ∧
    ∀ p ∈ R, ∃ a ∈ A, ∃ b ∈ A, ssk_pair(p, a, b)⟫

theorem sh_input_delta_l {d} (ω A R U κ f : Term d) : (sh_input_m ω A R U κ f).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (.atom _ _ _) (.conj (.atom _ _ _)
    (.conj (sh_bijection_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))))

theorem sh_input_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (ω A R U κ f : Term d) :
    Formula.satisfies ρ (sh_input_m ω A R U κ f) ↔
      M.IsOrdinal (κ.eval ρ) ∧ M.MemberSubset (ω.eval ρ) (κ.eval ρ) ∧ M.MemberSubset (U.eval ρ) (A.eval ρ) ∧
        M.IsSetBijectionFromTo (kp_pair_l hKP) (f.eval ρ) (κ.eval ρ) (U.eval ρ) ∧
          M.IsSetRelationOn (kp_pair_l hKP) (R.eval ρ) (A.eval ρ) := by
  simp only [sh_input_read_l hKP, Sh_input_check_d]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  apply and_congr_right; intro _; apply and_congr_right; intro _
  refine ⟨fun h => ⟨fun p hp => (h p hp).elim fun a ha => ha.2.elim fun b hb => ⟨a, b, hb.2⟩, ?_⟩, ?_⟩
  · rintro a b ⟨p, hp, hpr⟩
    obtain ⟨x, hx, y, hy, code⟩ := h p hpr
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M code hp
    exact ⟨hx, hy⟩
  · intro h p hp
    obtain ⟨a, b, code⟩ := h.1 p hp
    exact ⟨a, (h.2 a b ⟨p, code, hp⟩).1, b, (h.2 a b ⟨p, code, hp⟩).2, code⟩

def Sh_data_d (hKP : M.Models KP) (Z ω c A U κ : M.Domain) : Prop :=
  ∃ u C J T D K N f, M.mem u Z ∧ M.mem C Z ∧ M.mem J Z ∧ M.mem T Z ∧ M.mem D Z ∧ M.mem K Z ∧
    M.mem N Z ∧ M.mem f Z ∧ Ssk_d (kp_pair_l hKP) ω c A u C J T D K ∧
      Sh_hull_d hKP Z ω A T K U N ∧ M.IsSetBijectionFromTo (kp_pair_l hKP) f κ N

def Sh_source_d (hKP : M.Models KP) (ω Z : M.Domain) : Prop := ∀ c A R U κ f,
  M.mem A Z → M.mem R Z → M.mem U Z → M.mem κ Z → M.mem f Z → Smdl_d (kp_pair_l hKP) c A R →
    M.IsOrdinal κ → M.MemberSubset ω κ → M.MemberSubset U A →
      M.IsSetBijectionFromTo (kp_pair_l hKP) f κ U → Sh_data_d hKP Z ω c A U κ

variable (hKP : M.Models KP) in
set_predicate Sh_output_check_d / sh_output_m (ω A R U κ) in M using hKP, hKP.1 :=
  ⟪∃ u C J T D K N f,
    Sh_skolem_check_d(ω, A, R, u, C, J, T, D, K) ∧ Sh_hull_check_d(ω, A, J, T, D, K, U, N) ∧
      sh_bijection_sat_l(f, κ, N)⟫

variable (hKP : M.Models KP) in
set_predicate Sh_source_check_d / sh_source_m (ω) in M using hKP :=
  ⟪∀ A R U κ f, Sh_input_check_d(ω, A, R, U, κ, f) → Sh_output_check_d(ω, A, R, U, κ)⟫

end YesMetaZFC.SetTheory.Internal
