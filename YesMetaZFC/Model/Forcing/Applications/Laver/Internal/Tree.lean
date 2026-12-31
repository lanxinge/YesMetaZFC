import YesMetaZFC.Model.Forcing.Truth.Definability
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Ideal.Syntax
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.IndexedChoice
import YesMetaZFC.SetTheory.RelationChain

/-! # 地模型中的理想 Laver 树。只保留从树干开始的锥。 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable (I : kpair_convention_l.Interpretation M)

set_predicate Lt_tree_d / lt_tree_m (ω J F T s) in M using I :=
  ⟪s ∈ T ∧ T ⊆ F ∧ (∀ t ∈ T, s ⊆ t) ∧
    (∀ t ∈ T, ∀ u ∈ F, s ⊆ u → u ⊆ t → u ∈ T) ∧
    ∀ t ∈ T, ∀ A ∈ J, ∃ k ∈ ω, k ∉ A ∧ ∃ u ∈ T, fseq_end_sat_l(ω, u, t, k)⟫

set_predicate Lt_at_d[M] / lt_at_m (T s) in M :=
  ⟪s ∈ T ∧ ∀ t ∈ T, s ⊆ t⟫

structure Site (ω J F B : M.Domain) : Prop where
  zfc : M.Models ZFC
  nat : M.IsOmega ω
  ideal : Ideal.Id_ideal_d ω J
  free : Ideal.Id_nonprincipal_d ω J
  seq : Fseq_space_d I ω ω F
  trees : ∀ T, M.mem T B ↔ ∃ s, Lt_tree_d I ω J F T s

variable {I} {ω J F B : M.Domain} (L : Site I ω J F B)

theoremₛ site_exists_l (Z : M.Models ZFC) (I : kpair_convention_l.Interpretation M)
    (o : M.IsOmega ω) (j : Ideal.Id_ideal_d ω J) (n : Ideal.Id_nonprincipal_d ω J) :
    ∃ F B, Site I ω J F B := by
  have z := ZFC.models_zf_l Z
  obtain ⟨F, f⟩ := ZF.fseq_space_exists_l I z o ω
  obtainₛ B, b := ⟪T ∈ 𝒫(F) | ∃ s, Lt_tree_d(ω, J, F, T, s)⟫ using I
  refine ⟨F, B, Z, o, j, n, f, fun T => (b T).trans ?_⟩
  exact ⟨And.right, fun ⟨s, a⟩ => ⟨a.2.1, s, a⟩⟩

theoremₛ sub_refl_l (a : M.Domain) : a ⊑ a := fun _ h => h
theoremₛ sub_trans_l {a b c : M.Domain} (h : a ⊑ b) (k : b ⊑ c) : a ⊑ c :=
  fun i hi => k i (h i hi)
theoremₛ sub_eq_l (E : Extensional M) {a b : M.Domain} (h : a ⊑ b) (k : b ⊑ a) : a = b :=
  E.eq_of_same_members a b (fun i => ⟨h i, k i⟩)
theoremₛ at_unique_l (E : Extensional M) {P s t} (a : Lt_at_d M P s) (b : Lt_at_d M P t) : s = t :=
  sub_eq_l E (a.2 _ b.1) (b.2 _ a.1)

namespace Site
include L
theorem zf : M.Models ZF := ZFC.models_zf_l L.zfc
theorem kp : M.Models KP := ZF.modelsKP L.zf
theorem ext : Extensional M := L.zfc.1
theorem ord : M.IsOrdinal ω := L.nat.isOrdinal L.kp

theoremₛ at_l {P} (p : M.mem P B) : ∃ s, Lt_at_d M P s := by
  obtain ⟨s, h⟩ := (L.trees _).mp p
  exact ⟨s, h.1, h.2.2.1⟩

theoremₛ data_l {P s} (p : M.mem P B) (a : Lt_at_d M P s) : Lt_tree_d I ω J F P s := by
  obtain ⟨t, h⟩ := (L.trees _).mp p
  exact at_unique_l L.ext (s := t) ⟨h.1, h.2.2.1⟩ a ▸ h

theoremₛ node_l {P t} (p : M.mem P B) (m : M.mem t P) : M.mem t F := by
  obtain ⟨s, h⟩ := (L.trees _).mp p
  exact h.2.1 _ m

theoremₛ split_l {P t A} (p : M.mem P B) (m : M.mem t P) (a : M.mem A J) :
    ∃ k, M.mem k ω ∧ ¬M.mem k A ∧ ∃ u, M.mem u P ∧ Fseq_end_d I ω u t k := by
  obtain ⟨s, h⟩ := (L.trees _).mp p
  exact h.2.2.2.2 _ m A a

theoremₛ append_l {s k} (h : M.mem s F) (a : M.mem k ω) :
    ∃ t, M.mem t F ∧ Fseq_end_d I ω t s k := by
  obtain ⟨n, m, f⟩ := (L.seq s).mp h
  obtain ⟨j, t, u, g, v⟩ := ZF.fseq_end_exists_l I L.zf L.nat m f a
  exact ⟨t, (L.seq _).mpr ⟨j, u, g⟩, v⟩

theoremₛ full_l : M.mem F B := by
  obtain ⟨e, he, hw⟩ := L.nat.1.1
  have em : M.mem e F := (L.seq e).mpr ⟨e, hw,
    ⟨⟨fun x m => (he x m).elim, fun _ _ _ a => (a.elim fun x h => he x h.2).elim⟩,
      fun i => ⟨fun m => (he i m).elim, fun ⟨_, x, _, m⟩ => (he x m).elim⟩,
      fun i m => (he i m).elim⟩⟩
  apply (L.trees _).mpr
  refine ⟨e, em, sub_refl_l _, fun _ _ x m => (he x m).elim, fun _ _ _ m _ _ => m, ?_⟩
  intro t ht A ha
  apply Classical.byContradiction
  intro bad
  apply L.ideal.2
  apply L.ideal.1.2.2.1 A ω ha
  exact fun k hk => Classical.byContradiction fun n => bad ⟨k, hk, n, L.append_l ht hk⟩

theoremₛ cut_l {P s} (p : M.mem P B) (m : M.mem s P) :
    ∃ Q, M.mem Q B ∧ Lt_at_d M Q s ∧ ∀ t, M.mem t Q ↔ M.mem t P ∧ s ⊑ t := by
  have z := L.zf
  letₛ Q := ⟪t ∈ P | s ⊆ t⟫
  obtain ⟨a, h⟩ := (L.trees _).mp p
  have x := (hQ s).mpr ⟨m, sub_refl_l _⟩
  have r : Lt_at_d M Q s := ⟨x, fun t ht => ((hQ t).mp ht).2⟩
  refine ⟨Q, (L.trees _).mpr ⟨s, x, fun t g => h.2.1 _ ((hQ t).mp g).1, r.2, ?_, ?_⟩, r, hQ⟩
  · intro t g u n l e
    exact (hQ u).mpr ⟨h.2.2.2.1 t ((hQ t).mp g).1 u n (sub_trans_l (h.2.2.1 s m) l) e, l⟩
  · intro t g A n
    obtain ⟨b, c⟩ := (hQ t).mp g
    obtain ⟨k, d, v, u, y, w⟩ := L.split_l p b n
    exact ⟨k, d, v, u, (hQ u).mpr ⟨y, sub_trans_l c (w.subset_l I)⟩, w⟩

end Site

end YesMetaZFC.Model.Forcing.Internal.Laver
