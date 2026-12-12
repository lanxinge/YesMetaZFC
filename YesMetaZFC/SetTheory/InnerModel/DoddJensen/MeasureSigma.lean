import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSuccessor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceSigma

/-! # 单测度迭代映射的带谓词 Σ₁ 初等性

一次取界容纳所有参数像和有限见证。原测度在原界上的迹及其常值像为译式
提供同一个谓词参数；见证在任一侧的界内即可用纯有界初等性传递。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

theorem dj_real_const_mem_l (Z : M.Models ZF) {D X U R c G p C T Y F x z y w : M.Domain}
    (hU : Sf_ultra_d X D U)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (hx : M.mem x X) (hz : M.mem z X)
    (rx : Dj_real_const_d D p F x y) (rz : Dj_real_const_d D p F z w) : M.mem x z ↔ M.mem y w := by
  obtain_dep ⟨b, hb, by'⟩ := rx
  obtain_dep ⟨e, he, ew⟩ := rz
  obtain ⟨hbc, hy⟩ := hF.function.bound_l by'
  obtain ⟨hec, hw⟩ := hF.function.bound_l ew
  exact (dj_const_const_l Z hr hU h hx hz hb he).symm.trans (hF.member b hbc e hec y hy w hw by' ew)

theorem dj_real_sigma_l (Z : M.Models ZF) {U a X D R c G p C T Y F V A c₀ R₀ c₁ R₁ : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (pred : Dj_collapse_pred_d U p F Y V) (cut : Ra_cut_d U X A)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (s₁ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₁ Y V R₁)
    {n} (φ : Formula 1 n) (hc : φ.FreeClosed) (dφ : Pr_sigma1_d φ)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) s₀.1.2.1) n)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₁) s₁.1.2.1) n)
    (images : ∀ i, Dj_real_const_d D p F (ρ.bound i).val (η.bound i).val) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tx := ja_value_trans_l K hX
  have cl := ja_value_closed_l K oa hX
  let r (i : Fin n) : Fin (n+2) := i.succ.succ
  let b : Term (n+2) := .bound 0
  let t : Term (n+2) := .bound 1
  obtain ⟨q, dq, cq, read⟩ := pr_trace_sigma_l I dφ hc r b t rfl rfl
  have common (L : List {x // M.mem x Y}) : ∃ ρ' η' : Env M (n+2),
      Pr_trace_env_d I (hs := s₀) r b t ρ ρ' ∧ Pr_trace_env_d I (hs := s₁) r b t η η' ∧
      (∀ y ∈ L, M.mem y.val (b.eval η')) ∧ (Formula.satisfies ρ' q ↔ Formula.satisfies η' q) ∧
      ∀ {x y}, M.mem x X → Dj_real_const_d D p F x y → (M.mem x (b.eval ρ') ↔ M.mem y (b.eval η')) := by
    let S : List {x // M.mem x Y} := List.append (List.ofFn η.bound) L
    obtain_dep ⟨B, W, hB, tb, _, hW, tw, bw, all⟩ := dj_real_cofinal_l Z oa hX hD hU hG h hr hF
      (fun i : Fin S.length => (S.get i).val) (fun i => (S.get i).property)
    have inside y (hy : y ∈ S) : M.mem y.val W := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
      exact all i
    have ey i := inside (η.bound i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have reflect {x y} (hx : M.mem x X) (hxy : Dj_real_const_d D p F x y) : M.mem x B ↔ M.mem y W :=
      dj_real_const_mem_l Z hU h hr hF hx hB hxy bw
    obtain_dep ⟨P, hp⟩ := ra_cut_exists_l k U B
    have hP := cl.2 B hB P hp
    obtain_dep ⟨Q, _, pq⟩ := dj_real_const_exists_l Z cl.1 hD hG h.map hF hP
    let ρ' : Env M (n+2) := ⟨Fin.cases B (Fin.cases P (fun i => (ρ.bound i).val)), fun _ => B⟩
    let η' : Env M (n+2) := ⟨Fin.cases W (Fin.cases Q (fun i => (η.bound i).val)), fun _ => W⟩
    have src : Pr_trace_env_d I (hs := s₀) r b t ρ ρ' := by
      refine ⟨tb, tx B hB, fun i => ⟨rfl, (reflect (ρ.bound i).property (images i)).mpr (ey i)⟩, ?_⟩
      intro x hx
      exact (((ra_cut_iff_l.mp cut) x).trans (and_iff_right (tx B hB x hx))).trans
        (((ra_cut_iff_l.mp hp) x).trans (and_iff_right hx)).symm
    have dst : Pr_trace_env_d I (hs := s₁) r b t η η' :=
      ⟨tw, hF.transitive W hW, fun i => ⟨rfl, ey i⟩,
        fun x hx => dj_real_trace_l Z oa hX hD hU hG h hr hF pred bw pq hp hx⟩
    exact ⟨ρ', η', src, dst, fun y hy => inside y (List.mem_append_right _ hy),
      dj_real_const_delta_l Z oa hX hD hU hG h hr hF dq cq ρ' η'
        (Fin.cases hB (Fin.cases hP (fun i => (ρ.bound i).property))) (Fin.cases bw (Fin.cases pq images)),
      reflect⟩
  constructor
  · intro sat
    obtain ⟨L, hs⟩ := (read k s₀ tx ρ).2 sat
    have ex (x : {x // M.mem x X}) := dj_real_const_exists_l Z cl.1 hD hG h.map hF x.property
    let image (x : {x // M.mem x X}) : {x // M.mem x Y} := ⟨Classical.choose (ex x), (Classical.choose_spec (ex x)).1⟩
    obtain ⟨ρ', η', src, dst, inside, eq, reflect⟩ := common (L.map image)
    apply (read k s₁ hF.transitive η).1 η' dst
    exact eq.mp (hs ρ' src fun x hx => (reflect x.property (Classical.choose_spec (ex x)).2).mpr
      (inside (image x) (List.mem_map_of_mem hx)))
  · intro sat
    obtain ⟨L, hs⟩ := (read k s₁ hF.transitive η).2 sat
    obtain ⟨ρ', η', src, dst, inside, eq, _⟩ := common L
    exact (read k s₀ tx ρ).1 ρ' src (eq.mpr (hs η' dst inside))

/-- 原谓词取实际源载体上的限制，目标谓词由同一商的坍塌给出。 -/
theorem dj_real_sigma_emb_l (Z : M.Models ZF) {U a X D R c G p C T Y F V A j : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) (hF : Wc_iso_d C T Y F)
    (pred : Dj_collapse_pred_d U p F Y V) (cut : Ra_cut_d U X A)
    (hj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y)
    (graph : ∀ x y, Rd_entry_d x y j → Dj_real_const_d D p F x y) :
    Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) X A Y V j := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨y, hy, _⟩ := hj.1.2.2 D hD
  obtain_dep ⟨c₀, R₀, s₀⟩ := spred_exists_l I Z ⟨D, hD⟩ (fun x hx => (cut.1 x hx).1)
  obtain_dep ⟨c₁, R₁, s₁⟩ := spred_exists_l I Z ⟨y, hy⟩ (fun x hx => ((pred x).mp hx).1)
  exact ⟨c₀, R₀, c₁, R₁, s₀, s₁, hj, fun φ hc dφ ρ η rp =>
    dj_real_sigma_l Z oa hX hD hU hG h hr hF pred cut s₀ s₁ φ hc dφ ρ η (fun i => graph _ _ (rp i))⟩

end YesMetaZFC.SetTheory.InnerModel
