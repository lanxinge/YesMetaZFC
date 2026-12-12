import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreParameter

/-! # 纯 Jensen 层的第一层健全性

在高度和标准参数均已固定后，逆坍塌是原层到自身的 Σ₁ 初等图。它的不动点
形成同一规范 Skolem 图的闭壳，因而包含最小壳。再由逆坍塌的实际值域和单射性，
得到整个原层逐点固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem spred_fixed_rud_l (k : M.Models KP) {c C A R j Q : M.Domain}
    (hs : Spred_d (kp_pair_l k) c C A R) (emb : Spred_s1map_d (kp_pair_l k) c R c R j hs.1 hs.1)
    (tr : M.TransitiveSet C) (cl : Rd_closed_d C)
    (mem : ∀ x, M.mem x Q ↔ M.mem x C ∧ Rd_entry_d x x j) : Rd_closed_d Q := by
  let I := kp_pair_l k
  intro f x y z hx hy hz v val
  obtain ⟨xC, xx⟩ := (mem x).mp hx
  obtain ⟨yC, yy⟩ := (mem y).mp hy
  obtain ⟨zC, zz⟩ := (mem z).mp hz
  have vC := cl f x y z xC yC zC v val
  obtain_dep ⟨w, _, vw⟩ := emb.inject.1.2.2 v vC
  let ρ : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => z)), fun _ => x⟩
  let q := (jc_rud_s f).code.erase
  have sat t : Formula.satisfies (ρ.push t) q ↔ Rd_fun_d f x y z t := by
    simp only [q, jc_rud_s, schema_read, rd_graph_sat_l k]
    rfl
  have image : ∀ i, M.PairMember I ((ρ.push v).bound i) ((ρ.push w).bound i) j :=
    Fin.cases vw (Fin.cases xx (Fin.cases yy (fun _ => zz)))
  have h := spred_s1_delta_l I k hs hs emb tr tr (jc_rud_s f).delta0 (jc_rud_s f).code.closed
    (ρ.push v) (ρ.push w) image
  have e := rd_fun_unique_l k.1 val ((sat w).mp (h.mp ((sat v).mpr val)))
  exact (mem v).mpr ⟨vC, e.symm ▸ vw⟩

/-- 第一核与原结构相同时，固定标准参数即强制整个逆坍塌为恒等图。 -/
theorem Ra_c1_d.self_sound_l (Z : M.Models ZF) {ω A α c C R ρ p H j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H C A j b) (pp : Rd_entry_d p p j) :
    H = C ∧ ∀ x, M.mem x C → Rd_entry_d x x j := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨d, S, d', S', hS, hS', emb⟩ := h.embedding
  obtain ⟨ed, es⟩ := spred_unique_l I Z.1 hS hs
  obtain ⟨ed', es'⟩ := spred_unique_l I Z.1 hS' hs
  subst d
  subst S
  subst d'
  subst S'
  obtain_dep ⟨T, β, L, ht, ob, hL, hull⟩ := h.hull
  let ψ : Delta0UnarySchema 1 := {
    code := closedₛ rd_entry0_m .newest .newest (.bound 1)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let σ : Env M 1 := ⟨fun _ => j, fun _ => p⟩
  obtain_dep ⟨Q, q⟩ := KP.separation_exists_d k ψ σ C
  have mem x : M.mem x Q ↔ M.mem x C ∧ Rd_entry_d x x j :=
    (q x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l k.1 ..)
  have fix {x} (hx : M.mem x Q) := ((mem x).mp hx).2
  have sub : M.MemberSubset Q C := fun x hx => ((mem x).mp hx).1
  have low : M.MemberSubset ρ Q := fun x hx => (mem x).mpr
    ⟨emb.inject.1.input_mem_of_pairMember (h.fixed x hx), h.fixed x hx⟩
  have pq : M.mem p Q := (mem p).mpr ⟨emb.inject.1.input_mem_of_pairMember pp, pp⟩
  have nt : M.MemberSubset ω Q := fun x hx => low x (ja_pr1_omega_l Z hw oa hC hρ x hx)
  have tr := ja_value_trans_l K hC
  have cl := spred_fixed_rud_l k hs emb tr (ja_value_closed_l K oa hC).1 mem
  have fixed_closed : Ra_sw_closed_d k ω A C L Q := by
    refine ⟨sub, ?_⟩
    intro u uq a n F r ha i iw e ew s fn x xC val
    have aQ := rd_sformula_mem_l Z hw cl nt ha.1
    have iQ := nt i iw
    have sQ := rd_finite_seq_mem_l Z hw cl uq ew fn
    obtain_dep ⟨y, yC, xy⟩ := emb.inject.1.2.2 x xC
    let x' : {v // M.mem v C} := ⟨x, xC⟩
    let y' : {v // M.mem v C} := ⟨y, yC⟩
    let ρ₀ : Env (smdl_structure_l I (R := R) hs.1.2.1) 4 := ⟨fun k =>
      [⟨u, sub u uq⟩, ⟨a, sub a aQ⟩, ⟨i, sub i iQ⟩, ⟨s, sub s sQ⟩].get k, fun _ => x'⟩
    have image : ∀ k, M.PairMember I ((ρ₀.push x').bound k).val ((ρ₀.push y').bound k).val j :=
      Fin.cases xy (Fin.cases (fix uq) (Fin.cases (fix aQ) (Fin.cases (fix iQ) (Fin.cases (fix sQ) (fun k => k.elim0)))))
    have h₀ := (pr_skw_read_l Z oa hC ob hL hs (fun _ _ => Iff.rfl) (ρ₀.push x')).mpr val
    have h₁ := (emb.source _ pr_skw_closed_l pr_skw_sigma1_l (ρ₀.push x') (ρ₀.push y') image).mp h₀
    have sk := ja_skw_l Z hw oa hC hs (fun _ _ => Iff.rfl) ρ₀ ha iw
    obtain_dep ⟨z, _, unique⟩ := sk.2 ⟨x', sk.1 x' h₀⟩
    have eq : y = x := congrArg Subtype.val ((unique y' h₁).trans (unique x' h₀).symm)
    exact (mem x).mpr ⟨xC, eq ▸ xy⟩
  have hQ := hull.2.2 Q (fun x hx => ((ht x).mp hx).elim (low x) (fun e => e.symm ▸ pq)) fixed_closed
  have all x (hx : M.mem x C) : Rd_entry_d x x j := by
    obtain_dep ⟨y, yH, xy⟩ := h.range.1.1.2.2 x hx
    have e := h.range.1.2 x y y xy (fix (hQ y yH))
    exact e.symm ▸ xy
  exact ⟨Z.1.eq_of_same_members H C fun x => ⟨hull.2.1.1 x,
    fun hx => h.range.1.1.output_mem_of_pairMember (all x hx)⟩, all⟩

/-- 纯 J 的第一规范 Skolem 壳穷尽原层，且逆坍塌逐点为恒等。 -/
theorem Ra_c1_d.empty_sound_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (empty : ∀ x, ¬ M.mem x A)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p) (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) :
    b = α ∧ B = C ∧ D = A ∧ H = C ∧ (∀ x, M.mem x C → Rd_entry_d x x j) := by
  obtain ⟨be, ce⟩ := h.empty_height_l Z hw oa hC hs empty hp
  have de := h.empty_mark_l (ZF.modelsKP Z) empty
  have pp := h.empty_p1_fixed_l Z hw oa hC hs empty hp
  subst B
  subst D
  exact ⟨be, rfl, rfl, h.self_sound_l Z hw oa hC hs hp.1 pp⟩

/-- 非空 (J_α) 的第一核、标准参数和恒等逆图一并取到。 -/
theorem ja_empty_sound_l (Z : M.Models ZF) {ω A α c C R : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (empty : ∀ x, ¬ M.mem x A) :
    ∃ ρ p j, Ra_p1_d (ZF.modelsKP Z) ω c C ρ p ∧ Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p C C A j α ∧
      (∀ x, M.mem x C → Rd_entry_d x x j) := by
  obtain_dep ⟨ρ, p, hp, sub⟩ := ja_p1_exists_l Z hw oa hC hs (fun _ _ => Iff.rfl)
  obtain_dep ⟨H, B, D, j, b, h⟩ := hp.core_l Z hw oa hC hs sub
  obtain ⟨rfl, rfl, rfl, rfl, fix⟩ := h.empty_sound_l Z hw oa hC hs empty hp
  exact ⟨ρ, p, j, hp, h, fix⟩

end YesMetaZFC.SetTheory.InnerModel
