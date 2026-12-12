import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDeltaCompile
import YesMetaZFC.Model.SetTheory.ProjectTarski

/-! # 带谓词初等性的见证判据

有界量词的反例也作为存在见证处理。同一判据适用于规范壳与第一主码回拉的像。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem pr_base_model_l (k : M.Models KP) {c H D S : M.Domain}
    (hs : Spred_d (kp_pair_l k) c H D S) (ne : Nonempty {x // M.mem x H}) {n}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := S) hs.1.2.1) n) (p : Formula 1 n) :
    Formula.satisfies ρ (pr_base_m p) ↔ Formula.satisfies (⟨ρ.bound, ρ.free⟩ : Env (rt_model_l H ne) n) p := by
  exact (spred_core_sat_l _ k hs ne (source_core_l p) ⟨ρ.bound, ρ.free⟩).trans (source_core_sat_l p _)

/-- 子结构对原层中的 Σ₁ 见证闭合，则实际包含保持全部带谓词 Σ₁ 公式。 -/
theorem spred_s1sub_of_witness_l (k : M.Models KP) {c C A R d H S : M.Domain}
    (hs : Spred_d (kp_pair_l k) c C A R) (sub : Ssub_d (kp_pair_l k) c d C R H S)
    (witness : ∀ {n} {p : Formula 1 (n+1)}, Pr_sigma1_d p → p.FreeClosed →
      ∀ η : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) n,
        (∀ i, M.mem (η.bound i).val H) → (∃ x, Formula.satisfies (η.push x) p) →
        ∃ x, M.mem x.val H ∧ Formula.satisfies (η.push x) p) :
    Spred_s1sub_d (kp_pair_l k) sub := by
  let I := kp_pair_l k
  obtain ⟨D, ht, trace⟩ := spred_sub_l I k hs sub
  have neH : Nonempty {x // M.mem x H} := sub.target.2.1.elim (fun x hx => ⟨⟨x,hx⟩⟩)
  have neC : Nonempty {x // M.mem x C} := sub.source.2.1.elim (fun x hx => ⟨⟨x,hx⟩⟩)
  let X := smdl_structure_l I (R := S) sub.target.2.1
  let Y := smdl_structure_l I (R := R) sub.source.2.1
  let into (x : X.Domain) : Y.Domain := ⟨x.val, sub.subset x.val x.property⟩
  have pull {n} {p : Formula 1 (n+1)} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
      (ρ : Env X n) (η : Env Y n) (eq : ∀ j, (ρ.bound j).val = (η.bound j).val)
      (hex : ∃ x : Y.Domain, Formula.satisfies (η.push x) p) :
      ∃ x : X.Domain, ∃ y : Y.Domain, x.val = y.val ∧ Formula.satisfies (η.push y) p := by
    obtain_dep ⟨y, hy, sat⟩ := witness hp cp η
      (fun j => eq j ▸ (ρ.bound j).property) hex
    exact ⟨⟨y.val, hy⟩, y, rfl, sat⟩
  have term {n} (ρ : Env X n) (η : Env Y n) (eq : ∀ j, (ρ.bound j).val = (η.bound j).val)
      (s : Term n) (cs : s.freeSupport = []) : (s.eval ρ).val = (s.eval η).val := by
    cases s with
    | bound j => exact eq j
    | free j => cases cs
  have pure {n} {p : Formula 1 n} (dp : p.IsDelta0) (cp : p.FreeClosed) (ρ : Env X n) (η : Env Y n)
      (eq : ∀ j, (ρ.bound j).val = (η.bound j).val) :
      Formula.satisfies ρ (pr_base_m p) ↔ Formula.satisfies η (pr_base_m p) := by
    refine (pr_base_model_l k ht neH ρ p).trans (Iff.trans ?_ (pr_base_model_l k hs neC η p).symm)
    refine pc_tarski_delta_l (M := rt_model_l H neH) (N := rt_model_l C neC)
      (fun x y => x.val = y.val) (fun x => ⟨into x, rfl⟩) ?_ ?_ dp cp _ _ eq
    · intro x y a b hx hy
      change M.mem x.val y.val ↔ M.mem a.val b.val
      rw [hx, hy]
    · intro n q dq cq σ τ e ex
      let σ' : Env X n := ⟨σ.bound, σ.free⟩
      let τ' : Env Y n := ⟨τ.bound, τ.free⟩
      have read (y : Y.Domain) := pr_base_model_l k hs neC (τ'.push y) q
      obtain_dep ⟨x, y, xy, sat⟩ := pull (.bounded (.pure dq)) (pr_base_closed_l q cq) σ' τ' e
        (ex.imp fun y => (read y).mpr)
      exact ⟨x, y, xy, (read y).mp sat⟩
  have bounded {n} {p : Formula 1 n} (dp : Pr_delta_d p) (cp : p.FreeClosed)
      (ρ : Env X n) (η : Env Y n) (eq : ∀ j, (ρ.bound j).val = (η.bound j).val) :
      Formula.satisfies ρ p ↔ Formula.satisfies η p := by
    induction dp with
    | pure dp => balance [pure, pr_base_closed_inv_l]
    | predicate s =>
      have t := term ρ η eq s cp.1
      rw [Formula.satisfies_mem_iff, Formula.satisfies_mem_iff]
      change M.PairMember I (s.eval ρ).val (s.eval ρ).val S ↔ M.PairMember I (s.eval η).val (s.eval η).val R
      rw [(spred_read_l I k ht (s.eval ρ).val (s.eval ρ).val).1, (spred_read_l I k hs (s.eval η).val (s.eval η).val).1]
      rw [trace (s.eval ρ).val, and_iff_right (s.eval ρ).property, t]
    | member s t =>
      rw [pr_mem_sat_l I k ht, pr_mem_sat_l I k hs, term ρ η eq s cp.1.1, term ρ η eq t cp.1.2]
    | neg dp ih => simpa only [Formula.satisfies_neg_iff] using not_congr (ih cp ρ η eq)
    | conj dp ep ih jh => simpa only [Formula.satisfies_conj_iff] using and_congr (ih cp.1 ρ η eq) (jh cp.2 ρ η eq)
    | disj dp ep ih jh => simpa only [Formula.satisfies_disj_iff] using or_congr (ih cp.1 ρ η eq) (jh cp.2 ρ η eq)
    | imp dp ep ih jh => simpa only [Formula.satisfies_imp_iff] using imp_congr (ih cp.1 ρ η eq) (jh cp.2 ρ η eq)
    | iff dp ep ih jh => simpa only [Formula.satisfies_iff_iff] using iff_congr (ih cp.1 ρ η eq) (jh cp.2 ρ η eq)
    | @all n s p dp ih =>
      have cs : s.freeSupport = [] := by simpa only [Definitional.Term.freeSupport_weaken] using cp.1.1.2
      have st := term ρ η eq s cs
      rw [pr_all_sat_l I k ht, pr_all_sat_l I k hs]
      constructor
      · intro h y hy
        apply Classical.byContradiction
        intro no
        let q : Formula 1 (n+1) := .conj (pr_mem_m .newest s.weaken) (.neg p)
        have read v : Formula.satisfies (η.push v) q ↔ M.mem v.val (s.eval η).val ∧ ¬ Formula.satisfies (η.push v) p := by
          simp only [q, Formula.satisfies_conj_iff, pr_mem_sat_l I k hs, Formula.satisfies_neg_iff,
            Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
        obtain_dep ⟨x, v, xv, hv⟩ := pull (p := q) (.bounded (.conj (.member ..) (.neg dp)))
          ⟨pr_mem_closed_l _ _ rfl (by simpa using cs), cp.2⟩ ρ η eq ⟨y, (read y).mpr ⟨hy, no⟩⟩
        obtain ⟨vs, nv⟩ := (read v).mp hv
        exact nv ((ih cp.2 (ρ.push x) (η.push v) (Fin.cases xv eq)).mp (h x (st.symm ▸ xv.symm ▸ vs)))
      · intro h x hx
        exact (ih cp.2 (ρ.push x) (η.push (into x)) (Fin.cases rfl eq)).mpr (h (into x) (st ▸ hx))
    | @some n s p dp ih =>
      have cs : s.freeSupport = [] := by simpa only [Definitional.Term.freeSupport_weaken] using cp.1.1.2
      have st := term ρ η eq s cs
      simp only [pr_some_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, pr_mem_sat_l I k ht,
        pr_mem_sat_l I k hs, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
      constructor
      · rintro ⟨x, hx, sat⟩
        exact ⟨into x, st ▸ hx, (ih cp.2 (ρ.push x) (η.push (into x)) (Fin.cases rfl eq)).mp sat⟩
      · intro ex
        let q : Formula 1 (n+1) := .conj (pr_mem_m .newest s.weaken) p
        have read y : Formula.satisfies (η.push y) q ↔ M.mem y.val (s.eval η).val ∧ Formula.satisfies (η.push y) p := by
          simp only [q, Formula.satisfies_conj_iff, pr_mem_sat_l I k hs, Definitional.Term.eval_weaken,
            Definitional.Term.eval_newest]
        obtain_dep ⟨x, y, xy, hy⟩ := pull (p := q) (.bounded (.conj (.member ..) dp))
          ⟨pr_mem_closed_l _ _ rfl (by simpa using cs), cp.2⟩ ρ η eq (ex.imp fun y => (read y).mpr)
        obtain ⟨ys, sat⟩ := (read y).mp hy
        exact ⟨x, st.symm ▸ xy.symm ▸ ys, (ih cp.2 (ρ.push x) (η.push y) (Fin.cases xy eq)).mpr sat⟩
  have elementary {n} {p : Formula 1 n} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
      (ρ : Env X n) (η : Env Y n) (eq : ∀ j, (ρ.bound j).val = (η.bound j).val) :
      Formula.satisfies ρ p ↔ Formula.satisfies η p := by
    induction hp with
    | bounded dp => balance [bounded]
    | existsE hp ih =>
      rw [Formula.satisfies_exists_iff, Formula.satisfies_exists_iff]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨into x, (ih cp (ρ.push x) (η.push (into x)) (Fin.cases rfl eq)).mp hx⟩
      · intro h
        obtain_dep ⟨x, y, xy, hy⟩ := pull hp cp ρ η eq h
        exact ⟨x, (ih cp (ρ.push x) (η.push y) (Fin.cases xy eq)).mpr hy⟩
  exact ⟨fun p cp hp η ρ eq => (elementary hp cp ρ η (fun j => (eq j).symm)).symm⟩

/-- 实际嵌入的像若对 Σ₁ 见证闭合，则同一张图是 Σ₁ 初等图。 -/
theorem spred_s1map_of_witness_l (Z : M.Models ZF) {ω c X A R d Y B S j : M.Domain}
    (hw : M.IsOmega ω) (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y)
    (atoms : ∀ a b x y, Rd_entry_d a x j → Rd_entry_d b y j → (Rd_entry_d a b R ↔ Rd_entry_d x y S))
    (witness : ∀ {n} {p : Formula 1 (n+1)}, Pr_sigma1_d p → p.FreeClosed →
      ∀ η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sy.1.2.1) n,
        (∀ i, ∃ a, Rd_entry_d a (η.bound i).val j) → (∃ x, Formula.satisfies (η.push x) p) →
        ∃ x, (∃ a, Rd_entry_d a x.val j) ∧ Formula.satisfies (η.push x) p) :
    Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1 := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D,range⟩ := ZF.exists_range_of_setFunction Z I f.1.1 f.1.2.1
  have subD x (hx : M.mem x D) := ((range x).mp hx).elim fun _ => f.1.output_mem_of_pairMember
  have neD : ∃ x, M.mem x D := by
    obtain ⟨a,aX⟩ := sx.1.2.1
    obtain_dep ⟨x,_,ax⟩ := f.1.2.2 a aX
    exact ⟨x,(range x).mpr ⟨a,ax⟩⟩
  obtain_dep ⟨e,T,sub⟩ := smdl_substructure_l I Z sy.1 subD neD
  obtain_dep ⟨E,se,_⟩ := spred_sub_l I k sy sub
  have onto : M.IsSetBijectionFromTo I j X D :=
    ⟨⟨⟨f.1.1,f.1.2.1,fun a ha => (f.1.2.2 a ha).imp fun x hx => ⟨(range x).mpr ⟨a,hx.2⟩,hx.2⟩⟩,f.2⟩,
      fun x hx => ((range x).mp hx).imp fun a ax => ⟨f.1.input_mem_of_pairMember ax,ax⟩⟩
  have iso := smap_of_iso_l I Z hw sx.1 sub.target onto (fun a b x y ax by' =>
    (atoms a b x y ax by').trans ((sub.relation x y).trans
      ((and_iff_right (onto.1.1.output_mem_of_pairMember ax)).trans (and_iff_right (onto.1.1.output_mem_of_pairMember by')))).symm)
  have elem := spred_s1sub_of_witness_l k sy sub (fun hp cp η inside ex =>
    (witness hp cp η (fun i => (range _).mp (inside i)) ex).imp fun x hx => ⟨(range x.val).mpr hx.1,hx.2⟩)
  refine ⟨f,fun p cp hp ρ η same => ?_⟩
  obtain ⟨x,xD⟩ := neD
  let ξ : Env (smdl_structure_l I (R := T) se.1.2.1) _ :=
    ⟨fun i => ⟨(η.bound i).val,onto.1.1.output_mem_of_pairMember (same i)⟩,fun _ => ⟨x,xD⟩⟩
  exact (smap_source_l I Z hw sx.1 se.1 iso p cp ρ ξ same).trans
    ((elem.source p cp hp ⟨η.bound,η.free⟩ ⟨ξ.bound,ξ.free⟩ (fun _ => rfl)).symm)

end YesMetaZFC.SetTheory.InnerModel
