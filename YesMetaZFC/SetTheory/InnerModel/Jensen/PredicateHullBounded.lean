import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration

/-! # 规范壳中的有界见证和子层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α C κ q H B D j b : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Ra_c1_d
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α C)
  (h : Ra_c1_d k ω A α C κ q H B D j b)
include hw oa lev h

/-- 允许要求见证属于谓词。谓词直接在壳的语言中判读，无需把它当成层内参数。 -/
theoremₛ witness_l {n} (φ : Delta0UnarySchema n) (ρ : Env M n) (inside : ∀ i, M.mem (ρ.bound i) H)
    {x} (xc : M.mem x C) (val : φ.toUnarySchema.denote ρ x) :
    ∃ y, M.mem y H ∧ (M.mem x A → M.mem y A) ∧ φ.toUnarySchema.denote ρ y := by
  obtain_dep ⟨_, _, _, R, _, hs, _⟩ := h.embedding
  obtain_dep ⟨T, β, L, seed, ob, order, hull⟩ := h.hull
  have qh := hull.1 q ((seed q).mpr (.inr rfl))
  have inc := hull.2.1.1
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i, inc _ (inside i)⟩, fun _ => ⟨q, inc q qh⟩⟩
  have read (y : {x // M.mem x C}) : Formula.satisfies (η.push y) (pr_base_m φ.code.erase) ↔
      φ.toUnarySchema.denote ρ y.val := by
    rw [pr_base_sat_l I k hs (ja_value_trans_l K lev) _ _ φ.delta0, UnarySchema.denote_iff]
    exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))
  by_cases need : M.mem x A
  · have test (y : {z // M.mem z C}) :
        Formula.satisfies (η.push y) (.mem .newest .newest) ↔ M.mem y.val A := by
      rw [Formula.satisfies_mem_iff]
      exact (spred_read_l I k hs y.val y.val).1
    obtain_dep ⟨y, yh, sat⟩ := hull.2.1.host_witness_l Z hw oa lev ob order hs (fun _ _ => Iff.rfl) qh
      (.bounded (.conj (.predicate .newest) (.pure φ.delta0)))
      ⟨⟨rfl, rfl⟩, pr_base_closed_l _ φ.code.closed⟩ η inside
      ⟨⟨x, xc⟩, (Formula.satisfies_conj_iff ..).mpr ⟨(test ⟨x, xc⟩).mpr need, (read ⟨x, xc⟩).mpr val⟩⟩
    obtain ⟨pos, value⟩ := (Formula.satisfies_conj_iff ..).mp sat
    exact ⟨y.val, yh, fun _ => (test y).mp pos, (read y).mp value⟩
  obtain_dep ⟨y, yh, sat⟩ := hull.2.1.host_witness_l Z hw oa lev ob order hs (fun _ _ => Iff.rfl) qh
    (.bounded (.pure φ.delta0)) (pr_base_closed_l _ φ.code.closed) η inside
    ⟨⟨x, xc⟩, (read ⟨x, xc⟩).mpr val⟩
  exact ⟨y.val, yh, fun p => (need p).elim, (read y).mp sat⟩

/-- 壳含有子层、谓词、良序和标准参数时，子层上的闭包运算在壳内逐项进行。
这里的赋值长度允许是背景模型中的任意自然数。 -/
theoremₛ contains_l {X V L p a T} (wk : M.MemberSubset ω κ)
    (oh : M.IsOrdinal a) (order : Ra_order_value_d V a X L)
    (seed : ∀ x, M.mem x T ↔ M.mem x κ ∨ x = p) (gen : Ra_sw_hull_d k ω V X L T X)
    (xh : M.mem X H) (vh : M.mem V H) (lh : M.mem L H) (ph : M.mem p H) : M.MemberSubset X H := by
  obtain_dep ⟨_, _, _, _, _, hs, _⟩ := h.embedding
  obtain_dep ⟨S, β, R, start, ob, ord, hull⟩ := h.hull
  have cl := hull.2.1.rud_l Z hw oa lev ob ord hs ph
  have low : M.MemberSubset κ H := fun x hx => hull.1 x ((start x).mpr (.inl hx))
  have nat : M.MemberSubset ω H := fun x hx => low x (wk x hx)
  have xc := ja_value_trans_l K lev X (hull.2.1.1 X xh)
  obtainₛ E, inter := ⟪z ∈ X | z ∈ H⟫
  have sub : M.MemberSubset E H := fun x hx => ((inter x).mp hx).2
  have base : M.MemberSubset T E := fun x hx => (inter x).mpr
    ⟨gen.1 x hx, ((seed x).mp hx).elim (low x) (fun e => e.symm ▸ ph)⟩
  suffices closed : Ra_sw_closed_d k ω V X L E from fun x hx => sub x (gen.2.2 E base closed x hx)
  refine ⟨fun x hx => ((inter x).mp hx).1, ?_⟩
  intro u ue a n F r ha i iw b bw s fs x xx val
  have uh := sub u ue
  have ah := rd_sformula_mem_l Z hw cl nat ha.1
  have sh := rd_finite_seq_mem_l Z hw cl uh bw (fs.mono_target_l I sub)
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ ra_sw_val0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ ra_sw_val0_delta_l .. }
  let ρ : Env M 7 := ⟨Fin.cases V (Fin.cases X (Fin.cases L (Fin.cases u (Fin.cases a (Fin.cases i (fun _ => s)))))), fun _ => u⟩
  have read y : φ.toUnarySchema.denote ρ y ↔ Ra_sw_val_d k V X L u a i s y :=
    (show φ.denote ρ y ↔ Ra_sw_val0_d k V X L u a i s y from readₛ ra_sw_val0_sat_l k ..).trans
      (ra_sw_val0_iff_l k)
  obtain_dep ⟨y, yh, _, vy⟩ := h.witness_l Z hw oa lev φ ρ
    (Fin.cases vh (Fin.cases xh (Fin.cases lh (Fin.cases uh (Fin.cases ah (Fin.cases (nat i iw)
      (fun _ => sh))))))) (xc x xx) ((read x).mpr val)
  have eq := ((read y).mp vy).unique_l val (ra_order_coherence_l K oh order).2.1
  exact (inter x).mpr ⟨xx, Eq.mp (congrArg (fun z => M.mem z H) eq) yh⟩

/-- 逆坍塌逐点固定壳中的传递子集。由此同一个坍塌层为它的全部参数给出收集界。 -/
theoremₛ reflect_l {T} (tr : M.TransitiveSet T) (sub : M.MemberSubset T H)
    {n} (φ ρ) (par : ∀ i, M.mem (ρ.bound i) T)
    {x} (xc val) :
    ∃ y, M.mem y B ∧ (M.mem x A → M.mem y D) ∧ φ.toUnarySchema.denote ρ y := by
  obtain_dep ⟨F, iso, inv, _⟩ := h.collapse
  have tb := ja_value_trans_l K h.level.2.1
  have fix x (xt : M.mem x T) : Rd_entry_d x x j := by
    obtain_dep ⟨y, _, xy⟩ := iso.function.2.1 x (sub x xt)
    have eq := mc_fixed_transitive_l K tr sub xt (iso.toMc_map_d.canonical_l K tb xy)
    exact (inv x x).mpr (eq.symm ▸ xy)
  obtain_dep ⟨x, xh, mark, sat⟩ := h.witness_l Z hw oa lev φ ρ (fun i => sub _ (par i)) xc val
  obtain_dep ⟨y, yb, yx⟩ := h.range.2 x xh
  obtain_dep ⟨_, _, _, _, s, t, f⟩ := h.embedding
  have abs := spred_s1_delta_l I k s t f tb (ja_value_trans_l K lev) φ.delta0 φ.code.closed
    (ρ.push y) (ρ.push x) (Fin.cases yx (fun i => fix _ (par i)))
  refine ⟨y, yb, fun p => ((f.s0_l I).pred_l k s t yx).mpr (mark p), ?_⟩
  rw [UnarySchema.denote_iff] at sat ⊢
  exact abs.mpr sat

omit hw oa in
theoremₛ unpair_l {p x y} (ph) (pair : KPair_d M p x y) :
    M.mem x H ∧ M.mem y H := by
  obtain_dep ⟨_, _, _, _, s, t, f⟩ := h.embedding
  obtain_dep ⟨_, _, edge⟩ := h.range.2 p ph
  obtain_dep ⟨_, _, ax, by', _⟩ := (f.s0_l I).kpair_preimage_l k s t
    (ja_value_trans_l K h.level.2.1) (ja_value_trans_l K lev) edge pair
  exact ⟨h.range.1.1.output_mem_of_pairMember ax, h.range.1.1.output_mem_of_pairMember by'⟩

end Ra_c1_d

end YesMetaZFC.SetTheory.InnerModel
