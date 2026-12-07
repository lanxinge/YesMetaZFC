import YesMetaZFC.Model.Forcing.Closed.Syntax
import YesMetaZFC.Model.Forcing.Names.SequenceForcing
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Sequence
/-! # 固定条件下名称下降链的逐项装配

同一条件已经迫使所有坐标属于后继偏序，并迫使较晚坐标低于较早坐标。
实际名称序列装配将这些证书合成扩张中的完整内部 ω 下降链。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Nchain_d / nchain_m (B R z p ω A T f) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(f) ∧ Formula.satisfies_isDomain_iff(ω, f) ∧ (∀ i s, entry_sat_l(i, s, f) →
    name_sat_l(B, s) ∧ mem_force_sat_l(B, R, z, p, s, A)) ∧ (∀ i j s t, i ∈ j → entry_sat_l(i, s, f) →
    entry_sat_l(j, t, f) → rel_force_sat_l(B, R, z, T, p, t, s))⟫


variable {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R z U
local_alias "J" => kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)

theorem nchain_value_l {b p ω A T f t w} (hb : U b) (hp : U p)
    (hf : Nchain_d I B R z p ω A T f) (ht : Nseq_d M B b f t) (hw : Check_d M b ω w)
    {W Q V F : (E).Domain} (hW : Qval_d M B R z U w W) (hQ : Qval_d M B R z U A Q)
    (hV : Qval_d M B R z U T V) (hF : Qval_d M B R z U t F) : Chain_d J Q V Q W F := by
  obtain_dep ⟨e, hv, he, hi⟩ := check_map_l O hZF hU hb
  have heW := qval_unique_l (hv ω w hw) hW
  obtain_dep ⟨hgraph, hentry⟩ := nseq_value_l O hZF hU (hU.proper b hb).1 ht hF e hv
  have hfn : (E).IsSetFunction J F := by
    refine ⟨hgraph, fun x y v hxy hxv => ?_⟩
    obtain_dep ⟨i, s, his, hix, hsy⟩ := (hentry x y).mp hxy
    obtain_dep ⟨j, t, hjt, hjx, htv⟩ := (hentry x v).mp hxv
    have hij := hi (hix.trans hjx.symm)
    subst j
    have hst := hf.1.2 i s t his hjt
    subst t
    exact qval_unique_l hsy htv
  have domain : (E).IsDomainOf J W F := by
    intro x
    change (x ∈ W ↔ ∃ y, Entry_d E x y F)
    rw [← heW, he ω x]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain_dep ⟨s, his⟩ := (hf.2.1 i).mp hi
      obtain_dep ⟨y, hy⟩ := name_value_l (R := R) (z := z) (U := U) (hf.2.2.1 i s his).1
      exact ⟨y, (hentry (e i) y).mpr ⟨i, s, his, rfl, hy⟩⟩
    · rintro ⟨y, hxy⟩
      obtain_dep ⟨i, s, his, hix, _⟩ := (hentry x y).mp hxy
      exact ⟨i, (hf.2.1 i).mpr ⟨s, his⟩, hix⟩
  have mem {x y} (hxy : Entry_d E x y F) : y ∈ Q := by
    obtain_dep ⟨i, s, his, _, hsy⟩ := (hentry x y).mp hxy
    exact (qval_mem_forcing_l O hZF hU hsy hQ).mp ⟨p, hp, (hf.2.2.1 i s his).2⟩
  refine ⟨⟨hfn, domain, fun x hx => ?_⟩, fun x y hxy hy => ?_, fun x y a c hxy hxa hyc => ?_⟩
  · obtain_dep ⟨y, hxy⟩ := (domain x).mp hx
    exact ⟨y, mem hxy, hxy⟩
  · exact KP.mem_irrefl_d (ZF.modelsKP (preserves_zf_l O hZF hU)) Q (hy ▸ mem hxy)
  · obtain_dep ⟨i, s, his, rfl, hsa⟩ := (hentry x a).mp hxa
    obtain_dep ⟨j, t, hjt, rfl, htc⟩ := (hentry y c).mp hyc
    exact (rel_force_truth_l O hZF hU htc hsa hV).mp
      ⟨p, hp, hf.2.2.2 i j s t ((image_member_l e hi he).mp hxy.predecessor_mem) his hjt⟩

omit hU in
include O in
/-- 有限参数反射将实际逐项证书合成为同一条件下的完整下降链力迫。 -/
theorem nchain_force_l {b p ω A T f t w} (hb : M.mem b B) (hp : Below_d M B R z p b)
    (hf : Nchain_d I B R z p ω A T f) (ht : Nseq_d M B b f t) (hw : Check_d M b ω w)
    (hA : Name_d M B A) (hT : Name_d M B T) :
    Forces_d M B R z (chain_m (.bound 2) (.bound 1) (.bound 2) (.bound 3) .newest)
      ((((⟨fun _ => w, fun _ => w⟩ : Env M 1).push A).push T).push t) p := by
  let ρ₀ : Env M 4 := (((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b
  let ρ : Env M 11 := ((((((ρ₀.push ω).push A).push T).push f).push w).push t).push p
  let φ : Formula 1 4 := chain_m (.bound 2) (.bound 1) (.bound 2) (.bound 3) .newest
  let e : Fin 4 → Term 11 := Fin.cases (.bound 1) (Fin.cases (.bound 4) (Fin.cases (.bound 5) (fun _ => .bound 2)))
  let α : Formula 1 11 := .conj (.mem (.bound 7) (.bound 10))
    (.conj (below_m (.bound 10) (.bound 9) (.bound 8) .newest (.bound 7))
      (.conj (check_m (.bound 7) (.bound 6) (.bound 2))
        (.conj (nseq_m (.bound 10) (.bound 7) (.bound 3) (.bound 1))
          (nchain_m (.bound 10) (.bound 9) (.bound 8) .newest (.bound 6) (.bound 5) (.bound 4) (.bound 3)))))
  have hφ : φ.FreeClosed := chain_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  have hα : α.FreeClosed := by simp -implicitDefEqProofs [α, Definitional.Formula.FreeClosed]
  have raw (N : SetTheory.Structure.{u}) (hN : N.Models ZF) (η : Env N 11) : Formula.satisfies η α ↔
      N.mem (η.bound 7) (η.bound 10) ∧ Below_d N (η.bound 10) (η.bound 9) (η.bound 8) (η.bound 0) (η.bound 7) ∧
      Check_d N (η.bound 7) (η.bound 6) (η.bound 2) ∧ Nseq_d N (η.bound 10) (η.bound 7) (η.bound 3) (η.bound 1) ∧
      Nchain_d (kpair_interpretation_l N hN.1 (KP.exists_pair (ZF.modelsKP hN)))
        (η.bound 10) (η.bound 9) (η.bound 8) (η.bound 0) (η.bound 6) (η.bound 5) (η.bound 4) (η.bound 3) := by
    simp only [α, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, below_sat_l N hN.1,
      check_sat_l N hN.1, nseq_sat_l N hN.1,
      nchain_sat_l (kpair_interpretation_l N hN.1 (KP.exists_pair (ZF.modelsKP hN))) hN.1]
    rfl
  have hn : ∀ i, Name_d M B ((e i).eval ρ) := Fin.cases ht.1 (Fin.cases hT
    (Fin.cases hA (fun _ => check_name_l M (check_range_l M hZF) hb hw)))
  have hh := forces_of_generics_l φ hφ α hα e (.bound 10) (.bound 9) (.bound 8) .newest
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))) rfl rfl rfl rfl
    (fun N hN η L _ _ _ ha U hU hpU ξ hξ => ?_) hZF ρ O hn hp.1 hp.2.1
      ((raw M hZF ρ).mpr ⟨hb, hp, hw, ht, hf⟩)
  · exact (forces_env_l hZF.1 φ hφ _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))) p).mp hh
  · obtain_dep ⟨hb', hp', hw', ht', hf'⟩ := (raw N hN η).mp ha
    have hbU := hU.upward _ _ hpU hb' hp'.2.2
    exact (chain_sat_l (kpair_interpretation_l _ (extension_ext_l L hN hU) (internal_pair_l L hN hU))
      (extension_ext_l L hN hU) ξ _ _ _ _ _).mpr
      (nchain_value_l L hN hU hbU hpU hf' ht' hw' (hξ 3) (hξ 2) (hξ 1) (hξ 0))

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Sequence

section _merged_1_Name
/-! # 被迫可数闭偏序中的同条件下界名称

先装配整条内部名称链，再在原条件上消去闭性并使用最大值原理。
逐项读取装配序列，使所选下界同时满足全部旧指标，原条件不作加强。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

theorem nchain_bound_name_l (O : Cond_order_d M B R z) (hZFC : M.Models ZFC)
    {b p ω A T f t w} (hb : M.mem b B) (hp : Below_d M B R z p b)
    (hf : Nchain_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      B R z p ω A T f) (ht : Nseq_d M B b f t) (hw : Check_d M b ω w)
    (hA : Name_d M B A) (hT : Name_d M B T)
    (hc : Forces_d M B R z (closed_m (.bound 1) .newest (.bound 1) (.bound 2))
      (((⟨fun _ => w, fun _ => w⟩ : Env M 1).push A).push T) p) :
    ∃ q, Name_d M B q ∧ Mem_force_d M B R z p q A ∧
      ∀ i s, Entry_d M i s f → Rel_force_d M B R z T p q s := by
  have hZF := ZFC.models_zf_l hZFC
  have hwN := check_name_l M (check_range_l M hZF) hb hw
  let η : Env M 3 := ((⟨fun _ => w, fun _ => w⟩ : Env M 1).push A).push T
  let ρ := η.push t
  have push {n} {δ : Env M n} {s} (hs : Name_d M B s)
      (hd : ∀ a : Term n, Name_d M B (a.eval δ)) : ∀ a : Term (n+1), Name_d M B (a.eval (δ.push s)) := by
    intro a
    cases a with
    | free i => exact hd (.free i)
    | bound i => exact Fin.cases hs (fun i => hd (.bound i)) i
  have hη : ∀ a : Term 3, Name_d M B (a.eval η) := by
    intro a
    cases a with
    | free _ => exact hwN
    | bound i => exact Fin.cases hT (Fin.cases hA (fun _ => hwN)) i
  have hρ := push ht.1 hη
  let φ : Formula 1 4 := chain_m (.bound 2) (.bound 1) (.bound 2) (.bound 3) .newest
  let ψ : UnarySchema 4 := { code := closedₛ chain_bound_m (.bound 3) (.bound 2) (.bound 3) (.bound 1) .newest }
  have hchain : Forces_d M B R z φ ρ p := nchain_force_l O hZF hb hp hf ht hw hA hT
  have hArrow : Forces_d M B R z (.imp φ (.existsE ψ.code.erase)) ρ p := (forces_all_l hZF.1 _ η p).mp hc t ht.1
  have hex := forces_mp_l hZF.1 (forces_regular_l O hZF φ ρ hρ).1
    (forces_regular_l O hZF (.existsE ψ.code.erase) ρ hρ) hp.1 hp.2.1 hArrow hchain
  obtain_dep ⟨q, hq, _, hmax⟩ := maximum_l O hZFC ψ ρ (fun i => hρ (.bound i))
  have hbound := (hmax p hp.1 hp.2.1).mp hex
  have hqA := (forces_mem_l hZF.1 .newest (.bound 3) (ρ.push q) p).mp ((forces_conj_l _ _ _ p).mp hbound).1
  refine ⟨q, hq, hqA, fun i s his => ?_⟩
  obtain_dep ⟨c, hic, hcN, _⟩ := zf_check_l M hZF hb i
  have hs := (hf.2.2.1 i s his).1
  have hcs := nseq_entry_force_l O hZF hb ht hic hs his hp
  have hall := ((forces_conj_l _ _ _ p).mp ((forces_conj_l _ _ _ p).mp hbound).2).2
  let ξ := ((ρ.push q).push c).push s
  have hξ := push hs (push hcN (push hq hρ))
  have hArrow := (forces_all_l hZF.1 _ _ p).mp ((forces_all_l hZF.1 _ _ p).mp hall c hcN) s hs
  have he : Forces_d M B R z (entry_m (.bound 1) .newest (.bound 3)) ξ p :=
    (force_entry_l hZF.1 ξ p (.bound 1) .newest (.bound 3)).mpr hcs
  exact (force_entry_l hZF.1 ξ p (.bound 2) .newest (.bound 4)).mp
    (forces_mp_l hZF.1 (forces_regular_l O hZF _ ξ hξ).1 (forces_regular_l O hZF _ ξ hξ)
      hp.1 hp.2.1 hArrow he)

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Name
