import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength
import YesMetaZFC.Tactic.Witness.Let
import YesMetaZFC.Tactic.Witness.Standard

/-! # 极限序数的内部共尾度存在性 -/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Cf_cofinal_map_d / cf_cofinal_map_m (α κ) in M using I :=
  ⟪∃ f, Formula.satisfies_isFunctionFromTo_iff(f,κ,α) ∧
    ∀ a ∈ α, ∃ i y, Formula.satisfies_orderedPairMem_iff(i,y,f) ∧ a ∈ y⟫

private set_predicate Cf_record_d / cf_record_m (f i) in M using I :=
  ⟪∃ x, Formula.satisfies_orderedPairMem_iff(i,x,f) ∧
    ∀ j ∈ i, ∀ y, Formula.satisfies_orderedPairMem_iff(j,y,f) → y ∈ x⟫

private set_predicate Cf_rises_d / cf_rises_m (f a i) in M using I :=
  ⟪∃ y, Formula.satisfies_orderedPairMem_iff(i,y,f) ∧ a ∈ y⟫

private theorem mem_le_absurd {M : Structure.{u}} {x y : M.Domain}
    (hx : M.IsOrdinal x) (hxy : x = y ∨ M.mem x y) (hyx : M.mem y x) : False :=
  hxy.elim (fun e => hx.wellOrder.linear.irrefl x (e ▸ hyx) (e ▸ hyx))
    (fun hlt => hx.wellOrder.linear.irrefl x (hx.transitive y hyx x hlt) (hx.transitive y hyx x hlt))

/-- 从任一共尾函数中保留首次严格升高的指标，得到严格递增共尾序列。 -/
private theoremₛ cf_record_seq_l (Z : M.Models ZF) {α κ f}
    (lim : M.IsLimitOrdinal α) (ko : M.IsOrdinal κ) (ff : M.IsSetFunctionFromTo I f κ α)
    (un : ∀ a, M.mem a α → ∃ i y, M.PairMember I i y f ∧ M.mem a y) :
    ∃ τ g, M.MemberSubset τ κ ∧ M.IsCofinalOrdinalSequence I g τ α := by
  let ao := lim.1
  letₛ D := ⟪i ∈ κ | Cf_record_d(f, i)⟫ using I with record
  have cofinal a (aα : M.mem a α) : ∃ i y, M.mem i D ∧ M.PairMember I i y f ∧ M.mem a y := by
    letₛ K := ⟪i ∈ κ | Cf_rises_d(f, a, i)⟫ using I with rises
    obtain_dep ⟨j, y, jy, ay⟩ := un a aα
    obtain_dep ⟨i, ik, least⟩ := ko.least_eq_l Z.1 (fun i hi => ((rises i).mp hi).1)
      ⟨j, (rises j).mpr ⟨ff.input_mem_of_pairMember jy, y, jy, ay⟩⟩
    obtain_dep ⟨iκ, x, ix, ax⟩ := (rises i).mp ik
    refine ⟨i, x, (record i).mpr ⟨iκ, x, ix, ?_⟩, ix, ax⟩
    intro b bi w bw
    rcases ao.compare_eq_l Z.1 (ff.output_mem_of_pairMember bw) aα with rfl | wa | aw
    · exact ax
    · exact (ao.mem (ff.output_mem_of_pairMember ix)).transitive a ax w wa
    · exact (mem_le_absurd (ko.mem iκ)
        (least b ((rises b).mpr ⟨ff.input_mem_of_pairMember bw, w, bw, aw⟩)) bi).elim
  have sub : M.MemberSubset D κ := fun x hx => ((record x).mp hx).1
  obtain_dep ⟨τ, r, rank⟩ := or_subset_rank_l I Z ko sub
  obtain_dep ⟨e, eb, swap⟩ := exists_inverseBijectionWithPairs Z I rank.2.1
  letₛ h := ⟪f ↾ D⟫ using I with hh
  have hf := hh.isSetFunctionFromTo ff sub
  letₛ g := ⟪h ∘ e⟫ via eb.1.1, hf with gf, gr
  letₛ R := ⟪ranₛ(g)⟫ with rr
  have ord : M.IsOrdinalValuedSequence I g τ :=
    ⟨⟨rank.1, gf.1, gf.2.1⟩, fun _ _ _ e => ao.mem (gf.output_mem_of_pairMember e)⟩
  refine ⟨τ, g, (or_subset_rank_below_l I Z ko sub rank).2, ⟨lim, ⟨ord, ?_⟩,
    ⟨ao, ord, R, rr, ?_⟩, fun _ _ _ e => gf.output_mem_of_pairMember e⟩⟩
  · intro i _ j _ ij x y ix jy
    obtain_dep ⟨_, a, ia, ax⟩ := (gr i x).mp ix
    obtain_dep ⟨_, b, jb, by'⟩ := (gr j y).mp jy
    obtain_dep ⟨c, _, cb, ci⟩ := (rank.2.2 b j ((swap j b).mp jb) i).mp ij
    obtain rfl := rank.2.1.1.2 a c i ((swap i a).mp ia) ci
    obtain_dep ⟨_, y', by'', gt⟩ := (record b).mp (hf.input_mem_of_pairMember by')
    have e := ff.1.2 b y y' ((hh.2 b y).mp by').2 by''
    exact e.symm ▸ gt a cb x ((hh.2 a x).mp ax).2
  · intro x
    refine ⟨fun xa => ?_, fun ⟨y, yr, xy⟩ => ao.transitive y
      (((rr y).mp yr).elim fun _ p => gf.output_mem_of_pairMember p) x xy⟩
    obtain_dep ⟨i, y, id, iy, xy⟩ := cofinal x xa
    obtain_dep ⟨j, jt, ji⟩ := eb.2 i id
    exact ⟨y, (rr y).mpr ⟨j, (gr j y).mpr ⟨jt, i, ji, (hh.2 i y).mpr ⟨id, iy⟩⟩⟩, xy⟩

/-- 每个极限序数的共尾度由模型内最短的共尾函数给出。 -/
theoremₛ cofinality_exists_l (Z) .. (lim) :
    ∃ κ, M.IsCofinality I κ α := by
  let kp := ZF.modelsKP Z
  let ao := lim.1
  letₛ b := ⟪succₛ(α)⟫ with bs
  let bo := KP.successor_isOrdinal kp ao bs
  letₛ D := ⟪κ ∈ b | Cf_cofinal_map_d(α, κ)⟫ using I with good
  have map τ f (cf : M.IsCofinalOrdinalSequence I f τ α) : Cf_cofinal_map_d I α τ := by
    obtain_dep ⟨R, rr, ru⟩ := cf.isLimit.2.2
    exact ⟨f, cf.isSetFunctionFromTo, fun a ha => ((ru a).mp ha).elim fun y ⟨yr, ay⟩ =>
      ((rr y).mp yr).imp fun i iy => ⟨y, iy, ay⟩⟩
  obtain_dep ⟨F, cf⟩ := lim.hasCofinalOrdinalSequence_self Z I
  obtain_dep ⟨κ, kD, least⟩ := bo.least_eq_l Z.1 (fun κ hk => ((good κ).mp hk).1)
    ⟨α, (good α).mpr ⟨bs.predecessor_mem, map α F cf⟩⟩
  obtain_dep ⟨kb, f, fi, co⟩ := (good κ).mp kD
  have ko := bo.mem kb
  have smaller {μ} (mk : M.mem μ κ) (gc : Cf_cofinal_map_d I α μ) : False :=
    mem_le_absurd ko (least μ ((good μ).mpr ⟨bo.transitive κ kb μ mk, gc⟩)) mk
  have kc : M.IsCardinal I κ := ⟨ko, fun μ mk ⟨e, eb⟩ => by
    letₛ g := ⟪f ∘ e⟫ via eb.1.1, fi with gf, gr
    apply smaller mk
    refine ⟨g, gf, fun a ha => ?_⟩
    obtain_dep ⟨i, y, iy, ay⟩ := co a ha
    obtain_dep ⟨j, jm, ji⟩ := eb.2 i (fi.input_mem_of_pairMember iy)
    exact ⟨j, y, (gr j y).mpr ⟨jm, i, ji, iy⟩, ay⟩⟩
  obtain_dep ⟨τ, g, tk, cg⟩ := cf_record_seq_l I Z lim ko fi co
  have eq : τ = κ := by
    rcases KP.ordinal_trichotomy_l kp cg.isIncreasing.1.1.1 ko with e | lt | gt
    · exact e
    · exact (smaller lt (map τ g cg)).elim
    · exact (KP.mem_irrefl_d kp κ (tk κ gt)).elim
  refine ⟨κ, kc, ⟨g, eq ▸ cg⟩, ?_⟩
  rintro μ ⟨F, cf⟩
  rcases KP.ordinal_trichotomy_l kp ko cf.isIncreasing.1.1.1 with e | lt | gt
  · exact Or.inl e
  · exact Or.inr lt
  · exact (smaller gt (map μ F cf)).elim

end YesMetaZFC.SetTheory.ZF
