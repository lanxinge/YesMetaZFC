import YesMetaZFC.SetTheory.Ord.TailReindex
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 正则基数以前截去一个有界首段不改变长度

在末端再保留一个指标，尾段的重新编号就固定这个末端。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
  {κ δ α : M.Domain}

include Z in
theorem ot_cardinal_tail_l (reg : M.IsRegularCardinal I κ) (dk : M.mem δ κ)
    (sa : M.SuccessorOf α κ) : ∃ e, Ot_reindex_d I α δ α e ∧ M.PairMember I κ κ e := by
  let k := ZF.modelsKP Z
  have ok := reg.isCardinal.1
  have oa := KP.successor_isOrdinal k ok sa
  obtain_dep ⟨β, e, h⟩ := ot_reindex_exists_l Z I (δ := δ) oa
  obtain_dep ⟨i, ik⟩ := (h.range κ).mpr ⟨sa.predecessor_mem, .inr dk⟩
  have ib := h.inject.1.input_mem_of_pairMember ik
  have oi := h.ordinal.mem ib
  have part {a x} (ax : M.PairMember I a x e) :
      ∃ f, M.IsSetInjectionFromTo I f a x ∧ ∀ v y, M.PairMember I v y f ↔ M.mem v a ∧ M.PairMember I v y e := by
    obtain_dep ⟨f, r⟩ := ZF.exists_restriction Z I e a
    have fn := r.isSetFunctionFromTo h.inject.1 (h.ordinal.transitive a (h.inject.1.input_mem_of_pairMember ax))
    refine ⟨f, ⟨⟨fn.1, fn.2.1, ?_⟩, fun u v y uy vy =>
      h.inject.2 u v y ((r.2 u y).mp uy).2 ((r.2 v y).mp vy).2⟩, r.2⟩
    intro v va
    obtain_dep ⟨y, _, vy⟩ := fn.2.2 v va
    exact ⟨y, (h.order v a y x ((r.2 v y).mp vy).2 ax).mp va, vy⟩
  have eq : i = κ := by
    rcases KP.ordinal_trichotomy_l k oi ok with eq | lt | gt
    · exact eq
    · obtain_dep ⟨f, fi, read⟩ := part ik
      obtain_dep ⟨b, bk, low⟩ := ZF.ord_range_bound_l I Z reg lt (ZF.exists_inclusionInjection Z I (fun _ p => p)) fi.1
      have large x (xk : M.mem x κ) (dx : δ = x ∨ M.mem δ x) : M.mem x b := by
        obtain_dep ⟨j, jx⟩ := (h.range x).mpr ⟨(sa x).mpr (.inl xk), dx⟩
        exact low.output_mem_of_pairMember ((read j x).mpr ⟨(h.order j i x κ jx ik).mpr xk, jx⟩)
      have db := large δ dk (.inl rfl)
      exact (KP.mem_irrefl_d k b (large b bk (.inr db))).elim
    · obtain_dep ⟨x, _, kx⟩ := h.inject.1.2.2 κ (h.ordinal.transitive i ib κ gt)
      obtain_dep ⟨f, fi, _⟩ := part kx
      exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal ((h.order κ i x κ kx ik).mp gt) ⟨f, fi⟩).elim
  subst i
  have eq : β = α := by
    apply Z.1.eq_of_same_members
    intro j
    refine (Iff.trans ?_ (sa j).symm)
    constructor
    · intro jb
      rcases h.ordinal.compare_eq_l Z.1 jb ib with eq | lt | gt
      · exact .inr (eq ▸ fun _ => Iff.rfl)
      · exact .inl lt
      · obtain_dep ⟨x, xa, jx⟩ := h.inject.1.2.2 j jb
        have kx := (h.order κ j κ x ik jx).mp gt
        exact ((sa x).mp xa).elim (fun xk => (KP.mem_irrefl_d k κ (ok.transitive x xk κ kx)).elim)
          (fun same => (KP.mem_irrefl_d k κ ((same κ).mp kx)).elim)
    · exact fun p => p.elim (h.ordinal.transitive κ ib j) (fun a => (Z.1.eq_of_same_members j κ a).symm ▸ ib)
  exact ⟨e, eq ▸ h, ik⟩

end YesMetaZFC.SetTheory
