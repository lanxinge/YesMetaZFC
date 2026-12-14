import YesMetaZFC.SetTheory.Ord.TailReindex
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.SmallBound

/-! # 正则基数以前截去一个有界首段不改变长度

在末端再保留一个指标，尾段的重新编号就固定这个末端。
由更小的后继基数逼近，还能同时固定尾段内所有不可数基数。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
  {κ δ α : M.Domain}

include Z

theoremₛ Ot_reindex_d.fixed_regular_l {β e} (h : Ot_reindex_d I α δ β e)
    (oa : M.IsOrdinal α) (ka : M.mem κ α) (reg : M.IsRegularCardinal I κ) (dk : M.mem δ κ) :
    M.PairMember I κ κ e := by
  let k := ZF.modelsKP Z
  have ok := reg.isCardinal.1
  obtain_dep ⟨i, ik⟩ := (h.range κ).mpr ⟨ka, .inr dk⟩
  have ib := h.inject.1.input_mem_of_pairMember ik
  have oi := h.ordinal.mem ib
  have part {a x} (ax : M.PairMember I a x e) :
      ∃ f, M.IsSetInjectionFromTo I f a x ∧ ∀ v y, M.PairMember I v y f ↔ M.mem v a ∧ M.PairMember I v y e := by
    obtainₛ f, r := ⟪e ↾ a⟫ using I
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
        obtain_dep ⟨j, jx⟩ := (h.range x).mpr ⟨oa.transitive κ ka x xk, dx⟩
        exact low.output_mem_of_pairMember ((read j x).mpr ⟨(h.order j i x κ jx ik).mpr xk, jx⟩)
      have db := large δ dk (.inl rfl)
      exact (KP.mem_irrefl_d k b (large b bk (.inr db))).elim
    · obtain_dep ⟨x, _, kx⟩ := h.inject.1.2.2 κ (h.ordinal.transitive i ib κ gt)
      obtain_dep ⟨f, fi, _⟩ := part kx
      exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal ((h.order κ i x κ kx ik).mp gt) ⟨f, fi⟩).elim
  subst i
  exact ik

omit Z in
/-- 大于被截首段的每个不可数基数都是尾段编号的不动点，奇异基数亦然。 -/
theoremₛ Ot_reindex_d.fixed_cardinal_l (C : M.Models ZFC) {ω β e} (h oa ka) (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (ck : M.IsCardinal I κ) (dk) : M.PairMember I κ κ e := by
  let Z := ZFC.models_zf_l C
  obtain_dep ⟨i, ik⟩ := (h.range κ).mpr ⟨ka, .inr dk⟩
  have ib := h.inject.1.input_mem_of_pairMember ik
  have point (x : M.Domain) (xk : M.mem x κ) :
      ∃ r, M.mem x r ∧ ¬ M.mem κ r ∧ M.PairMember I r r e := by
    obtain_dep ⟨ν, vk, inf, xv, dv⟩ := ZF.common_cardinal_l I Z ck.1 wk xk dk
    obtain_dep ⟨r, next⟩ := ZF.exists_hartogsNumber Z I ν
    have rk : r = κ ∨ M.mem r κ := (KP.ordinal_trichotomy_l (ZF.modelsKP Z) next.1 ck.1).elim Or.inl
      (fun h => h.elim Or.inr fun gt => (ZF.cardinal_not_le_member_l I Z ck vk ((next.2 κ ck.1).mp gt)).elim)
    exact ⟨r, (next.2 x (ck.1.mem xk)).mpr xv,
      fun kr => ZF.cardinal_not_le_member_l I Z ck vk ((next.2 κ ck.1).mp kr),
      h.fixed_regular_l I Z oa (rk.elim (fun e => e.symm ▸ ka) (oa.transitive κ ka r))
        (ZFC.hartogs_regular_l I C hw inf next) ((next.2 δ (ck.1.mem dk)).mpr dv)⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (h.ordinal.mem ib) ck.1 with eq | lt | gt
  · exact eq ▸ ik
  · obtain_dep ⟨r, ir, rk, rr⟩ := point i lt
    have kr := (h.order i r κ r ik rr).mp ir
    exact (rk kr).elim
  · obtain_dep ⟨x, _, kx⟩ := h.inject.1.2.2 κ (h.ordinal.transitive i ib κ gt)
    obtain_dep ⟨r, xr, rk, rr⟩ := point x ((h.order κ i x κ kx ik).mp gt)
    have kr := (h.order κ r x r kx rr).mpr xr
    exact (rk kr).elim

theoremₛ ot_cardinal_tail_l (reg dk)
    (sa : M.SuccessorOf α κ) : ∃ e, Ot_reindex_d I α δ α e ∧ M.PairMember I κ κ e := by
  let k := ZF.modelsKP Z
  have ok := reg.isCardinal.1
  have oa := KP.successor_isOrdinal k ok sa
  obtain_dep ⟨β, e, h⟩ := ot_reindex_exists_l Z I (δ := δ) oa
  have ik := h.fixed_regular_l I Z oa sa.predecessor_mem reg dk
  have ib := h.inject.1.input_mem_of_pairMember ik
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
