import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLowRank
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseFirst
import YesMetaZFC.SetTheory.CumulativeClosure

/-! # 逆坍塌和迭代层共用的低表

取某个 v < η 的三重幂集，足以容纳 v 上的全部二元关系及其传递闭包。
只逐个检查给定集合的成员，不要求壳能正确计算幂集或累积秩层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {η d B X L v Q x V : M.Domain}

set_predicate Dj_low_table_d / dj_low_table_m (η x) in M :=
  ⟪∃ v ∈ η, ∀ p ∈ x, ∀ q ∈ p, q ⊆ v⟫

theoremₛ dj_low_table_delta_l {n} (η x : Term n) : (dj_low_table_m η x).IsDelta0 :=
  .existsMem _ (.forallMem _ (.forallMem _ (.atom ..)))

set_predicate Dj_table_domain_d / dj_table_domain_m (η B X L) in M :=
  ⟪L ⊆ X ∧ ∀ x ∈ X, x ∈ L ↔ x ∈ B ∧ Dj_low_table_d(η,x)⟫

theoremₛ dj_table_domain_delta_l {n} (η B X L : Term n) : (dj_table_domain_m η B X L).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.conj (.mem ..) (dj_low_table_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z in
theoremₛ dj_table_domain_exists_l (η B X : M.Domain) : ∃ L, Dj_table_domain_d η B X L := by
  obtainₛ L,read := ⟪x ∈ X | x ∈ B ∧ Dj_low_table_d(η,x)⟫
  exact ⟨L,fun x xl => ((read x).mp xl).1,fun x xx => (read x).trans (and_iff_right xx)⟩

theoremₛ Dj_low_table_d.down_l {y} (oe : M.IsOrdinal η) (low : Dj_low_table_d η x)
    (yx : M.mem y x) : Dj_low_table_d η y := by
  obtain_dep ⟨v,ve,sub⟩ := low
  exact ⟨v,ve,fun p py q qp => (oe.mem ve).transitive q (sub y yx p py q qp)⟩

theoremₛ dj_low_ordinal_l (oe : M.IsOrdinal η) (ve : M.mem v η) : Dj_low_table_d η v := by
  have tv := (oe.mem ve).transitive
  exact ⟨v,ve,fun p pv q qp => tv q (tv p pv q qp)⟩

theoremₛ dj_low_relation_l (ve : M.mem v η) (sq : M.IsCartesianProduct I Q v v)
    (sub : M.MemberSubset x Q) : Dj_low_table_d η x := by
  refine ⟨v,ve,?_⟩
  intro p px q qp a aq
  obtain_dep ⟨i,iv,l,lv,tag⟩ := (sq p).mp (sub p px)
  exact ((kpair_union_l M tag a).mp ⟨q,qp,aq⟩).elim (fun e => e.symm ▸ iv) (fun e => e.symm ▸ lv)

theoremₛ Dj_low_table_d.rank_l (lim : M.IsLimitOrdinal d) (ed : M.MemberSubset η d)
    (rank : V_d I d V) (low : Dj_low_table_d η x) : M.mem x V := by
  obtain_dep ⟨v,ve,sub⟩ := low
  obtainₛ P,pow := ⟪𝒫(v)⟫
  obtainₛ Q,sq := ⟪𝒫(P)⟫
  have pv := v_power_mem_l I rank lim (ZF.v_ordinal_mem_l I Z rank (ed v ve)) pow
  exact v_subset_mem_l I rank (v_power_mem_l I rank lim pv sq)
    fun p px => (sq p).mpr fun q qp => (pow q).mpr (sub p px q qp)

namespace Dj_table_domain_d
variable (h : Dj_table_domain_d η B X L)
include h

theoremₛ read_l (x : M.Domain) : M.mem x L ↔ M.mem x X ∧ M.mem x B ∧ Dj_low_table_d η x :=
  ⟨fun xl => ⟨h.1 x xl,(h.2 x (h.1 x xl)).mp xl⟩,fun q => (h.2 x q.1).mpr q.2⟩

theoremₛ trans_l (oe : M.IsOrdinal η) (tb : M.TransitiveSet B) (tx : M.TransitiveSet X) :
    M.TransitiveSet L := by
  intro x xl y yx
  obtain ⟨xx,xb,low⟩ := (h.read_l x).mp xl
  exact (h.read_l y).mpr ⟨tx x xx y yx,tb x xb y yx,low.down_l oe yx⟩

end Dj_table_domain_d
end YesMetaZFC.SetTheory.InnerModel
