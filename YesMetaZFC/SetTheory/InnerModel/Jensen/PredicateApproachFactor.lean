import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachChain
import YesMetaZFC.Model.SetTheory.Embedding.Range

/-! # 两个极限壳之间的因子图

在共同目标中对齐参数，取 σⱼ⁻¹ ∘ σᵢ。完整初等性由交换三角形得到；
两处壳迹分别为 i 与 j，因此因子图的临界点是 i，临界点的像是 j。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ τ η j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (left : Lr_stage_d k ω μ W B R i H N D σ)
    (right : Lr_stage_d k ω μ W B R j H' N' D' π)
    (ij : M.mem i j)
include left right ij

theoremₛ Lr_stage_d.factor_l :
    ∃ τ, Spred_emb_d I ω N D N' D' τ ∧ Wd_crit_d I N τ i j ∧
      ∀ x y, Rd_entry_d x y τ ↔ ∃ z, Rd_entry_d x z σ ∧ Rd_entry_d y z π := by
  obtain ⟨p,a,e,ci⟩ := left
  obtain ⟨q,b,g,cj⟩ := right
  have sub := p.mono_l q (cj.ordinal.transitive i ij)
  obtainₛ (point) τ,fn,read := ⟪x ∈ N ↦ y ∈ N' | ∃ z,
    rd_entry0_sat_l(x,z,σ) ∧ rd_entry0_sat_l(y,z,π)⟫ using I
  case value =>
    intro x xn
    obtain_dep ⟨z,zh,xz⟩ := a.2.1.1.2.2 x xn
    obtain_dep ⟨y,yn,yz⟩ := b.2.2.1 z (sub _ zh)
    refine ⟨y,yn,⟨z,xz,yz⟩,?_⟩
    rintro t ⟨u,xu,tu⟩
    exact b.2.1.2 y t z yz ((a.2.1.1.1.2 x u z xu xz) ▸ tu)
  have law x y : Rd_entry_d x y τ ↔ ∃ z, Rd_entry_d x z σ ∧ Rd_entry_d y z π :=
    (read x y).trans (and_iff_right_of_imp fun ⟨_,xz,_⟩ => a.2.1.1.input_mem_of_pairMember xz)
  obtain_dep ⟨c,E,d,F,sn,sw,m⟩ := e
  obtain_dep ⟨c',E',d',F',sn',sw',m'⟩ := g
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sw sw'
  have elem := smap_factor_l I Z m m' fn (by
    intro x y z xy yz
    obtain_dep ⟨u,xu,yu⟩ := (law x y).mp xy
    exact b.2.1.1.1.2 y u z yu yz ▸ xu)
  refine ⟨τ,⟨c,E,c',E',sn,sn',elem⟩,⟨ci.ordinal,ci.source,cj.ordinal,
    (law i j).mpr ⟨μ,ci.image,cj.image⟩,fun e => KP.mem_irrefl_d k j (e ▸ ij),?_⟩,law⟩
  exact fun x xi => (law x x).mpr ⟨x,ci.fixed x xi,cj.fixed x (cj.ordinal.transitive i ij x xi)⟩

omit ij in
/-- 同一个大序数在两壳中的原像严格增加，只需它不低于 μ。 -/
theoremₛ Lr_stage_d.gap_l (gap : ∃ a, M.mem a j ∧ Lr_above_d k μ i H a)
    (xy : Rd_entry_d x y σ) (zy : Rd_entry_d z y π) (ox : M.IsOrdinal x)
    (oz : M.IsOrdinal z) (high : ¬ M.mem y μ) : M.mem x z := by
  obtain_dep ⟨a,aj,_,_,_,_,bound⟩ := gap
  have xj := right.2.2.2.ordinal.transitive a aj x
    (bound N σ left.2.1 x (left.2.1.2.1.1.input_mem_of_pairMember xy) ox)
  have low : ¬ M.mem z j := fun zj => high
    ((right.2.1.2.2.2 z j y μ zy right.2.2.2.image).mp zj)
  rcases KP.ordinal_trichotomy_l k right.2.2.2.ordinal oz with eq | lt | gt
  · exact eq ▸ xj
  · exact oz.transitive j lt x xj
  · exact (low gt).elim

end YesMetaZFC.SetTheory
