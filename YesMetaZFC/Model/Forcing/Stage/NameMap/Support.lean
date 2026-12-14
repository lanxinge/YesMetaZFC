import YesMetaZFC.Model.Forcing.Stage.NameMap.Construction

/-! # 名字搬运只需控制原闭支撑上的标签

将实际搬运图限制到原名字的闭支撑，其像给出目标名字的闭支撑。
标签关系在其他条件上的行为无关，供有限前缀名字的统一补长使用。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
include hZF

theoremₛ nmap_support_name_l {P Q K x t}
    (bound : ∀ p q, M.mem p P → Entry_d M p q K → M.mem q Q)
    (name : Name_d M P x) (map : Nmap_d M K x t) : Name_d M Q t := by
  obtain_dep ⟨S,hx,supp⟩ := name
  obtain_dep ⟨H,graph,xt⟩ := map
  obtain ⟨V,range⟩ := check_range_l M hZF H
  obtainₛ W, sep := ⟪y ∈ V | ∃ s ∈ S, entry_sat_l(s, y, H)⟫
  have read y : M.mem y W ↔ ∃ s, M.mem s S ∧ Entry_d M s y H :=
    (sep y).trans ⟨And.right,fun ⟨s,hs,sy⟩ => ⟨(range y).mpr ⟨s,sy⟩,⟨s,hs,sy⟩⟩⟩
  refine ⟨W,(read t).mpr ⟨x,hx,xt⟩,?_⟩
  intro y hy v hv
  obtain_dep ⟨s,hs,sy⟩ := (read y).mp hy
  obtain_dep ⟨a,p,b,q,ap,ab,pq,pair⟩ := ((graph.2 s y sy).2 v).mp hv
  have old := supp_entry_l M supp hs ap
  exact ⟨b,q,pair,(read b).mpr ⟨a,old.1,ab⟩,bound p q old.2 pq⟩

end YesMetaZFC.Model.Forcing.Internal
