import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! # 原子等号力迫的满成员正向绝对性 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 同一双模拟证书在满成员地嵌入下仍然是双模拟。
    目标任意加强、条目及证书三元组的坐标都有原像。 -/
theorem image_eq_force_l (ZM : M.Models KP) (ZN : Extensional N)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {Q T z p s t : M.Domain} (h : Eq_force_d M Q T z p s t) :
    Eq_force_d N (e Q) (e T) (e z) (e p) (e s) (e t) := by
  obtain_dep ⟨pQ,F,bisim,pst⟩ := h
  have entry := image_entry_iff_l e ei ef (KP.exists_pair ZM) ZN
  have mem {a b} := image_member_l e ei ef (a := a) (b := b)
  have below {a b} : Below_d M Q T z a b ↔ Below_d N (e Q) (e T) (e z) (e a) (e b) :=
    and_congr mem.symm (and_congr (not_congr ei.eq_iff.symm) (entry a b T))
  have push {a b c} (h : Rel_d M F a b c) : Rel_d N (e F) (e a) (e b) (e c) := by
    obtain_dep ⟨q,⟨d,db,qad⟩,qF⟩ := h
    exact ⟨e q,⟨e d,image_kpair_l e ef db,image_kpair_l e ef qad⟩,mem.mpr qF⟩
  have pull {a b c} (h : Rel_d N (e F) a b c) :
      ∃ x y z, Rel_d M F x y z ∧ e x = a ∧ e y = b ∧ e z = c := by
    obtain_dep ⟨q,⟨d,db,qad⟩,qF⟩ := h
    obtain ⟨r,rF,rfl⟩ := (ef F q).mp qF
    obtain_dep ⟨x,d',p,ex,rfl⟩ := image_kpair_pull_l ZM ZN e ei ef qad
    obtain_dep ⟨y,z,q,ey,ez⟩ := image_kpair_pull_l ZM ZN e ei ef db
    exact_pack ⟨x,y,z,⟨r,⟨d',q,p⟩,rF⟩,ex,ey,ez⟩
  have move {a b c} (k : Bool) (h : Match_d M k Q T z F a b c) :
      Match_d N k (e Q) (e T) (e z) (e F) (e a) (e b) (e c) := by
    intro x y xy q hq qy
    obtain_dep ⟨s,t,st,rfl,rfl⟩ := image_entry_pull_l ZM ZN e ei ef xy
    obtain ⟨p,_,rfl⟩ := (ef Q q).mp hq.1
    obtain_dep ⟨r,d,c',rp,dc,rc,hit⟩ := h s t st p (below.mpr hq) ((entry p t T).mpr qy)
    refine_pack ⟨e r,e d,e c',below.mp rp,(entry d c' c).mp dc,(entry r c' T).mp rc,?_⟩
    cases k <;> exact push hit
  exact ⟨mem.mpr pQ,e F,fun a b c h => by
    obtain_dep ⟨x,y,z,src,rfl,rfl,rfl⟩ := pull h
    exact ⟨move false (bisim x y z src).1,move true (bisim x y z src).2⟩,push pst⟩

end YesMetaZFC.Model.Forcing.Internal
