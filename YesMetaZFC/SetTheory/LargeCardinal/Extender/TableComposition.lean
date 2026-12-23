import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableAssignment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableBoolean
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableAtoms

/-! # 带参数的有限元反射表的复合
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e d d' f f' x y b A V t H p μ E s c' U W G b' : M.Domain}
variable {x' y' p' : M.Domain}

variable (k₀ : M.Models KP) in
/-- 从 d 到 d' 的有限元关系表。对同一参数 A 同时保留序数截面和关系截面。
输入的测试列和位置串取自 V，可数共同赋值由 U 回收到 V。 -/
set_predicate Ek_reflect_d / ek_reflect_m (ω A d d' V U E) in M using k₀,k₀.1 :=
  ⟪d ∈ d' ∧ Formula.satisfies_isOrdinal_iff(d') ∧ Ek_table_d(ω,d,d',V,U,E) ∧
    Ek_typed_d(ω,d,d',E) ∧ Ek_boolean_d(ω,d,d',E) ∧ Ek_subst_d(ω,d,d',E) ∧
    Ek_projects_d(ω,d,d',E) ∧ Ek_atom_d[false] (ω,d,d',E) ∧ Ek_atom_d[true] (ω,d,d',E) ∧
    Ek_constant_d(ω,d,d',E) ∧ Ek_section_d(ω,A,d,d',E) ∧ Ek_relation_d(ω,A,d,d',E) ∧
    Ek_countable_d(ω,d,d',V,U,E)⟫

variable (k : M.Models KP)
include k

/-- 只在两张表的共同测试域上复合，第二步无需作用在第一步的整个后继上。 -/
theoremₛ Ek_reflect_d.comp_l (first : Ek_reflect_d ω A d d' V U E)
    (second : Ek_reflect_d ω A d' μ U W H) :
    ∃ G, Ek_reflect_d ω A d μ V W G ∧ Ek_comp_d E H G := by
  obtain ⟨lt,od,t,f,b,s,p,l,e,c,x,y,cc⟩ := first
  obtain ⟨lt',om,t',f',b',s',p',l',e',c',x',y',cc'⟩ := second
  haveₛ⟨G,tg,comp⟩ := t.comp_l k t'
  exact ⟨G,⟨om.transitive _ lt' _ lt,om,tg,f.comp_l comp f',b.comp_l comp b',s.comp_l comp s',
    p.comp_l comp f p',l.comp_l false comp l',e.comp_l true comp e',
    c.comp_l (od.transitive _ lt) comp c',x.comp_l k.1 comp x',y.comp_l k.1 comp y',
    cc.comp_l comp cc'⟩,comp⟩

end YesMetaZFC.SetTheory.LargeCardinal
