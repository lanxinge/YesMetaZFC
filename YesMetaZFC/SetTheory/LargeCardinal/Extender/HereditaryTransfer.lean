import YesMetaZFC.SetTheory.LargeCardinal.Extender.PresentationAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryCut

/-! # 沿有限幂子集包含传递遗传大小界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f g i x y b r A z t h v α β B : M.Domain}
variable {s T U ρ K m K' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : Ep_source_d I ω d K X R)
include src

/-- 截在 d 以下的序数测试足以搬运遗传大小至多 d 的对象。
在目标中从原枚举选截面，故目标同样知道这个大小界。 -/
theoremₛ Ea_subset_d.hered_l (dst : Ep_source_d I ω d K' Y S) (sub : Ea_subset_d ω d X Y)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : InnerModel.Ja_value_d B β Y)
    (small : Ra_hered_d d X x) : Ra_hered_d d Y x := by
  haveₛ⟨T,tx,tr,xt,f,fx,idx⟩ := small
  haveₛ⟨e,ex,fn,onto,_⟩ := ja_retract_l Z oa lx src.cardinal_mem tx ⟨x,xt⟩ fx
    ((co_inj0_iff_l k).mp idx)
  obtain ⟨ty,ey⟩ := sub.presentation_l Z src dst tr tx ex (fn0_of_function_l k fn)
    fun t tt => (onto _ tt).imp fun _ h => h.2
  haveₛ⟨g,gy,inj,_⟩ := ja_section_l Z ob ly dst.cardinal_mem ty ey fn onto
  exact ⟨T,ty,tr,xt,g,gy,(co_inj0_iff_l k).mpr inj⟩

private set_predicate Ek_add_d / ek_add_m (d f x y i) in M using (Extensional M) :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(y,x) ∧ num0_sat_l[0] (i)) ∨
    ∃ r ∈ d, rd_entry0_sat_l(y,r,f) ∧ KP.succ0_sat_l(i,r)⟫

/-- 若 x 是小传递集的子集，给 x 留下编号 0，其余编号统一取后继。 -/
theoremₛ Ep_source_d.hered_l (lim : M.IsLimitOrdinal d)
    (tx : M.mem T X) (tr : M.TransitiveSet T) (fx : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f T d) (xx : M.mem x X) (sub : M.MemberSubset x T) :
    Ra_hered_d d X x := by
  haveₛ⟨c,m⟩ := src.code
  haveₛ⟨U,ux,us⟩ := (src.algebra_l k).insert_l tx xx
  have tu : M.TransitiveSet U := by
    intro y yu z zy
    apply (us _).mpr
    rcases (us _).mp yu with yt | rfl
    · exact .inl (tr _ yt _ zy)
    exact .inl (sub _ zy)
  let φ : BinarySchema 3 := {code := closedₛ set! (i y d f x) ⟪⌜ek_add_m⌝ₚ(d,f,x,y,i)⟫}
  let ρ := envₛ[d,f,x]
  have sat y i : φ.denote ρ y i ↔ Ek_add_d d f x y i := readₛ ek_add_sat_l Z.1 ..
  haveₛ⟨g,gx,fg,read⟩ := sc_uniform_source_l Z src.omega src.transitive m src.theory φ
    (by
      simp only [φ,schema_read,ek_add_m]
      exact .disj (.conj (.atom ..) (num0_delta_l ..))
        (.existsMem _ (.conj (rd_entry0_delta_l ..) (KP.succ0_delta_l ..))))
    ρ (by rowₛ [src.cardinal_mem,fx,xx]) ux src.cardinal_mem (by
      intro y yu
      rcases (us _).mp yu with yt | rfl
      · haveₛ⟨r,rd,yr⟩ := inj.1.2.2 y yt
        haveₛ⟨i,oi,ri⟩ := KP.ordinal_successor_l k (lim.1.mem rd)
        haveₛ⟨b,bd,rb⟩ := lim.2.2 _ rd
        have ib : M.MemberSubset i b := fun v vi => ((ri _).mp vi).elim
          ((lim.1.mem bd).transitive _ rb _) (fun eq => (Z.1.eq_of_same_members _ _ eq).symm ▸ rb)
        exact ⟨i,KP.ordinal_mem_transitive_of_subset_l k oi (lim.1.mem bd) ib lim.1.transitive bd,
          (sat _ _).mpr (.inr ⟨r,rd,yr,ri⟩)⟩
      haveₛ⟨z,zero,zw⟩ := src.omega.1.1
      exact ⟨z,src.below _ zw,(sat _ _).mpr (.inl ⟨rfl,zero⟩)⟩)
  refine ⟨U,ux,tu,(us _).mpr (.inr rfl),g,gx,(co_inj0_iff_l k).mpr ⟨fn0_function_l k fg,?_⟩⟩
  intro y z i yi zi
  rcases (sat _ _).mp (read _ _ yi) with ⟨yx,zero⟩ | ⟨r,rd,yr,ri⟩ <;>
    rcases (sat _ _).mp (read _ _ zi) with ⟨zx,zero'⟩ | ⟨s,_,zs,si⟩
  · exact yx.trans zx.symm
  · exact (zero _ si.predecessor_mem).elim
  · exact (zero' _ ri.predecessor_mem).elim
  exact inj.2 _ _ _ yr (ri.predecessor_eq Z.1 (lim.1.mem rd) si |>.symm ▸ zs)

end YesMetaZFC.SetTheory.LargeCardinal
