import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderSeparation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderRaw

/-! # 扩张坍塌保真与相等判据
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {θ ω κ X U δ Y V j A G : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

structure Dj_real_d (k : M.Models KP) (κ X θ δ Y j A G T F : M.Domain) : Prop extends
    Dj_ext_d k κ X θ δ Y j A G where
  project : Dj_projectable_d κ X A G
  distinguish : Dj_distinguish_d G
  raw : Dj_ext_raw_d k κ δ j G T F

/-- 迭代得到的扩张另有原层的谓词数据，用于恢复相对 Jensen 层。 -/
structure Dj_extension_d (k : M.Models KP) (ω κ X U δ Y V j A G T F : M.Domain) : Prop extends
    Dj_real_d k κ X δ δ Y j A G T F where
  base : Dj_base_d k κ X U δ Y V j
  omega : M.IsOmega ω
  limit : M.IsLimitOrdinal κ

def Dj_term_m.value (t : Dj_term_m G δ) (F x : M.Domain) := Dj_realize_d F t.fn t.pt x

namespace Dj_real_d
variable {T F : M.Domain} (s : Dj_real_d k κ X θ δ Y j A G T F)
  {x y z : Dj_term_m G δ} {u v w : M.Domain}
include s

theoremₛ trans_l : M.TransitiveSet T := by
  obtain_dep ⟨_, _, _, _, col⟩ := s.raw
  exact col.transitive

theoremₛ value_l (x : Dj_term_m G δ) : ∃ u, M.mem u T ∧ x.value F u := by
  obtain_dep ⟨_, _, prod, _, col⟩ := s.raw
  obtain_dep ⟨p, tag⟩ := I.total x.fn x.pt
  obtain_dep ⟨u, ut, pu⟩ := col.function.2.1 p ((prod p).mpr ⟨_, x.member, _, x.index, tag⟩)
  exact ⟨u, ut, p, tag, pu⟩

theoremₛ bound_l (xu : x.value F u) : M.mem u T := by
  obtain_dep ⟨_, _, _, _, col⟩ := s.raw
  obtain_dep ⟨_, _, pu⟩ := xu
  exact (col.function.bound_l pu).2

theoremₛ onto_l (ut : M.mem u T) : ∃ x : Dj_term_m G δ, x.value F u := by
  obtain_dep ⟨_, _, prod, _, col⟩ := s.raw
  obtain_dep ⟨p, pd, pu⟩ := col.onto u ut
  obtain_dep ⟨f, fg, ξ, xd, tag⟩ := (prod p).mp pd
  exact ⟨⟨f, ξ, fg, xd⟩, p, tag, pu⟩

theoremₛ member_l (xu) (yv : y.value F v) :
    M.mem u v ↔ x.test y κ j M.mem := by
  obtain_dep ⟨D, R, prod, edges, col⟩ := s.raw
  have test {p q} {a b : Dj_term_m G δ} (pa : KPair_d M p a.fn a.pt) (qb : KPair_d M q b.fn b.pt) :
      Rd_entry_d p q R ↔ a.test b κ j M.mem := by
    have pd := (prod p).mpr ⟨_, a.member, _, a.index, pa⟩
    have qd := (prod q).mpr ⟨_, b.member, _, b.index, qb⟩
    exact (edges p q).trans ((and_iff_right pd).trans
      ((and_iff_right qd).trans (Dj_term_m.test_iff_l (x := a) (y := b) pa qb)))
  obtain_dep ⟨p, px, pu⟩ := xu
  obtain_dep ⟨q, qy, qv⟩ := yv
  refine Iff.trans (Iff.symm (col.member_l Z ?_ pu qv)) (test (a := x) (b := y) px qy)
  intro a b ad bd eq c cd ac
  obtain_dep ⟨f, fg, ξ, xd, af⟩ := (prod a).mp ad
  obtain_dep ⟨g, gg, η, yd, bg⟩ := (prod b).mp bd
  obtain_dep ⟨h, hg, ζ, zd, ch⟩ := (prod c).mp cd
  let r : Dj_term_m G δ := ⟨f, ξ, fg, xd⟩
  let t : Dj_term_m G δ := ⟨g, η, gg, yd⟩
  let w : Dj_term_m G δ := ⟨h, ζ, hg, zd⟩
  have same : t.test r κ j Eq := by
    apply s.ext_l Z s.project s.distinguish
    intro z
    obtain_dep ⟨l, lz⟩ := I.total z.fn z.pt
    have ld := (prod l).mpr ⟨_, z.member, _, z.index, lz⟩
    exact (test (a := z) (b := t) lz bg).symm.trans
      ((eq l ld).symm.trans (test (a := z) (b := r) lz af))
  have edge := (test (a := r) (b := w) af ch).mp ac
  exact (test (a := t) (b := w) bg ch).mpr (s.compose_l Z same edge (s.member _ _ gg hg)
    (fun _ _ _ xy yz => xy.symm ▸ yz))

theoremₛ eq_l (xu yv) : u = v ↔ x.test y κ j Eq := by
  constructor
  · intro e
    apply s.ext_l Z s.project s.distinguish
    intro z
    obtain_dep ⟨w, _, zw⟩ := s.value_l Z z
    exact (s.member_l Z zw xu).symm.trans (e.symm ▸ s.member_l Z zw yv)
  · intro xy
    apply Z.1.eq_of_same_members
    intro w
    by_cases wt : M.mem w T
    · obtain_dep ⟨z, zw⟩ := s.onto_l Z wt
      rw [s.member_l Z zw xu, s.member_l Z zw yv]
      exact ⟨fun zx => s.compose_l Z zx xy (s.member _ _ z.member y.member) (fun _ _ _ h e => e ▸ h),
        fun zy => s.compose_l Z zy (s.symm_l Z xy) (s.member _ _ z.member x.member) (fun _ _ _ h e => e ▸ h)⟩
    · have tr := s.trans_l Z
      exact iff_of_false (fun wu => wt (tr u (s.bound_l Z xu) w wu))
        (fun wv => wt (tr v (s.bound_l Z yv) w wv))

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
