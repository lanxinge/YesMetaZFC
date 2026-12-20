import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateOrdinals
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRealization
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 常值图的坍塌与低序数上的一致性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Ξ ω R η L a X Y N r c T S F J U H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (iso : Wc_iso_d T S U H)

include Z iso in
/-- 整体同构在一点的前驱集上限制为该点之像的同构。 -/
theoremₛ wc_below_l {t z B} (tz : Rd_entry_d t z H) (tr : M.TransitiveSet z)
    (cut : ∀ b, M.mem b B ↔ M.mem b T ∧ Rd_entry_d b t S) : ∃ G, Wc_iso_d B S z G := by
  obtainₛ G,res := ⟪H ↾ B⟫ using I
  obtain ⟨tt,zu⟩ := iso.function.bound_l tz
  have below {b y} (by' : Rd_entry_d b y H) : M.mem b B ↔ M.mem y z := by
    obtain ⟨bt,yu⟩ := iso.function.bound_l by'
    exact (cut b).trans ((and_iff_right bt).trans (iso.member b bt t tt y yu z zu by' tz))
  have sub : M.MemberSubset B T := fun b bb => ((cut b).mp bb).1
  have fn := fn0_of_function_l k (res.isSetFunctionFromTo (fn0_function_l k iso.function) sub)
  have out := fn.retarget_l (C := z) fun b y by' => by
    obtain ⟨bb,hy⟩ := (res.2 b y).mp by'
    exact (below hy).mp bb
  refine ⟨G,tr,out,?_,?_,?_⟩
  · intro y yz
    obtain_dep ⟨b,_,by'⟩ := iso.onto y (iso.transitive z zu y yz)
    have bb := (below by').mpr yz
    exact ⟨b,bb,(res.2 b y).mpr ⟨bb,by'⟩⟩
  · intro b bb d db y yz by' dy
    exact iso.injective b (sub b bb) d (sub d db) y (iso.transitive z zu y yz)
      ((res.2 _ _).mp by').2 ((res.2 _ _).mp dy).2
  · intro b bb d db x xz y yz bx dy
    exact iso.member b (sub b bb) d (sub d db) x (iso.transitive z zu x xz) y (iso.transitive z zu y yz)
      ((res.2 _ _).mp bx).2 ((res.2 _ _).mp dy).2

variable (m : Dj_family_d k R η L a X N r Ξ) (q : Dj_gap_quot_d k η X Ξ r c T S F)
  (h : Dj_gap_principal_d η X Ξ r T F J)
include iso m q h

/-- 常值图与坍塌图复合，给出在 η 下延伸 r 的有界初等图。 -/
theoremₛ Dj_gap_principal_d.collapse_l :
    ∃ g, Ra_delta_map_d k X U g ∧ (∀ x y, Rd_entry_d x y g ↔
      M.mem x X ∧ ∃ t, Rd_entry_d x t J ∧ Rd_entry_d t y H) ∧
      ∀ ⦃v δ⦄, M.mem v η → Rd_entry_d v δ r → Rd_entry_d v δ g := by
  have inj := h.inject_l Z m q
  have bij := iso.bijection_l k
  obtainₛ g,fn,read := ⟪H ∘ J⟫ via inj.1,bij.1.1
  have map : Ra_delta_map_d k X U g := by
    refine ⟨⟨fn,?_⟩,?_⟩
    · intro x y z xz yz
      obtain_dep ⟨_,b,xb,bz⟩ := (read x z).mp xz
      obtain_dep ⟨_,d,yd,dz⟩ := (read y z).mp yz
      exact inj.2 x y d (bij.1.2 b d z bz dz ▸ xb) yd
    · intro n φ d cl ρ σ par
      obtain_dep ⟨t,rows⟩ := dj_fin_rows_l fun i => ((read _ _).mp (par i)).2
      obtain_dep ⟨b,bt⟩ := q.model.2.1
      let τ : Env (smdl_structure_l I (R := S) q.model.2.1) n :=
        ⟨fun i => ⟨t i,(h.1.bound_l (rows i).1).2⟩,fun _ => ⟨b,bt⟩⟩
      exact (h.delta_l Z m q ρ τ (fun i => (rows i).1) d cl).trans
        (wc_collapse_delta_l Z q.model iso d cl τ σ (fun i => (rows i).2))
  refine ⟨g,map,read,?_⟩
  intro v δ ve mv
  have vx := m.inside v ve
  obtain_dep ⟨z,_,vz⟩ := fn.2.2 v vx
  obtain_dep ⟨_,t,vt,tz⟩ := (read v z).mp vz
  have ov := m.limit.1.mem ve
  have oz : M.IsOrdinal z := by transferₛ from ov via map.delta using [vz] reading KP.ord0_sat_l
  obtain_dep ⟨B,P,cut,part⟩ := h.ordinal_l Z m q ve mv vt
  obtain_dep ⟨G,col⟩ := wc_below_l Z iso tz oz.transitive cut
  exact col.unique_l Z part ▸ vz

/-- 每个目标元素落在一个源端小集的像里。大小按背景计算。 -/
def Dj_small_cofinal_d (l : M.Models KP) (η U g : M.Domain) : Prop :=
  ∀ y, M.mem y U → ∃ B z, Rd_entry_d B z g ∧ M.mem y z ∧ M.CardinalLessOrEqual (kp_pair_l l) B η

omit m q h in
/-- 普通代表的值域属于源层，大小不超过支撑界。 -/
theoremₛ Dj_gap_principal_d.cofinal_image_l {g} (m : Dj_family_d k R η L a X N r X)
    (q : Dj_gap_quot_d k η X X r c T S F) (h : Dj_gap_principal_d η X X r T F J)
    (read : ∀ x y, Rd_entry_d x y g ↔ M.mem x X ∧ ∃ t, Rd_entry_d x t J ∧ Rd_entry_d t y H) :
    Ra_cofinal_d U g ∧ Dj_small_cofinal_d k η U g := by
  suffices sm : Dj_small_cofinal_d k η U g from
    ⟨fun y hy => (sm y hy).elim fun B h => h.elim fun z q => ⟨B,z,q.1,q.2.1⟩,sm⟩
  intro y yu
  obtain_dep ⟨s,st,sy⟩ := iso.onto y yu
  obtain_dep ⟨B,t,bt,edge,small⟩ := h.cofinal_l Z m q st
  obtain ⟨bx,tt⟩ := h.1.bound_l bt
  obtain_dep ⟨z,zu,tz⟩ := iso.function.2.1 t tt
  exact ⟨B,z,(read _ _).mpr ⟨bx,t,bt,tz⟩,(iso.member s st t tt y yu z zu sy tz).mp edge,small⟩

end YesMetaZFC.SetTheory.InnerModel
