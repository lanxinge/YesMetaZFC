import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallFamily
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGenerationBox

/-! # Jensen 层内规范最小值的统一编号

给每组参数先找到一个共同的有序微层，其中每个问题都有见证。
微层是全序的初段，因此在其中取到的见证也是整个 Jensen 层上的最小者。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A a X κ D B U f z : M.Domain}
variable {γ L R : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
  (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
include oa lx og ord

/-- 包含给定集合的有序微层。序图也是当前层的元素。 -/
theoremₛ ja_order_window_l (dx : M.mem D X) :
    ∃ U R, M.mem U X ∧ M.mem R X ∧ M.mem D U ∧ M.TransitiveSet U ∧
      M.IsSetCodedWellOrder I R U ∧ Rw_end_d U R X L := by
  obtain_dep ⟨b,U,ux,R,ob,w,du⟩ := ja_order_cover_l Z oa lx dx
  obtain_dep ⟨_,p,_,_,cert⟩ := (ja_order_seg_cert_l Z oa lx ux (fun _ _ => Iff.rfl)).mpr ⟨b,ob,w⟩
  have rx := (cert.2.2.1.mem_l M (ja_value_trans_l K lx) p.property).2
  have c := ra_order_coherence_l K ob w
  exact ⟨U,R,ux,rx,du,c.1,c.2.1,ra_order_inside_l K ob og w ord ux⟩

variable (kx : M.mem κ X) (s : Ra_small_d k κ X D)
include kx s

/-- 参数纤维有共同的先验界时，取最小元的范围仍可在原层中编号。 -/
theoremₛ Ra_small_d.first_l (ux : M.mem U X) (rx : M.mem R X)
    (wo : M.IsSetCodedWellOrder I R U) (seg : Rw_end_d U R X L)
    {n} (φ : Delta0BinarySchema n) (e : Env M n) (par : ∀ i, M.mem (e.bound i) X)
    {P : M.Domain → M.Domain → Prop}
    (read : ∀ x, M.mem x D → ∀ y, M.mem y U → (φ.denote e y x ↔ P y x))
    (has : ∀ x, M.mem x D → ∃ y, M.mem y U ∧ P y x) :
    ∃ B, Ra_small_d k κ X B ∧ ∀ y, M.mem y B ↔ ∃ x, M.mem x D ∧ Rw_fiber_min_d P X L y x := by
  obtain_dep ⟨f,fx,fn,val⟩ := ja_bounded_choice_l Z oa lx s.1 ux rx wo φ e par
    (fun x xd => (has x xd).imp fun y hy => ⟨hy.1,(read x xd y hy.1).mpr hy.2⟩)
  have least {x y} (xy : Rd_entry_d x y f) : Rw_fiber_min_d P X L y x := by
    obtain_dep ⟨xd,yu,sat,first⟩ := (val x y).mp xy
    refine ⟨seg.1 y yu,(read x xd y yu).mp sat,?_⟩
    intro z _ zy p
    obtain ⟨zu,lt⟩ := (seg.2 z y yu).mp zy
    exact first z zu lt ((read x xd z zu).mpr p)
  obtain_dep ⟨B,ran,sm⟩ := s.image_l Z oa lx kx fx fn
  refine ⟨B,sm,fun y => (ran y).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,xy⟩
    exact ⟨x,(fn.bound_l xy).1,least xy⟩
  · rintro ⟨x,xd,h⟩
    obtain_dep ⟨z,_,xz⟩ := fn.2.1 x xd
    exact ⟨x,rw_fiber_min_unique_l k (ra_order_coherence_l K og ord).2.1 (least xz) h ▸ xz⟩

/-- D 的所有元素同时取最小生成容器。 -/
theoremₛ Ra_small_d.boxes_l (hw : M.IsOmega ω) :
    ∃ B, Ra_small_d k κ X B ∧ ∀ y, M.mem y B ↔
      ∃ x, M.mem x D ∧ Rw_fiber_min_d (fun w t => Ra_box_d A t w) X L y x := by
  obtain_dep ⟨w,wx,box⟩ := ra_box_uniform_l Z hw oa lx s.1
  obtain_dep ⟨U,R,ux,rx,wu,tr,well,seg⟩ := ja_order_window_l Z oa lx og ord wx
  obtain_dep ⟨V,cut⟩ := ra_cut_exists_l k A U
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ ra_box_m (.bound 2) .newest (.bound 1)
    delta0 := deltaₛ ra_box_delta_l .. }
  let e : Env M 1 := ⟨fun _ => V,fun _ => V⟩
  apply s.first_l Z oa lx og ord kx ux rx well seg φ e (fun _ => (ja_value_closed_l K oa lx).2 U ux V cut)
  · intro x _ y yu
    have sat : φ.denote e y x ↔ Ra_box_d V x y := readₛ ra_box_sat_l k ..
    exact sat.trans (ra_box_local_l (fun t ht => tr t (tr y yu t ht)) cut).symm
  · exact fun x xd => ⟨w,wu,box x (.inr xd)⟩

/-- 对非空集合取规范最小成员，空集保持原值。 -/
theoremₛ Ra_small_d.members_l :
    ∃ B, Ra_small_d k κ X B ∧ ∀ y, M.mem y B ↔ ∃ x, M.mem x D ∧
      Rw_fiber_min_d (fun v z => M.mem v z ∨ ((∀ w, ¬ M.mem w z) ∧ v = z)) X L y x := by
  obtain_dep ⟨U,R,ux,rx,du,tr,well,seg⟩ := ja_order_window_l Z oa lx og ord s.1
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ .disj (.mem (.bound 1) .newest)
      (.conj (num0_m 0 .newest)
        (Formula.extensionalEq (.bound 1) .newest))
    delta0 := deltaₛ .disj (.mem ..) (.conj (num0_delta_l ..) (.atom ..)) }
  let e : Env M 0 := ⟨Fin.elim0,fun _ => D⟩
  apply s.first_l Z oa lx og ord kx ux rx well seg φ e (fun i => i.elim0)
  · intro x _ y _
    simp only [φ,schema_read,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      num0_sat_l Z.1,Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  · intro x xd
    have xu := tr D du x xd
    by_cases ne : ∃ y, M.mem y x
    · obtain_dep ⟨y,yx⟩ := ne
      exact ⟨y,tr x xu y yx,.inl yx⟩
    · exact ⟨x,xu,.inr ⟨fun w h => ne ⟨w,h⟩,rfl⟩⟩

end YesMetaZFC.SetTheory.InnerModel
