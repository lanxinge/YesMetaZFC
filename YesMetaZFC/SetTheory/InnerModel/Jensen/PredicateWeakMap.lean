import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMapTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWeakStep

/-! # 弱闭包沿相对层嵌入的传递

规范最小成员由有界选值搬运。最小生成容器还需要把两端的谓词分别截到本层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X A L Y B P a b α β U V D E H J f g x y u v : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Ra_ordered_d
variable (s : Ra_ordered_d A X L)
include s Z

theoremₛ pick_l (xx : M.mem x X) : ∃ u, Ra_pick_d X L x u := by
  have wo := s.well_l Z
  have sub := s.trans_l Z x xx
  by_cases ne : ∃ y, M.mem y x
  · obtain_dep ⟨u,ux,first⟩ := wo.least x sub ne
    have h := sub u ux
    refine ⟨u,h,.inl ux,?_⟩
    rintro z zx zu (hit | empty)
    · rcases first z hit with eq | uz
      · exact wo.linear.2.1.1 u h ((Z.1.eq_of_same_members u z eq).symm ▸ zu)
      · exact wo.linear.2.1.1 u h (wo.linear.2.1.2 u h z zx u h uz zu)
    · exact empty.1 u ux
  refine ⟨x,xx,.inr ⟨fun y hy => ne ⟨y,hy⟩,rfl⟩,?_⟩
  rintro z _ zx (hit | ⟨_,rfl⟩)
  · exact ne ⟨z,hit⟩
  · exact wo.linear.2.1.1 _ xx zx

theoremₛ box_l (hw : M.IsOmega ω) (xx : M.mem x X) : ∃ u, Ra_box_min_d A X L x u := by
  obtain_dep ⟨a,oa,lx⟩ := s.level
  obtain_dep ⟨w,wx,all⟩ := ra_box_uniform_l Z hw oa lx xx
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ ra_box_m (.bound 2) .newest (.bound 1)
    delta0 := deltaₛ ra_box_delta_l .. }
  let e : Env M 1 := ⟨fun _ => A,fun _ => x⟩
  have read y : φ.denote e y x ↔ Ra_box_d A x y := readₛ ra_box_sat_l k ..
  obtain_dep ⟨u,ux,yes,first⟩ := rw_fiber_min_exists_l k φ e (s.well_l Z)
    ⟨w,wx,(read w).mpr (all x (.inl rfl))⟩
  exact ⟨u,ux,(read u).mp yes,fun z zx zu h => first z zx zu ((read z).mpr h)⟩

end Ra_ordered_d

namespace Ra_fin_map_d
variable (m : Ra_fin_map_d k X A Y B f)
  (s : Ra_ordered_d A X L) (t : Ra_ordered_d B Y P)
include m s t

theoremₛ pick_l (xy : Rd_entry_d x y f) (uv : Rd_entry_d u v f)
    (src : Ra_pick_d X L x u) : Ra_pick_d Y P y v := by
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .disj (.mem .newest (.bound 1))
      (.conj (num0_m 0 (.bound 1)) (Formula.extensionalEq .newest (.bound 1)))
    delta0 := deltaₛ .disj (.mem ..) (.conj (num0_delta_l ..) (.atom ..)) }
  let e (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have sat a x : φ.denote (e x) a ↔ M.mem a x ∨ (Num_d 0 x ∧ a = x) := by
    simp only [φ,schema_read,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      num0_sat_l Z.1,Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain ⟨yes,first⟩ := m.minimum_l Z s t φ (e x) (e y) (fun _ => xy) uv
    ((sat u x).mpr src.2.1) (fun z zx zu h => src.2.2 z zx zu ((sat z x).mp h))
  exact ⟨m.inject.1.output_mem_of_pairMember uv,(sat v y).mp yes,
    fun z zy zv h => first z zy zv ((sat z y).mpr h)⟩

theoremₛ box_l (xy : Rd_entry_d x y f) (uv : Rd_entry_d u v f)
    (src : Ra_box_min_d A X L x u) : Ra_box_min_d B Y P y v := by
  obtain_dep ⟨U,V,_,_,_,_,cu,cv,sx,sy,j⟩ := m.traces_l Z s.level (t.trans_l Z) (m.inject.1.input_mem_of_pairMember xy)
  obtain ⟨⟨a,oa,lx⟩,α,op,ord⟩ := s.trace_l Z cu
  obtain ⟨⟨b,ob,ly⟩,β,oq,ord'⟩ := t.trace_l Z cv
  have tx := s.trans_l Z
  have ty := t.trans_l Z
  have left z (zx : M.mem z X) : Ra_box_d A x z ↔ Ra_box_d U x z :=
    ra_box_local_l (fun r rz => tx r (tx z zx r rz)) cu
  have right z (zy : M.mem z Y) : Ra_box_d B y z ↔ Ra_box_d V y z :=
    ra_box_local_l (fun r rz => ty r (ty z zy r rz)) cv
  obtain ⟨yes,first⟩ := j.box_minimum_l Z oa lx ob ly op ord oq ord' sx sy xy uv
    ((left u src.1).mp src.2.1) (fun z zx zu h => src.2.2 z zx zu ((left z zx).mpr h))
  have vy := m.inject.1.output_mem_of_pairMember uv
  exact ⟨vy,(right v vy).mpr yes,fun z zy zv h => first z zy zv ((right z zy).mp h)⟩

theoremₛ weak_image_l (hw : M.IsOmega ω) (hx : M.MemberSubset H X)
    (cl : Ra_weak_step_d A X L H H) (im : Ev_image_d I f H J) :
    Ra_weak_step_d B Y P J J := by
  have rud : Rd_closed_d H := fun r x y z xh yh zh a op => cl.2.1 a ⟨r,x,y,z,xh,yh,zh,op⟩
  refine ⟨fun _ h => h,?_,?_⟩
  · rintro v ⟨r,a,b,c,aj,bj,cj,val⟩
    exact m.rud_image_l Z hx rud im r a b c aj bj cj v val
  intro y yj v val
  obtain_dep ⟨x,xh,xy⟩ := (im y).mp yj
  have get u (uh : M.mem u H) := m.inject.1.2.2 u (hx u uh)
  rcases val with cut | pick | box
  · obtain_dep ⟨u,c⟩ := ra_cut_exists_l k A x
    have uh := cl.2.2 x xh u (.inl c)
    obtain_dep ⟨w,_,uw⟩ := get u uh
    exact (im v).mpr ⟨u,uh,ra_cut_unique_l Z.1 (m.cut xy uw c) cut ▸ uw⟩
  · obtain_dep ⟨u,p⟩ := s.pick_l Z (hx x xh)
    have uh := cl.2.2 x xh u (.inr (.inl p))
    obtain_dep ⟨w,_,uw⟩ := get u uh
    have eq := rw_fiber_min_unique_l k (f := fun z t => M.mem z t ∨ (Num_d 0 t ∧ z = t))
      (x := y) (i := w) (j := v) (t.well_l Z) (m.pick_l Z s t xy uw p) pick
    exact (im v).mpr ⟨u,uh,eq ▸ uw⟩
  · obtain_dep ⟨u,b⟩ := s.box_l Z hw (hx x xh)
    have uh := cl.2.2 x xh u (.inr (.inr b))
    obtain_dep ⟨w,_,uw⟩ := get u uh
    have eq := rw_fiber_min_unique_l k (f := fun z t => Ra_box_d B t z)
      (x := y) (i := w) (j := v) (t.well_l Z) (m.box_l Z s t xy uw b) box
    exact (im v).mpr ⟨u,uh,eq ▸ uw⟩

end Ra_fin_map_d
end YesMetaZFC.SetTheory.InnerModel
