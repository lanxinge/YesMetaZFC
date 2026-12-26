import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ConeRigidity

/-! # 从覆盖锥到相容图族的唯一因子 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c S j f g P i x a r h H u α B Q T W : M.Domain}
variable {G π O z τ v y w l : M.Domain}

/-- 两族投影之间的图。只要求在每一站相合。 -/
structure It_factor_d (l : M.Models KP) (H P Y W π : M.Domain) : Prop where
  graph : M.IsSetFunctionFromTo (kp_pair_l l) π Y W
  commute : ∀ ⦃i f h x y w⦄, Rd_entry_d i f H → Rd_entry_d i h P →
    Rd_entry_d x y f → Rd_entry_d x w h → Rd_entry_d y w π

private set_predicate It_factor_value_d / it_factor_value_m (H P y w) in M :=
  ⟪∃ i f h x, rd_entry0_sat_l(i,f,H) ∧ rd_entry0_sat_l(i,h,P) ∧
    rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,w,h)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (diag : It_diagram_d I ω α T O G) (branch : It_branch_d α T B)
    (cone : It_cone_d I ω B O G c Y S H) (out : It_realizer_d Z B O G W Q P)
include Z diag branch cone out

private theoremₛ It_realizer_d.factor_same_l
    (fi : Rd_entry_d i f H) (hi : Rd_entry_d i h P) (xy : Rd_entry_d x y f) (xw : Rd_entry_d x w h)
    (gj : Rd_entry_d j g H) (uj : Rd_entry_d j u P) (vy : Rd_entry_d v y g) (vz : Rd_entry_d v z u)
    (ij : Rd_entry_d i j T) : w = z := by
  haveₛ⟨a,edge⟩ := diag.map_l Z ij
  have sq := cone.toIt_embedding_d.comp_l Z diag branch.subset edge fi gj
  haveₛ⟨r,xr,ry⟩ := (sq.2 _ _).mp xy
  haveₛ⟨_,_,_,jb,my⟩ := diag.model_l Z (diag.order.bound _ _ ij).2
  haveₛ⟨_,_,_,ib,mx⟩ := diag.model_l Z (diag.order.bound _ _ ij).1
  obtain rfl := (cone.elementary _ _ _ _ _ gj jb my).1.2 _ _ _ ry vy
  have fn := (out.maps _ _ _ _ _ hi ib mx).1
  exact (fn0_function_l k fn).1.2 _ _ _ xw (out.commute _ _ _ _ _ edge hi uj _ _ _ xr vz)

/-- 从一个覆盖锥到任意相容实现的因子。目标无需良基或传递。
构图时只使用源投影的单射性和两族映射的交换律。 -/
theoremₛ It_realizer_d.factor_l :
    ∃ π, It_factor_d k H P Y W π ∧ ∀ τ, It_factor_d k H P Y W τ → π = τ := by
  have column i f (fi : Rd_entry_d i f H) :
      ∃ h, Rd_entry_d i h P ∧ ∀ x y, Rd_entry_d x y f → ∃ w, M.mem w W ∧ Rd_entry_d x w h := by
    have ib := (cone.domain _).mpr ⟨f,fi⟩
    haveₛ⟨h,hi⟩ := (out.domain _).mp ib
    haveₛ⟨_,_,_,ic,mx⟩ := diag.model_l Z (branch.subset _ ib)
    exact ⟨h,hi,fun _ _ xy => (out.maps _ _ _ _ _ hi ic mx).1.2.1 _
      ((cone.elementary _ _ _ _ _ fi ic mx).1.1.input_mem_of_pairMember xy)⟩
  letₛ (point) π := ⟪y ∈ Y ↦ w ∈ W | It_factor_value_d(H,P,y,w)⟫ using I with fn,read
  case value =>
    intro y yy
    haveₛ⟨i,f,x,fi,xy⟩ := cone.cover _ yy
    haveₛ⟨h,hi,get⟩ := column i f fi
    haveₛ⟨w,ww,xw⟩ := get x y xy
    refine ⟨w,ww,⟨i,f,h,x,fi,hi,xy,xw⟩,?_⟩
    rintro z ⟨j,g,u,v,gj,uj,vy,vz⟩
    rcases branch.chain i j ((cone.domain _).mpr ⟨_,fi⟩) ((cone.domain _).mpr ⟨_,gj⟩) with ij | ji
    · exact out.factor_same_l Z diag branch cone fi hi xy xw gj uj vy vz ij
    exact (out.factor_same_l Z diag branch cone gj uj vy vz fi hi xy xw ji).symm
  have map : It_factor_d k H P Y W π := by
    refine ⟨fn,?_⟩
    intro i f h x y w fi hi xy xw
    have ib := (cone.domain _).mpr ⟨_,fi⟩
    haveₛ⟨_,_,_,ic,mx⟩ := diag.model_l Z (branch.subset _ ib)
    exact (read _ _).mpr ⟨(cone.elementary _ _ _ _ _ fi ic mx).1.1.output_mem_of_pairMember xy,
      i,f,h,x,fi,hi,xy,xw⟩
  refine ⟨π,map,fun τ other => ?_⟩
  apply (fn0_of_function_l k fn).ext_l Z.1 (fn0_of_function_l k other.graph)
  intro y yy
  haveₛ⟨i,f,x,fi,xy⟩ := cone.cover _ yy
  haveₛ⟨h,hi,get⟩ := column i f fi
  haveₛ⟨w,ww,xw⟩ := get x y xy
  exact ⟨w,map.commute fi hi xy xw,other.commute fi hi xy xw⟩

end YesMetaZFC.SetTheory.LargeCardinal
