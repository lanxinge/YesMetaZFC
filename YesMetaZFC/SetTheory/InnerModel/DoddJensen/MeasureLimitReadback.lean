import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitCode
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism

/-! # 由覆盖锥读回单测度极限

把实际投影表作用于带标号代表。交换性让这个求值图经规范商分解，覆盖性使分解
恰为到旧传递载体的坍塌。分量的带谓词关系同时识别坍塌后的测度与投影表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 由各阶段的实际投影图组成、覆盖目标载体的相容锥。 -/
structure Dj_cover_cone_d (I : kpair_convention_l.Interpretation M) (α Q G Y S P : M.Domain) : Prop where
  function : M.IsSetFunction I P
  domain : M.IsDomainOf I α P
  projection : ∀ i f c X R, Rd_entry_d i f P → Rd_entry_d i c Q → Smdl_d I c X R →
    M.IsSetInjectionFromTo I f X Y ∧
      ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (Rd_entry_d x y R ↔ Rd_entry_d u v S)
  commute : ∀ i j f p q, It_map_d G i j f → Rd_entry_d i p P → Rd_entry_d j q P →
    ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z q → Rd_entry_d x z p
  cover : ∀ y, M.mem y Y → ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f

variable (e : Extensional M) in
private set_predicate Dj_cone_val_d / dj_cone_val_m (P u y) in M using e :=
  ⟪∃ i x f, kpair_sat_l(u,i,x) ∧ rd_entry0_sat_l(i,f,P) ∧ rd_entry0_sat_l(x,y,f)⟫

/-- 规范直极限的实际坍塌由任意覆盖锥确定。 -/
theorem Dj_limit_raw_d.readback_l (Z : M.Models ZF)
    {α L Q G A p H R q c C S E Y V d W P : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G)
    (raw : Dj_limit_raw_d α L Q G A p H R q c C S E)
    (cone : Dj_cover_cone_d (kp_pair_l (ZF.modelsKP Z)) α Q G Y W P)
    (ty : M.TransitiveSet Y) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y V W) :
    ∃ F, Wc_iso_d C E Y F ∧ Di_mark_d S Y F V ∧ Dj_lim_proj_d α q F P := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have sys := raw.1
  have lim := raw.2.1
  obtain_dep ⟨D,hQ⟩ := it_model_family_l k h.model_function h.model_domain
  have stage i (hi : M.mem i α) : ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d I c X R := by
    obtain_dep ⟨c,ic⟩ := (h.model_domain i).mp hi
    obtain_dep ⟨X,R,m⟩ := h.models i c ic
    exact ⟨c,X,R,ic,m⟩
  have leg {i f} (if' : Rd_entry_d i f P) : ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d I c X R ∧
      M.IsSetInjectionFromTo I f X Y := by
    obtain_dep ⟨c,X,R,ic,m⟩ := stage i ((cone.domain i).mpr ⟨f,if'⟩)
    exact ⟨c,X,R,ic,m,(cone.projection i f c X R if' ic m).1⟩
  let φ : BinarySchema 1 := { code := closedₛ dj_cone_val_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  have sat u y : φ.denote ρ u y ↔ Dj_cone_val_d P u y := readₛ dj_cone_val_sat_l Z.1 ..
  obtain_dep ⟨e,ef,ee⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := A) (target := Y)
    (fun u uA => by
      obtain_dep ⟨i,x,hi,ux,hx⟩ := (sys.tags.nodes u).mp uA
      obtain_dep ⟨f,if'⟩ := (cone.domain i).mp hi
      obtain_dep ⟨c,X,R,ic,m,j⟩ := leg if'
      obtain_dep ⟨y,_,xy⟩ := j.1.2.2 x ((ep_at_read_l hQ ic m.1).mp hx)
      exact ⟨y,(sat u y).mpr ⟨i,x,f,ux,if',xy⟩⟩)
    (fun u _ y z uy uz => by
      obtain_dep ⟨i,x,f,ux,if',xy⟩ := (sat u y).mp uy
      obtain_dep ⟨j,w,g,uw,jg,wz⟩ := (sat u z).mp uz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ux uw
      obtain rfl := cone.function.2 i f g if' jg
      obtain_dep ⟨_,_,_,_,_,m⟩ := leg if'
      exact m.1.1.2 x y z xy wz)
    (fun u y _ uy => by
      obtain_dep ⟨i,x,f,ux,if',xy⟩ := (sat u y).mp uy
      obtain_dep ⟨_,_,_,_,_,m⟩ := leg if'
      exact m.1.output_mem_of_pairMember xy)
  have read u y : Rd_entry_d u y e ↔ M.mem u A ∧ Dj_cone_val_d P u y :=
    (ee u y).trans (and_congr_right fun _ => sat u y)
  have respects {u v y z} (uv : Rd_entry_d u v H) (uy : Rd_entry_d u y e) (vz : Rd_entry_d v z e) : y = z := by
    obtain_dep ⟨_,i,x,f,ux,if',xy⟩ := (read u y).mp uy
    obtain_dep ⟨_,j,w,g,vw,jg,wz⟩ := (read v z).mp vz
    obtain_dep ⟨r,ij,xw⟩ := ((sys.arrows u v i j x w ux vw).mp uv).2.2
    obtain_dep ⟨_,_,_,_,_,m⟩ := leg if'
    exact m.1.1.2 x y z xy (cone.commute i j r f g ij if' jg x w z xw wz)
  have fiber {u v i y z} (ui : Rd_entry_d u i p) (vi : Rd_entry_d v i p)
      (uy : Rd_entry_d u y e) (vz : Rd_entry_d v z e) :
      (u = v ↔ y = z) ∧ (Rd_entry_d u v R ↔ Rd_entry_d y z W) := by
    obtain_dep ⟨uA,j,x,f,ux,jf,xy⟩ := (read u y).mp uy
    obtain_dep ⟨vA,l,w,g,vw,lg,wz⟩ := (read v z).mp vz
    have fp := fn0_function_l k sys.tags.projection
    have ej := fp.1.2 u j i ((sys.tags.index u j x ux).mpr uA) ui
    have el := fp.1.2 v l i ((sys.tags.index v l w vw).mpr vA) vi
    subst j l
    obtain rfl := cone.function.2 i f g jf lg
    obtain_dep ⟨c,X,R',ic,sm,m⟩ := leg jf
    refine ⟨⟨fun eq => ef.1.2 u y z uy (eq.symm ▸ vz),fun eq => ?_⟩,?_⟩
    · have ew := m.2 x w z (eq ▸ xy) wz
      exact kpair_unique_l M Z.1 (ew ▸ ux) vw
    · exact (dj_tag_rel_l sys.tags hQ ic sm.1 ux vw ui vi).trans
        ((cone.projection i f c X R' jf ic sm).2 x w y z xy wz)
  obtain_dep ⟨F,jF,law,rel,_⟩ := di_factor_embedding_l Z sys.system lim (fn0_of_function_l k ef)
    (fun _ _ _ _ => respects) (fun _ _ _ _ _ => fiber)
  have onto y (hy : M.mem y Y) : ∃ a, M.mem a C ∧ Rd_entry_d a y F := by
    obtain_dep ⟨i,f,x,if',xy⟩ := cone.cover y hy
    obtain_dep ⟨c,X,R,ic,m,inj⟩ := leg if'
    obtain_dep ⟨u,ux⟩ := I.total i x
    have uA := (sys.tags.nodes u).mpr ⟨i,x,(cone.domain i).mpr ⟨f,if'⟩,ux,c,X,R,ic,m.1,inj.1.input_mem_of_pairMember xy⟩
    obtain_dep ⟨a,ac,ua⟩ := lim.projection.2.1 u uA
    exact ⟨a,ac,law u a y ua ((read u y).mpr ⟨uA,i,x,f,ux,if',xy⟩)⟩
  have iso : Wc_iso_d C E Y F := by
    refine ⟨ty,fn0_of_function_l k jF.1,onto,fun a _ b _ y _ => jF.2 a b y,?_⟩
    intro a ac b bc x hx y hy ax by'
    have eq : a = b ↔ x = y := ⟨fun e => jF.1.1.2 a x y ax (e.symm ▸ by'),fun e => jF.2 a b y (e ▸ ax) by'⟩
    exact ((raw.2.2.2.2.1.2 a b).trans ((and_iff_right ac).trans ((and_iff_right bc).trans
      (and_congr (rel a b x y ax by') (not_congr eq))))).trans
      (((spred_read_l I k dst x y).2).trans ((and_iff_right hx).trans (and_iff_right hy)))
  have mark : Di_mark_d S Y F V := by
    intro y
    have read' a (ay : Rd_entry_d a y F) := (rel a a y y ay ay).trans (spred_read_l I k dst y y).1
    exact ⟨fun v => ⟨dst.2.1 y v,(onto y (dst.2.1 y v)).imp fun _ h => ⟨h.2,(read' _ h.2).mpr v⟩⟩,
      fun ⟨_,a,ay,aa⟩ => (read' a ay).mp aa⟩
  refine ⟨F,iso,mark,cone.function.1,cone.function.2,cone.domain,?_⟩
  intro i f if'
  obtain_dep ⟨c,X,R,ic,m,inj⟩ := leg if'
  refine ⟨inj.1.1.1,fun x y => ⟨?_,?_⟩⟩
  · intro xy
    obtain_dep ⟨u,ux⟩ := I.total i x
    have uA := (sys.tags.nodes u).mpr ⟨i,x,(cone.domain i).mpr ⟨f,if'⟩,ux,c,X,R,ic,m.1,inj.1.input_mem_of_pairMember xy⟩
    obtain_dep ⟨a,_,ua⟩ := lim.projection.2.1 u uA
    exact ⟨u,a,ux,ua,law u a y ua ((read u y).mpr ⟨uA,i,x,f,ux,if',xy⟩)⟩
  · rintro ⟨u,a,ux,ua,ay⟩
    obtain_dep ⟨z,_,uz⟩ := ef.2.2 u (lim.projection.bound_l ua).1
    have e := jF.1.1.2 a z y (law u a z ua uz) ay
    obtain_dep ⟨_,j,w,g,uw,jg,wy⟩ := (read u y).mp (e ▸ uz)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ux uw
    exact (cone.function.2 i f g if' jg).symm ▸ wy

end YesMetaZFC.SetTheory.InnerModel
