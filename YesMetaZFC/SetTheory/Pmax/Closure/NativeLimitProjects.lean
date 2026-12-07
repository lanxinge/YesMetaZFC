import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitImage
import YesMetaZFC.SetTheory.Pmax.Closure.NativeCommonModel
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform

section _merged_0_NativeLimitCollapse
/-! # 同一条件内的规范极限商及实际传递坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 背景传递极限锥覆盖整个目标，故从原商得到的因子满射。
    实际条件对同一份商作 Mostowski 坍塌，保留全部代表的取值方程。 -/
theorem cl_native_limit_collapse_l (Z : M.Models ZF) (k : W.Models KP) (sep : Sep_schema_d W)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω α T Q G A p H R c q C S : W.Domain} {d Y V P : M.Domain}
    (nw : M.IsOmega (e ω)) (diag : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e α) (e T) (e Q) (e G))
    (system : It_system_d α T Q G A p H R) (limit : Di_limit_d A p H R q C S)
    (model : Smdl_d (kp_pair_l k) c C S) (tr : M.TransitiveSet Y) (sm : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y V)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e α) (e Q) (e G) d Y V P) :
    ∃ X j, Wc_iso_d C S X j ∧ e X = Y ∧
      ∀ a i x f z y, KPair_d M a i x → Rd_entry_d i f P →
        Rd_entry_d a z (e q) → Rd_entry_d x y f → Rd_entry_d z y (e j) := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have s := cl_it_system_image_l K k e ei full system
  have l := cl_di_limit_image_l K k e ei full limit
  have src := image_smdl_l e ei full k K model
  have inc : M.MemberSubset (e α) (e α) := fun _ hi => hi
  have ls i j : Rd_entry_d i j (e T) ↔ M.mem i (e α) ∧ M.mem j (e α) ∧ Rd_entry_d i j (e T) :=
    ⟨fun h => ⟨(diag.order.bound i j h).1,(diag.order.bound i j h).2,h⟩,fun h => h.2.2⟩
  have elem := s.elementary_l Z nw diag inc ls
  obtain_dep ⟨f,m,law⟩ := it_embedding_factor_l Z nw diag inc s elem l src cone.toIt_embedding_d
  have onto y (hy : M.mem y Y) : ∃ z, M.mem z (e C) ∧ Rd_entry_d z y f := by
    obtain_dep ⟨i,g,x,ig,xy⟩ := cone.cover y hy
    have hi := (cone.domain i).mpr ⟨g,ig⟩
    obtain_dep ⟨b,A₀,R₀,ib,ms⟩ := diag.model_l Z hi
    have hx := (cone.elementary i g b A₀ R₀ ig ib ms).1.1.input_mem_of_pairMember xy
    obtain_dep ⟨a,tag⟩ := I.total i x
    have ha := (s.tags.nodes a).mpr ⟨i,x,hi,tag,b,A₀,R₀,ib,ms.1,hx⟩
    obtain_dep ⟨z,hz,az⟩ := l.projection.2.1 a ha
    exact ⟨z,hz,law a i x g z y tag ig az xy⟩
  have iso : Wc_iso_d (e C) (e S) Y f :=
    ⟨tr,fn0_of_function_l K m.1.1,onto,fun a _ b _ z _ az bz => m.1.2 a b z az bz,
      fun a _ b _ u hu v hv au bv => (m.relation_l I Z nw src sm.1 au bv).trans
        ⟨fun h => ((sm.2 u v).mp h).2.2,fun h => (sm.2 u v).mpr ⟨hu,hv,h⟩⟩⟩
  obtain_dep ⟨X,j,col,eX,ej⟩ := cl_collapse_pull_l Z k sep e ei full iso
  exact ⟨X,j,col,eX,ej.symm ▸ law⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_NativeLimitCollapse

section _merged_1_NativeLimitProjects
/-! # 从条件内同一坍塌构造整张极限腿图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 用带标号载体界定去标签公式。整张腿表由有界指标的统一化收集。 -/
theorem cl_native_limit_projects_l (k : W.Models KP) {ω α T Q G A p H R r Y : W.Domain}
    (d : It_diagram_d (kp_pair_l k) ω α T Q G) (s : It_system_d α T Q G A p H R)
    (rfn : Fn0_d A Y r) {κ : W.Domain} (sub : W.MemberSubset α κ) (uniform : Sc_uniform_schema_d W κ) :
    ∃ F, W.IsSetFunction (kp_pair_l k) F ∧ W.IsDomainOf (kp_pair_l k) α F ∧
      ∀ i f, Rd_entry_d i f F ↔ W.mem i α ∧ It_project_d r i f := by
  let I := kp_pair_l k
  obtain_dep ⟨D,qfn⟩ := d.family_kp_l k
  let φ : BinarySchema 1 := {code := closedₛ it_project_m (.bound 2) (.bound 1) .newest}
  let ρ : Env W 1 := ⟨fun _ => r,fun _ => r⟩
  have sat i f : φ.denote ρ i f ↔ It_project_d r i f := readₛ it_project_sat_l k.1 ..
  obtain_dep ⟨F,_,ff,read⟩ := uniform φ ρ α sub (by
    intro i hi
    obtain_dep ⟨c,ic⟩ := (d.model_domain i).mp hi
    obtain_dep ⟨X,S,sm⟩ := d.models i c ic
    let ψ : Delta0BinarySchema 3 := {
      code := closedₛ Formula.existsMem (.bound 2) (.conj (kpair0_m .newest (.bound 4) (.bound 2))
        (rd_entry0_m .newest (.bound 1) (.bound 5)))
      delta0 := deltaₛ .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)) }
    let η : Env W 3 := ⟨fun j => [A,i,r].get j,fun _ => A⟩
    have sat' x y : ψ.toBinarySchema.denote η x y ↔ ∃ a, W.mem a A ∧ KPair_d W a i x ∧ Rd_entry_d a y r := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
        kpair0_sat_l k.1,rd_entry0_sat_l k.1]
      rfl
    obtain_dep ⟨f,fn,hf⟩ := co_bounded_graph_l k ψ η (A := X) (B := Y) (by
      intro x hx
      obtain_dep ⟨a,tag⟩ := I.total i x
      have ha := (s.tags.nodes a).mpr ⟨i,x,hi,tag,c,X,S,ic,sm.1,hx⟩
      obtain_dep ⟨y,hy,ay⟩ := rfn.2.1 a ha
      exact ⟨y,hy,(sat' x y).mpr ⟨a,ha,tag,ay⟩⟩) (by
      intro x _ y z hy hz
      obtain_dep ⟨a,ha,tag,ay⟩ := (sat' x y).mp hy
      obtain_dep ⟨b,_,tag',bz⟩ := (sat' x z).mp hz
      exact rfn.2.2 a ha y (rfn.bound_l ay).2 z (rfn.bound_l bz).2 ay
        (kpair_unique_l W k.1 tag' tag ▸ bz))
    refine ⟨f,(sat i f).mpr ⟨(fn0_function_l k fn).1.1,fun x y => ?_⟩⟩
    exact (hf x y).trans ⟨fun ⟨_,h⟩ => by
      obtain_dep ⟨a,_,tag,ay⟩ := (sat' x y).mp h
      exact ⟨a,tag,ay⟩,
      fun ⟨a,tag,ay⟩ => by
        have ha := (rfn.bound_l ay).1
        exact ⟨(ep_at_read_l qfn ic sm.1).mp (s.tags.at_l ha tag),(sat' x y).mpr ⟨a,ha,tag,ay⟩⟩⟩)
  have hf := fn0_function_l k ff
  refine ⟨F,hf.1,hf.2.1,fun i f => ⟨fun h => ⟨(ff.bound_l h).1,(sat i f).mp (read i f h)⟩,?_⟩⟩
  rintro ⟨hi,hf'⟩
  obtain_dep ⟨g,_,ig⟩ := ff.2.1 i hi
  exact (It_project_d.unique_l k.1 ((sat i g).mp (read i g ig)) hf') ▸ ig

/-- 条件实际构造的投影腿表逐项等于用于验证良基性的那张背景腿表。 -/
theorem cl_limit_projects_identify_l (Z : M.Models ZF) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω α T Q G A C X r j b F : W.Domain} {d R P : M.Domain}
    (diag : It_diagram_d (kp_pair_l k) ω α T Q G)
    {p S : W.Domain} (tags : It_tag_d α Q A p S)
    (q : Fn0_d A C r) (col : Fn0_d C X j) (comp : Cp0_d A C X r j b)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e α) (e Q) (e G) d (e X) R P)
    (law : ∀ a i x f z y, KPair_d M a i x → Rd_entry_d i f P →
      Rd_entry_d a z (e r) → Rd_entry_d x y f → Rd_entry_d z y (e j))
    (ff : W.IsSetFunction (kp_pair_l k) F) (fd : W.IsDomainOf (kp_pair_l k) α F)
    (project : ∀ i f, Rd_entry_d i f F ↔ W.mem i α ∧ It_project_d b i f) :
    e F = P := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have rd a b F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F
  have mem {a b} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have funF := cl_fn_domain_image_l K k e ei full ff fd
  obtain_dep ⟨D,qfn⟩ := diag.family_kp_l k
  have jfn := image_fn0_weak_l k K.1 e ei full col
  have same {i f : W.Domain} {g : M.Domain} (ig : Rd_entry_d (e i) g P)
      (pr : W.mem i α ∧ It_project_d b i f) : e f = g := by
    obtain_dep ⟨c,ic⟩ := (diag.model_domain i).mp pr.1
    obtain_dep ⟨Y,V,sm⟩ := diag.models i c ic
    have gfn := (cone.elementary (e i) g (e c) (e Y) (e V) ig ((rd i c Q).mp ic)
      (image_smdl_l e ei full k K sm)).1.1
    have tag_at {x a : W.Domain} (tag : KPair_d W a i x) (ha : W.mem a A) : W.mem x Y :=
      (ep_at_read_l qfn ic sm.1).mp (tags.at_l ha tag)
    have ffn : Fn0_d Y X f := by
      refine ⟨?_,?_,?_⟩
      · intro u hu
        obtain_dep ⟨x,y,tag⟩ := pr.2.1 u hu
        obtain_dep ⟨a,ax,ay⟩ := (pr.2.2 x y).mp ⟨u,tag,hu⟩
        exact ⟨x,tag_at ax (comp.1.bound_l ay).1,y,(comp.1.bound_l ay).2,tag⟩
      · intro x hx
        obtain_dep ⟨a,tag⟩ := (kp_pair_l k).total i x
        have ha := (tags.nodes a).mpr ⟨i,x,pr.1,tag,c,Y,V,ic,sm.1,hx⟩
        obtain_dep ⟨y,hy,ay⟩ := comp.1.2.1 a ha
        exact ⟨y,hy,(pr.2.2 x y).mpr ⟨a,tag,ay⟩⟩
      · intro x _ y _ z _ xy xz
        obtain_dep ⟨a,ax,ay⟩ := (pr.2.2 x y).mp xy
        obtain_dep ⟨b,bx,bz⟩ := (pr.2.2 x z).mp xz
        exact comp.1.2.2 a (comp.1.bound_l ay).1 y (comp.1.bound_l ay).2 z (comp.1.bound_l bz).2
          ay (kpair_unique_l W k.1 bx ax ▸ bz)
    apply (image_fn0_weak_l k K.1 e ei full ffn).ext_l Z.1 (fn0_of_function_l K gfn)
    intro x hx
    obtain ⟨x,hx₀,rfl⟩ := (full Y x).mp hx
    obtain_dep ⟨y,_,xy⟩ := ffn.2.1 x hx₀
    obtain_dep ⟨a,tag,ay⟩ := (pr.2.2 x y).mp xy
    obtain_dep ⟨z,az,zy⟩ := (comp.entry_l q col).mp ay
    obtain_dep ⟨v,_,xv⟩ := gfn.2.2 (e x) (mem.mpr hx₀)
    have zv := law (e a) (e i) (e x) g (e z) v (image_kpair_l e full tag) ig ((rd a z r).mp az) xv
    have eq := jfn.2.2 (e z)
      (mem.mpr (col.bound_l zy).1) (e y) (mem.mpr (col.bound_l zy).2) v
      (jfn.bound_l zv).2 ((rd z y j).mp zy) zv
    exact ⟨e y,(rd x y f).mp xy,eq.symm ▸ xv⟩
  apply funF.1.1.eq_of_pairMember_iff Z.1 cone.function.1
  intro i f
  constructor
  · intro it
    obtain_dep ⟨i,f,it₀,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full it
    have h := (project i f).mp it₀
    obtain_dep ⟨g,ig⟩ := (cone.domain (e i)).mp (mem.mpr h.1)
    exact same ig h ▸ ig
  · intro it
    obtain ⟨i,hi,rfl⟩ := (full α i).mp ((cone.domain i).mpr ⟨f,it⟩)
    obtain_dep ⟨g,ig⟩ := (fd i).mp hi
    exact same it ((project i g).mp ig) ▸ (rd i g F).mp ig

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NativeLimitProjects
