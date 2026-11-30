import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitCollapse
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform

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
  obtain ⟨D,qfn⟩ := d.family_kp_l k
  let φ : BinarySchema 1 := {code := closedₛ it_project_m (.bound 2) (.bound 1) .newest}
  let ρ : Env W 1 := ⟨fun _ => r,fun _ => r⟩
  have sat i f : φ.denote ρ i f ↔ It_project_d r i f := readₛ it_project_sat_l k.1 ..
  obtain ⟨F,_,ff,read⟩ := uniform φ ρ α sub (by
    intro i hi
    obtain ⟨c,ic⟩ := (d.model_domain i).mp hi
    obtain ⟨X,S,sm⟩ := d.models i c ic
    let ψ : Delta0BinarySchema 3 := {
      code := closedₛ Formula.existsMem (.bound 2) (.conj (kpair0_m .newest (.bound 4) (.bound 2))
        (rd_entry0_m .newest (.bound 1) (.bound 5)))
      delta0 := deltaₛ .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)) }
    let η : Env W 3 := ⟨fun j => [A,i,r].get j,fun _ => A⟩
    have sat' x y : ψ.toBinarySchema.denote η x y ↔ ∃ a, W.mem a A ∧ KPair_d W a i x ∧ Rd_entry_d a y r := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
        kpair0_sat_l k.1,rd_entry0_sat_l k.1]
      rfl
    obtain ⟨f,fn,hf⟩ := co_bounded_graph_l k ψ η (A := X) (B := Y) (by
      intro x hx
      obtain ⟨a,tag⟩ := I.total i x
      have ha := (s.tags.nodes a).mpr ⟨i,x,hi,tag,c,X,S,ic,sm.1,hx⟩
      obtain ⟨y,hy,ay⟩ := rfn.2.1 a ha
      exact ⟨y,hy,(sat' x y).mpr ⟨a,ha,tag,ay⟩⟩) (by
      intro x _ y z hy hz
      obtain ⟨a,ha,tag,ay⟩ := (sat' x y).mp hy
      obtain ⟨b,_,tag',bz⟩ := (sat' x z).mp hz
      exact rfn.2.2 a ha y (rfn.bound_l ay).2 z (rfn.bound_l bz).2 ay
        (kpair_unique_l W k.1 tag' tag ▸ bz))
    refine ⟨f,(sat i f).mpr ⟨(fn0_function_l k fn).1.1,fun x y => ?_⟩⟩
    exact (hf x y).trans ⟨fun ⟨_,h⟩ => by
      obtain ⟨a,_,tag,ay⟩ := (sat' x y).mp h
      exact ⟨a,tag,ay⟩,
      fun ⟨a,tag,ay⟩ => by
        have ha := (rfn.bound_l ay).1
        exact ⟨(ep_at_read_l qfn ic sm.1).mp (s.tags.at_l ha tag),(sat' x y).mpr ⟨a,ha,tag,ay⟩⟩⟩)
  have hf := fn0_function_l k ff
  refine ⟨F,hf.1,hf.2.1,fun i f => ⟨fun h => ⟨(ff.bound_l h).1,(sat i f).mp (read i f h)⟩,?_⟩⟩
  rintro ⟨hi,hf'⟩
  obtain ⟨g,_,ig⟩ := ff.2.1 i hi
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
  obtain ⟨D,qfn⟩ := diag.family_kp_l k
  have jfn := image_fn0_weak_l k K.1 e ei full col
  have same {i f : W.Domain} {g : M.Domain} (ig : Rd_entry_d (e i) g P)
      (pr : W.mem i α ∧ It_project_d b i f) : e f = g := by
    obtain ⟨c,ic⟩ := (diag.model_domain i).mp pr.1
    obtain ⟨Y,V,sm⟩ := diag.models i c ic
    have gfn := (cone.elementary (e i) g (e c) (e Y) (e V) ig ((rd i c Q).mp ic)
      (image_smdl_l e ei full k K sm)).1.1
    have tag_at {x a : W.Domain} (tag : KPair_d W a i x) (ha : W.mem a A) : W.mem x Y :=
      (ep_at_read_l qfn ic sm.1).mp (tags.at_l ha tag)
    have ffn : Fn0_d Y X f := by
      refine ⟨?_,?_,?_⟩
      · intro u hu
        obtain ⟨x,y,tag⟩ := pr.2.1 u hu
        obtain ⟨a,ax,ay⟩ := (pr.2.2 x y).mp ⟨u,tag,hu⟩
        exact ⟨x,tag_at ax (comp.1.bound_l ay).1,y,(comp.1.bound_l ay).2,tag⟩
      · intro x hx
        obtain ⟨a,tag⟩ := (kp_pair_l k).total i x
        have ha := (tags.nodes a).mpr ⟨i,x,pr.1,tag,c,Y,V,ic,sm.1,hx⟩
        obtain ⟨y,hy,ay⟩ := comp.1.2.1 a ha
        exact ⟨y,hy,(pr.2.2 x y).mpr ⟨a,tag,ay⟩⟩
      · intro x _ y _ z _ xy xz
        obtain ⟨a,ax,ay⟩ := (pr.2.2 x y).mp xy
        obtain ⟨b,bx,bz⟩ := (pr.2.2 x z).mp xz
        exact comp.1.2.2 a (comp.1.bound_l ay).1 y (comp.1.bound_l ay).2 z (comp.1.bound_l bz).2
          ay (kpair_unique_l W k.1 bx ax ▸ bz)
    apply (image_fn0_weak_l k K.1 e ei full ffn).ext_l Z.1 (fn0_of_function_l K gfn)
    intro x hx
    obtain ⟨x,hx₀,rfl⟩ := (full Y x).mp hx
    obtain ⟨y,_,xy⟩ := ffn.2.1 x hx₀
    obtain ⟨a,tag,ay⟩ := (pr.2.2 x y).mp xy
    obtain ⟨z,az,zy⟩ := (comp.entry_l q col).mp ay
    obtain ⟨v,_,xv⟩ := gfn.2.2 (e x) (mem.mpr hx₀)
    have zv := law (e a) (e i) (e x) g (e z) v (image_kpair_l e full tag) ig ((rd a z r).mp az) xv
    have eq := jfn.2.2 (e z)
      (mem.mpr (col.bound_l zy).1) (e y) (mem.mpr (col.bound_l zy).2) v
      (jfn.bound_l zv).2 ((rd z y j).mp zy) zv
    exact ⟨e y,(rd x y f).mp xy,eq.symm ▸ xv⟩
  apply funF.1.1.eq_of_pairMember_iff Z.1 cone.function.1
  intro i f
  constructor
  · intro it
    obtain ⟨i,f,it₀,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full it
    have h := (project i f).mp it₀
    obtain ⟨g,ig⟩ := (cone.domain (e i)).mp (mem.mpr h.1)
    exact same ig h ▸ ig
  · intro it
    obtain ⟨i,hi,rfl⟩ := (full α i).mp ((cone.domain i).mpr ⟨f,it⟩)
    obtain ⟨g,ig⟩ := (fd i).mp hi
    exact same it ((project i g).mp ig) ▸ (rd i g F).mp ig

end YesMetaZFC.SetTheory.Pmax
