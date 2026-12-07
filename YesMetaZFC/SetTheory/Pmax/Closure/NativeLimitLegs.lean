import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitTable

/-! # 条件内共同极限入腿的原图比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 共同腿的每条边来自同一实际逐列腿表。成员满性反映有序对、列码和原箭头的见证。 -/
theorem cl_limit_legs_image_l (K : M.Models KP) (k : W.Models KP) (e : W.Domain → M.Domain)
    (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {α C D : W.Domain} (h : Cl_limit_legs_d k α C D) :
    Cl_limit_legs_d K (e α) (e C) (e D) := by
  have rd a b F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F
  have pull {F : W.Domain} {a b : M.Domain} (ab : Rd_entry_d a b (e F)) :=
    cl_image_entry_pull_l K k e ei full ab
  have tag {r : W.Domain} {v : Fin 4 → W.Domain} :=
    cl_tuple_image_l K.1 k.1 e ei full (v := v) (p := r)
  have f := cl_fn_domain_image_l K k e ei full h.function h.domain
  refine ⟨f.1,f.2,?_⟩
  intro t j tj
  obtain_dep ⟨t,j,tj₀,rfl,rfl⟩ := pull tj
  obtain ⟨edges,graph⟩ := h.edges t j tj₀
  refine ⟨fun x y => ⟨?_,?_⟩,?_⟩
  · intro xy
    obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    obtain_dep ⟨i,r,f,v,ir,code,tf,xy'⟩ := (edges x y).mp xy₀
    exact_pack ⟨e i,e r,e f,fun a => e (v a),(rd i r C).mp ir,tag.mp code,(rd t f (v 3)).mp tf,(rd x y f).mp xy'⟩
  · rintro ⟨i,r,f,v,ir,code,tf,xy⟩
    obtain_dep ⟨i,r,ir₀,rfl,rfl⟩ := pull ir
    obtain ⟨v₀,eq⟩ := cl_tuple_coordinates_l e full code
    rw [← eq] at code tf
    obtain_dep ⟨t',f,tf₀,et,rfl⟩ := pull tf
    obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    exact (rd x y j).mp ((edges x y).mpr ⟨i,r,f,v₀,ir₀,tag.mpr code,ei et ▸ tf₀,xy₀⟩)
  · intro p hp
    obtain ⟨p,hp₀,rfl⟩ := (full j p).mp hp
    obtain_dep ⟨x,y,tag⟩ := graph p hp₀
    exact ⟨e x,e y,image_kpair_l e full tag⟩

/-- 共同入腿的值域并由两次实际值域和一次并集形成。 -/
theorem cl_limit_leg_range_l (k : W.Models KP) {D : W.Domain} :
    ∃ V, ∀ y, W.mem y V ↔ ∃ t j x, Rd_entry_d t j D ∧ Rd_entry_d x y j := by
  obtain ⟨B,hB⟩ := rd_fun_exists_l k .range D D D
  obtain ⟨U,hU⟩ := KP.exists_union k B
  obtain ⟨V,hV⟩ := rd_fun_exists_l k .range U U U
  refine ⟨V,fun y => ⟨?_,?_⟩⟩
  · intro yV
    obtain_dep ⟨x,p,tag,hp⟩ := (hV y).mp yV
    obtain_dep ⟨j,jB,pj⟩ := (hU p).mp hp
    obtain ⟨t,tj⟩ := (hB j).mp jB
    exact_pack ⟨t,j,x,tj,p,tag,pj⟩
  · rintro ⟨t,j,x,tj,p,tag,pj⟩
    exact (hV y).mpr ⟨x,p,tag,(hU p).mpr ⟨j,(hB j).mpr ⟨t,tj⟩,pj⟩⟩

end YesMetaZFC.SetTheory.Pmax
