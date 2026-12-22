import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemSyntax
import YesMetaZFC.Model.SetTheory.DirectedSystem.TransitiveImage

/-! # 带标号迭代系统的传递绝对性

模型码、分量元素与过渡箭头通过旧关系表读取。成员满嵌入不增加这些表的条目，
所以传递后仍是同一带标号系统，供规范直极限的证书验证调用。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (k : M.Models KP) (l : N.Models KP)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include k l ei full

private theoremₛ image_entry_l {x y F} : Rd_entry_d x y F ↔ Rd_entry_d (e x) (e y) (e F) :=
  image_entry_iff_l e ei full (KP.exists_pair k) l.1 x y F

theoremₛ it_map_pull_l {G} {i j f} (h : It_map_d (e G) i j f) :
    ∃ a b g, It_map_d G a b g ∧ e a = i ∧ e b = j ∧ e g = f := by
  obtain_dep ⟨p, t, pf⟩ := h
  obtain_dep ⟨q, g, qg, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full pf
  balance via [image_kpair_pull_l k l.1 e ei full t]

theoremₛ it_map_image_l {G i j f} : It_map_d G i j f ↔ It_map_d (e G) (e i) (e j) (e f) := by
  refine ⟨fun ⟨p, hp, pf⟩ => ⟨e p, image_kpair_l e full hp, (image_entry_l k l e ei full).mp pf⟩, ?_⟩
  intro h
  obtain_dep ⟨a, b, g, h, ha, hb, hg⟩ := it_map_pull_l k l e ei full h
  exact ei ha ▸ ei hb ▸ ei hg ▸ h

private theoremₛ ep_at_image_l {Q} {i x} : Ep_at_d (e Q) i x ↔
    ∃ a b, Ep_at_d Q a b ∧ e a = i ∧ e b = x := by
  constructor
  · rintro ⟨c, C, R, ic, tag, hx⟩
    obtain_dep ⟨i₀, c₀, iC, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full ic
    obtain_dep ⟨C₀, R₀, tag₀, rfl, rfl⟩ := image_kpair_pull_l k l.1 e ei full tag
    balance via [full]
  · rintro ⟨a, b, ⟨c, C, R, ac, tag, hb⟩, rfl, rfl⟩
    exact ⟨e c, e C, e R, (image_entry_l k l e ei full).mp ac, image_kpair_l e full tag,
      (image_member_l e ei full).mpr hb⟩

private theoremₛ ep_rel_image_l {Q i x y} : Ep_rel_d Q i x y ↔ Ep_rel_d (e Q) (e i) (e x) (e y) := by
  refine ⟨fun ⟨c, C, R, ic, tag, xy⟩ => ⟨e c, e C, e R, (image_entry_l k l e ei full).mp ic,
    image_kpair_l e full tag, (image_entry_l k l e ei full).mp xy⟩, ?_⟩
  rintro ⟨c, C, R, ic, tag, xy⟩
  obtain_dep ⟨i₀, c₀, ic₀, ei₀, rfl⟩ := image_entry_pull_l k l.1 e ei full ic
  obtain_dep ⟨C₀, R₀, tag₀, rfl, rfl⟩ := image_kpair_pull_l k l.1 e ei full tag
  exact ⟨c₀, C₀, R₀, ei ei₀ ▸ ic₀, tag₀, (image_entry_l k l e ei full).mpr xy⟩

theoremₛ It_tag_d.image_l {B Q A p R} (h : It_tag_d B Q A p R) :
    It_tag_d (e B) (e Q) (e A) (e p) (e R) := by
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  have read {x y F : M.Domain} : Rd_entry_d x y F ↔ Rd_entry_d (e x) (e y) (e F) :=
    image_entry_l k l e ei full
  have pr := fn0_of_function_l l (KP.kp_function_from_to_image_l k l e ei full (fn0_function_l k h.projection))
  refine ⟨?_, pr, ?_, ?_⟩
  · intro u
    constructor
    · intro hu
      obtain_dep ⟨a, ha, rfl⟩ := (full A u).mp hu
      obtain_dep ⟨i, x, hi, t, hx⟩ := (h.nodes a).mp ha
      exact ⟨e i, e x, mem.mpr hi, image_kpair_l e full t, (ep_at_image_l k l e ei full).mpr ⟨i, x, hx, rfl, rfl⟩⟩
    · rintro ⟨i, x, hi, t, hx⟩
      obtain_dep ⟨j, y, hy, rfl, rfl⟩ := (ep_at_image_l k l e ei full).mp hx
      obtain_dep ⟨a, ta⟩ := (kp_pair_l k).total j y
      have eq := kpair_unique_l N l.1 (image_kpair_l e full ta) t
      exact eq ▸ mem.mpr ((h.nodes a).mpr ⟨j, y, mem.mp hi, ta, hy⟩)
  · intro u i x pair
    refine ⟨fun h => (pr.bound_l h).1, fun hu => ?_⟩
    obtain_dep ⟨a, ha, rfl⟩ := (full A u).mp hu
    obtain_dep ⟨j, y, p, rfl, rfl⟩ := image_kpair_pull_l k l.1 e ei full pair
    exact read.mp ((h.index a j y p).mpr ha)
  · intro u v
    constructor
    · intro uv
      obtain_dep ⟨a, b, ab, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full uv
      obtain_dep ⟨ha, hb, i, x, y, ax, by', xy⟩ := (h.relations a b).mp ab
      exact ⟨mem.mpr ha, mem.mpr hb, e i, e x, e y, image_kpair_l e full ax, image_kpair_l e full by',
        (ep_rel_image_l k l e ei full).mp xy⟩
    · rintro ⟨hu, hv, i, x, y, ux, vy, xy⟩
      obtain_dep ⟨a, ha, rfl⟩ := (full A u).mp hu
      obtain_dep ⟨b, hb, rfl⟩ := (full A v).mp hv
      obtain_dep ⟨j, x₀, ax, rfl, rfl⟩ := image_kpair_pull_l k l.1 e ei full ux
      obtain_dep ⟨j', y₀, by', ej, rfl⟩ := image_kpair_pull_l k l.1 e ei full vy
      have eq : j' = j := ei ej
      subst j'
      exact read.mp ((h.relations a b).mpr ⟨ha, hb, j, x₀, y₀, ax, by', (ep_rel_image_l k l e ei full).mpr xy⟩)

theoremₛ It_rows_d.image_l {B Q G A p H R} (h : It_rows_d B Q G A p H R) :
    It_rows_d (e B) (e Q) (e G) (e A) (e p) (e H) (e R) := by
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  have read {x y F : M.Domain} : Rd_entry_d x y F ↔ Rd_entry_d (e x) (e y) (e F) :=
    image_entry_l k l e ei full
  have arrow {i j x y : M.Domain} : It_arrow_d G i j x y ↔ It_arrow_d (e G) (e i) (e j) (e x) (e y) := by
    refine ⟨fun ⟨f, ij, xy⟩ => ⟨e f, (it_map_image_l k l e ei full).mp ij, read.mp xy⟩, ?_⟩
    rintro ⟨g, ij, xy⟩
    obtain_dep ⟨_, _, f, _, _, _, rfl⟩ := it_map_pull_l k l e ei full ij
    exact ⟨f, (it_map_image_l k l e ei full).mpr ij, read.mpr xy⟩
  have bound u v (uv : Rd_entry_d u v (e H)) : N.mem u (e A) ∧ N.mem v (e A) := by
    obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full uv
    exact ⟨mem.mpr (h.bound a b ab).1,mem.mpr (h.bound a b ab).2⟩
  refine ⟨h.tags.image_l k l e ei full,bound,?_⟩
  intro u v i j x y ux vy
  have at_mem (hu : N.mem u (e A)) (hv : N.mem v (e A)) :
      Rd_entry_d u v (e H) ↔ It_arrow_d (e G) i j x y := by
    obtain_dep ⟨a, ha, rfl⟩ := (full A u).mp hu
    obtain_dep ⟨b, hb, rfl⟩ := (full A v).mp hv
    obtain_dep ⟨i₀, x₀, ax, rfl, rfl⟩ := image_kpair_pull_l k l.1 e ei full ux
    obtain_dep ⟨j₀, y₀, by', rfl, rfl⟩ := image_kpair_pull_l k l.1 e ei full vy
    exact read.symm.trans ((h.arrows a b i₀ j₀ x₀ y₀ ax by').trans
      ((and_iff_right ha).trans ((and_iff_right hb).trans arrow)))
  exact ⟨fun uv => ⟨(bound u v uv).1, (bound u v uv).2,
    (at_mem (bound u v uv).1 (bound u v uv).2).mp uv⟩,
    fun ⟨hu, hv, xy⟩ => (at_mem hu hv).mpr xy⟩

theoremₛ It_system_d.image_l {B L Q G A p H R} (h : It_system_d B L Q G A p H R) :
    It_system_d (e B) (e L) (e Q) (e G) (e A) (e p) (e H) (e R) :=
  ⟨h.toIt_rows_d.image_l k l e ei full,h.system.image_l k l e ei full⟩

end YesMetaZFC.SetTheory.LargeCardinal
