import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 定向系统及规范直极限的传递绝对性

所有顶点和过渡关系均由实际集合给定。把外模型中出现的条目拉回后，
原分量的共同后继与等价类规格仍刻画同一个规范商。
-/

namespace YesMetaZFC.SetTheory.Internal
open InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (k : M.Models KP) (l : N.Models KP)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include k l ei full

theorem Di_order_d.image_l {J L : M.Domain} (h : Di_order_d J L) : Di_order_d (e J) (e L) := by
  have edge {i j : M.Domain} : Rd_entry_d i j L ↔ Rd_entry_d (e i) (e j) (e L) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 i j L
  have mem {i : M.Domain} := image_member_l e ei full (a := i) (b := J)
  have bound {i j : N.Domain} (ij : Rd_entry_d i j (e L)) : N.mem i (e J) ∧ N.mem j (e J) := by
    obtain_dep ⟨a, b, ab, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full ij
    exact ⟨mem.mpr (h.bound a b ab).1, mem.mpr (h.bound a b ab).2⟩
  refine ⟨?_, ?_, fun _ _ => bound, ?_⟩
  · intro i hi
    obtain_dep ⟨a, ha, rfl⟩ := (full J i).mp hi
    exact edge.mp (h.refl a ha)
  · intro i j m ij jm
    obtain_dep ⟨a, _, rfl⟩ := (full J i).mp (bound ij).1
    obtain_dep ⟨b, _, rfl⟩ := (full J j).mp (bound ij).2
    obtain_dep ⟨c, _, rfl⟩ := (full J m).mp (bound jm).2
    exact edge.mp (h.trans a b c (edge.mpr ij) (edge.mpr jm))
  · intro i j hi hj
    obtain_dep ⟨a, ha, rfl⟩ := (full J i).mp hi
    obtain_dep ⟨b, hb, rfl⟩ := (full J j).mp hj
    obtain_dep ⟨c, hc, ac, bc⟩ := h.directed a b ha hb
    exact ⟨e c, mem.mpr hc, edge.mp ac, edge.mp bc⟩

theorem Di_system_d.image_l {J L A p T R : M.Domain} (h : Di_system_d J L A p T R) :
    Di_system_d (e J) (e L) (e A) (e p) (e T) (e R) := by
  have read {x y F : M.Domain} : Rd_entry_d x y F ↔ Rd_entry_d (e x) (e y) (e F) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 x y F
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  have idx := fn0_of_function_l l (KP.kp_function_from_to_image_l k l e ei full (fn0_function_l k h.index))
  have bound {x y : N.Domain} (xy : Rd_entry_d x y (e T)) : N.mem x (e A) ∧ N.mem y (e A) := by
    obtain_dep ⟨a, b, ab, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full xy
    exact ⟨mem.mpr (h.bound a b ab).1, mem.mpr (h.bound a b ab).2⟩
  refine ⟨h.order.image_l k l e ei full, idx, fun _ _ => bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y i j xi yj xy
    obtain_dep ⟨a, _, rfl⟩ := (full A x).mp (idx.bound_l xi).1
    obtain_dep ⟨b, _, rfl⟩ := (full A y).mp (idx.bound_l yj).1
    obtain_dep ⟨i₀, _, rfl⟩ := (full J i).mp (idx.bound_l xi).2
    obtain_dep ⟨j₀, _, rfl⟩ := (full J j).mp (idx.bound_l yj).2
    exact read.mp (h.forward a b i₀ j₀ (read.mpr xi) (read.mpr yj) (read.mpr xy))
  · intro x hx
    obtain_dep ⟨a, ha, rfl⟩ := (full A x).mp hx
    exact read.mp (h.identity a ha)
  · intro x y z xy yz
    obtain_dep ⟨a, _, rfl⟩ := (full A x).mp (bound xy).1
    obtain_dep ⟨b, _, rfl⟩ := (full A y).mp (bound xy).2
    obtain_dep ⟨c, _, rfl⟩ := (full A z).mp (bound yz).2
    exact read.mp (h.comp a b c (read.mpr xy) (read.mpr yz))
  · intro x i j xi ij
    obtain_dep ⟨a, _, rfl⟩ := (full A x).mp (idx.bound_l xi).1
    obtain_dep ⟨i₀, _, rfl⟩ := (full J i).mp (idx.bound_l xi).2
    obtain_dep ⟨j₀, _, rfl⟩ := (full J j).mp ((h.order.image_l k l e ei full).bound _ _ ij).2
    obtain_dep ⟨b, bj, ab⟩ := h.total a i₀ j₀ (read.mpr xi) (read.mpr ij)
    exact ⟨e b, read.mp bj, read.mp ab⟩
  · intro x y z j yj zj xy xz
    obtain_dep ⟨a, _, rfl⟩ := (full A x).mp (bound xy).1
    obtain_dep ⟨b, _, rfl⟩ := (full A y).mp (bound xy).2
    obtain_dep ⟨c, _, rfl⟩ := (full A z).mp (bound xz).2
    obtain_dep ⟨j₀, _, rfl⟩ := (full J j).mp (idx.bound_l yj).2
    exact congrArg e (h.unique a b c j₀ (read.mpr yj) (read.mpr zj) (read.mpr xy) (read.mpr xz))
  · intro x y z i xi yi xz yz
    obtain_dep ⟨a, _, rfl⟩ := (full A x).mp (bound xz).1
    obtain_dep ⟨b, _, rfl⟩ := (full A y).mp (bound yz).1
    obtain_dep ⟨c, _, rfl⟩ := (full A z).mp (bound xz).2
    obtain_dep ⟨i₀, _, rfl⟩ := (full J i).mp (idx.bound_l xi).2
    exact congrArg e (h.injective a b c i₀ (read.mpr xi) (read.mpr yi) (read.mpr xz) (read.mpr yz))
  · intro x y xy
    obtain_dep ⟨a, b, ab, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full xy
    obtain_dep ⟨i, ai, bi⟩ := h.locality a b ab
    exact ⟨e i, read.mp ai, read.mp bi⟩
  · intro x y i u v j xi yi uj vj xu yv
    obtain_dep ⟨a, _, rfl⟩ := (full A x).mp (idx.bound_l xi).1
    obtain_dep ⟨b, _, rfl⟩ := (full A y).mp (idx.bound_l yi).1
    obtain_dep ⟨c, _, rfl⟩ := (full A u).mp (idx.bound_l uj).1
    obtain_dep ⟨d, _, rfl⟩ := (full A v).mp (idx.bound_l vj).1
    obtain_dep ⟨i₀, _, rfl⟩ := (full J i).mp (idx.bound_l xi).2
    obtain_dep ⟨j₀, _, rfl⟩ := (full J j).mp (idx.bound_l uj).2
    exact read.symm.trans ((h.relation a b i₀ c d j₀ (read.mpr xi) (read.mpr yi) (read.mpr uj)
      (read.mpr vj) (read.mpr xu) (read.mpr yv)).trans read)

theorem di_eq_image_l {T x y : M.Domain} : Di_eq_d T x y ↔ Di_eq_d (e T) (e x) (e y) := by
  have edge a b := image_entry_iff_l e ei full (KP.exists_pair k) l.1 a b T
  refine ⟨fun ⟨z, xz, yz⟩ => ⟨e z, (edge x z).mp xz, (edge y z).mp yz⟩, ?_⟩
  rintro ⟨v, xv, yv⟩
  obtain_dep ⟨_, z, _, _, rfl⟩ := image_entry_pull_l k l.1 e ei full xv
  exact ⟨z, (edge x z).mpr xv, (edge y z).mpr yv⟩

theorem di_rel_image_l {p T R x y : M.Domain} : Di_rel_d p T R x y ↔ Di_rel_d (e p) (e T) (e R) (e x) (e y) := by
  have edge a b F := image_entry_iff_l e ei full (KP.exists_pair k) l.1 a b F
  refine ⟨fun ⟨i, a, b, ai, bi, xa, yb, ab⟩ => ⟨e i, e a, e b, (edge a i p).mp ai, (edge b i p).mp bi,
      (edge x a T).mp xa, (edge y b T).mp yb, (edge a b R).mp ab⟩, ?_⟩
  rintro ⟨j, u, v, uj, vj, xu, yv, uv⟩
  obtain_dep ⟨a, i, _, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full uj
  obtain_dep ⟨b, _, _, rfl, _⟩ := image_entry_pull_l k l.1 e ei full vj
  exact ⟨i, a, b, (edge a i p).mpr uj, (edge b i p).mpr vj, (edge x a T).mpr xu, (edge y b T).mpr yv, (edge a b R).mpr uv⟩

theorem Di_limit_d.image_l {A p T R q C S : M.Domain} (h : Di_limit_d A p T R q C S) :
    Di_limit_d (e A) (e p) (e T) (e R) (e q) (e C) (e S) := by
  have fn := fn0_function_l k h.projection
  have read {x y F : M.Domain} : Rd_entry_d x y F ↔ Rd_entry_d (e x) (e y) (e F) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 x y F
  have pull {x B : N.Domain} (xB : Rd_entry_d x B (e q)) := (image_entries_l e full fn.1.1 x B).mp xB
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  refine ⟨fn0_of_function_l l (KP.kp_function_from_to_image_l k l e ei full fn), ?_, ?_, ?_, ?_, ?_⟩
  · intro B
    refine ⟨fun hB => ?_, fun ⟨x, xB⟩ => ?_⟩
    · obtain_dep ⟨E, hE, rfl⟩ := (full C B).mp hB
      obtain_dep ⟨x, xE⟩ := (h.range E).mp hE
      exact ⟨e x, read.mp xE⟩
    · obtain_dep ⟨x₀, E, xE, _, rfl⟩ := pull xB
      exact mem.mpr ((h.range E).mpr ⟨x₀, xE⟩)
  · intro x y B D xB yD
    obtain_dep ⟨a, E, aE, rfl, rfl⟩ := pull xB
    obtain_dep ⟨b, F, bF, rfl, rfl⟩ := pull yD
    exact (⟨fun h => ei h, congrArg e⟩ : e E = e F ↔ E = F).trans
      ((h.kernel a b E F aE bF).trans (di_eq_image_l k l e ei full))
  · intro x y B D xB yD
    obtain_dep ⟨a, E, aE, rfl, rfl⟩ := pull xB
    obtain_dep ⟨b, F, bF, rfl, rfl⟩ := pull yD
    exact read.symm.trans ((h.relation a b E F aE bF).trans (di_rel_image_l k l e ei full))
  · intro B D bD
    obtain_dep ⟨E, F, eF, rfl, rfl⟩ := (image_entries_l e full h.graph _ _).mp bD
    exact ⟨mem.mpr (h.bounded E F eF).1, mem.mpr (h.bounded E F eF).2⟩
  · intro s hs
    obtain_dep ⟨r, hr, rfl⟩ := (full S s).mp hs
    obtain_dep ⟨B, D, pair⟩ := h.graph r hr
    exact ⟨e B, e D, image_kpair_l e full pair⟩

theorem Di_classes_d.image_l {A p T R q C S : M.Domain} (lim : Di_limit_d A p T R q C S)
    (h : Di_classes_d A T q) : Di_classes_d (e A) (e T) (e q) := by
  have fn := fn0_function_l k lim.projection
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  have cls {x B : N.Domain} (xB : Rd_entry_d x B (e q)) :
      N.mem x (e A) ∧ ∀ y, N.mem y B ↔ N.mem y (e A) ∧ Di_eq_d (e T) x y := by
    obtain_dep ⟨a, b, ab, rfl, rfl⟩ := (image_entries_l e full fn.1.1 _ _).mp xB
    obtain_dep ⟨ha, read⟩ := (h a b).mp ab
    refine ⟨mem.mpr ha, fun y => ⟨?_, ?_⟩⟩
    · intro hy
      obtain_dep ⟨z, hz, rfl⟩ := (full b y).mp hy
      exact ⟨mem.mpr ((read z).mp hz).1, (di_eq_image_l k l e ei full).mp ((read z).mp hz).2⟩
    · rintro ⟨hy, eq⟩
      obtain_dep ⟨z, hz, rfl⟩ := (full A y).mp hy
      exact mem.mpr ((read z).mpr ⟨hz, (di_eq_image_l k l e ei full).mpr eq⟩)
  intro x B
  refine ⟨cls, ?_⟩
  rintro ⟨hx, read⟩
  obtain_dep ⟨a, ha, rfl⟩ := (full A x).mp hx
  obtain_dep ⟨b, _, ab⟩ := lim.projection.2.1 a ha
  have eab := KP.kp_edge_image_l k l e ei full ab
  have eq : e b = B := l.1.eq_of_same_members _ _ (fun y => ((cls eab).2 y).trans (read y).symm)
  exact eq ▸ eab

theorem Di_mem_d.image_l {C S E : M.Domain} (h : Di_mem_d C S E) : Di_mem_d (e C) (e S) (e E) := by
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  have read {x y F : M.Domain} : Rd_entry_d x y F ↔ Rd_entry_d (e x) (e y) (e F) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 x y F
  refine ⟨?_, fun x y => ⟨?_, ?_⟩⟩
  · intro p hp
    obtain_dep ⟨r, hr, rfl⟩ := (full E p).mp hp
    obtain_dep ⟨x, y, tag⟩ := h.1 r hr
    exact ⟨e x, e y, image_kpair_l e full tag⟩
  · intro xy
    obtain_dep ⟨a, b, ab, rfl, rfl⟩ := (image_entries_l e full h.1 _ _).mp xy
    obtain_dep ⟨ha, hb, hs, ne⟩ := (h.2 a b).mp ab
    exact ⟨mem.mpr ha, mem.mpr hb, read.mp hs, fun eq => ne (ei eq)⟩
  · rintro ⟨hx, hy, xy, ne⟩
    obtain_dep ⟨a, ha, rfl⟩ := (full C x).mp hx
    obtain_dep ⟨b, hb, rfl⟩ := (full C y).mp hy
    exact read.mp ((h.2 a b).mpr ⟨ha, hb, read.mpr xy, fun eq => ne (congrArg e eq)⟩)

end YesMetaZFC.SetTheory.Internal
