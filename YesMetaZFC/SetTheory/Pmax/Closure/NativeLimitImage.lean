import YesMetaZFC.SetTheory.Pmax.Closure.NativeRunImage
import YesMetaZFC.SetTheory.Pmax.Closure.LimitCriticalCut
import YesMetaZFC.SetTheory.Pmax.Hull.BranchCover

section _merged_0_NativeLimitRaw
/-! # 条件内完整迭代列的原始直接极限 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 取并后的每列在同一条件内取得带标号的实际载体、规范商投影和实际结构码。
    对旧箭头的原子检验读取其在背景中的同一张完整初等图。 -/
theorem cl_native_limit_raw_l (Z : M.Models ZF) (k : W.Models KP) (sep : Sep_schema_d W)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω κ α T Q G : W.Domain} (nw : M.IsOmega (e ω)) (lim : W.IsLimitOrdinal κ)
    (branch : Mb_branch_schema_d W κ) (ne : ∃ i, W.mem i α)
    (d : It_diagram_d (kp_pair_l k) ω α T Q G)
    (lin : ∀ i j, W.mem j α → W.mem i j → Rd_entry_d i j T)
    (d' : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e α) (e T) (e Q) (e G)) :
    ∃ A p H R c q C S, It_system_d α T Q G A p H R ∧
      Di_limit_d A p H R q C S ∧ Smdl_d (kp_pair_l k) c C S := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l k
  let J := kp_pair_l K
  have b := cl_linear_branch_l k.1 d.order lin
  have order : Di_order_d α T := ⟨d.order.refl,d.order.trans,d.order.bound,by
    intro i j hi hj
    rcases b.chain i j hi hj with h | h
    · exact ⟨j,hj,h,d.order.refl j hj⟩
    · exact ⟨i,hi,d.order.refl i hi,h⟩⟩
  obtain_dep ⟨V,tr,qV⟩ := cl_branch_transitive_cover_l k lim branch Q
  have inc : W.MemberSubset α α := fun _ hi => hi
  have ls i j : Rd_entry_d i j T ↔ W.mem i α ∧ W.mem j α ∧ Rd_entry_d i j T :=
    ⟨fun h => ⟨(d.order.bound i j h).1,(d.order.bound i j h).2,h⟩,fun h => h.2.2⟩
  have rd a b F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F
  obtain_dep ⟨A,p,H,R,s⟩ := it_system_kp_l k sep tr qV d order inc ls (by
    intro i j f c X S b Y V x y z t hf ic jb sx sy _ xz yt
    have fi := (cl_image_it_map_iff_l K k e ei full).mp hf
    have si := image_smdl_l e ei full k K sx
    have sj := image_smdl_l e ei full k K sy
    have em := d'.elementary (e i) (e j) (e f) (e c) (e X) (e S) (e b) (e Y) (e V)
      fi ((rd i c Q).mp ic) ((rd j b Q).mp jb) si sj
    exact (rd x y S).trans ((em.relation_l J Z nw si sj ((rd x z f).mp xz) ((rd y t f).mp yt)).trans
      (rd z t V).symm))
  obtain_dep ⟨i,hi⟩ := ne
  obtain_dep ⟨c,ic⟩ := (d.model_domain i).mp hi
  obtain_dep ⟨X,S,sm⟩ := d.models i c ic
  obtain_dep ⟨x,hx⟩ := sm.2.1
  obtain_dep ⟨a,ax⟩ := I.total i x
  have ha := (s.tags.nodes a).mpr ⟨i,x,hi,ax,c,X,S,ic,sm.1,hx⟩
  obtain_dep ⟨c,q,C,S,h,sm⟩ := di_model_exists_kp_l k s.system ⟨a,ha⟩
  exact_pack ⟨A,p,H,R,c,q,C,S,s,h,sm⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_NativeLimitRaw

section _merged_1_NativeLimitImage
/-! # 同一个条件内原始直极限在背景中的读法 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}
variable (K : M.Models KP) (k : W.Models KP) (e : W.Domain → M.Domain)
variable (ei : Function.Injective e)
variable (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
include K k ei full

/-- 过渡图及分量关系在同一批带标号对象上满足原定向系统的全部公理。 -/
theorem cl_di_system_image_l {J L A p T R : W.Domain} (s : Di_system_d J L A p T R) :
    Di_system_d (e J) (e L) (e A) (e p) (e T) (e R) := by
  have rd x y F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 x y F
  have mem {a b} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have pull {F : W.Domain} {x y : M.Domain} (h : Rd_entry_d x y (e F)) :=
    cl_image_entry_pull_l K k e ei full h
  have bound {x y : M.Domain} (h : Rd_entry_d x y (e T)) : M.mem x (e A) ∧ M.mem y (e A) := by
    obtain_dep ⟨x,y,xy,rfl,rfl⟩ := pull h
    exact ⟨mem.mpr (s.bound x y xy).1,mem.mpr (s.bound x y xy).2⟩
  refine_pack ⟨⟨?_,?_,?_,?_⟩,image_fn0_weak_l k K.1 e ei full s.index,(fun _ _ => bound),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨i,hi₀,rfl⟩ := (full J i).mp hi
    exact (rd i i L).mp (s.order.refl i hi₀)
  · intro i j l ij jl
    obtain_dep ⟨i,j,ij₀,rfl,rfl⟩ := pull ij
    obtain_dep ⟨j',l,jl₀,eq,rfl⟩ := pull jl
    exact (rd i l L).mp (s.order.trans i j l ij₀ (ei eq ▸ jl₀))
  · intro i j ij
    obtain_dep ⟨i,j,ij₀,rfl,rfl⟩ := pull ij
    exact ⟨mem.mpr (s.order.bound i j ij₀).1,mem.mpr (s.order.bound i j ij₀).2⟩
  · intro i j hi hj
    obtain ⟨i,hi₀,rfl⟩ := (full J i).mp hi
    obtain ⟨j,hj₀,rfl⟩ := (full J j).mp hj
    obtain_dep ⟨l,hl,il,jl⟩ := s.order.directed i j hi₀ hj₀
    exact ⟨e l,mem.mpr hl,(rd i l L).mp il,(rd j l L).mp jl⟩
  · intro x y i j xi yj xy
    obtain_dep ⟨x,i,xi₀,rfl,rfl⟩ := pull xi
    obtain_dep ⟨y,j,yj₀,rfl,rfl⟩ := pull yj
    exact (rd i j L).mp (s.forward x y i j xi₀ yj₀ ((rd x y T).mpr xy))
  · intro x hx
    obtain ⟨x,hx₀,rfl⟩ := (full A x).mp hx
    exact (rd x x T).mp (s.identity x hx₀)
  · intro x y z xy yz
    obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    obtain_dep ⟨y',z,yz₀,eq,rfl⟩ := pull yz
    exact (rd x z T).mp (s.comp x y z xy₀ (ei eq ▸ yz₀))
  · intro x i j xi ij
    obtain_dep ⟨x,i,xi₀,rfl,rfl⟩ := pull xi
    obtain_dep ⟨i',j,ij₀,eq,rfl⟩ := pull ij
    obtain_dep ⟨y,yj,xy⟩ := s.total x i j xi₀ (ei eq ▸ ij₀)
    exact ⟨e y,(rd y j p).mp yj,(rd x y T).mp xy⟩
  · intro x y z j yj zj xy xz
    obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    obtain_dep ⟨x',z,xz₀,eq,rfl⟩ := pull xz
    obtain_dep ⟨y',j,yj₀,ey,rfl⟩ := pull yj
    exact congrArg e (s.unique x y z j (ei ey ▸ yj₀) ((rd z j p).mpr zj) xy₀ (ei eq ▸ xz₀))
  · intro x y z i xi yi xz yz
    obtain_dep ⟨x,z,xz₀,rfl,rfl⟩ := pull xz
    obtain_dep ⟨y,z',yz₀,rfl,ez⟩ := pull yz
    obtain_dep ⟨x',i,xi₀,ex,rfl⟩ := pull xi
    exact congrArg e (s.injective x y z i (ei ex ▸ xi₀) ((rd y i p).mpr yi) xz₀ (ei ez ▸ yz₀))
  · intro x y xy
    obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    obtain_dep ⟨i,xi,yi⟩ := s.locality x y xy₀
    exact ⟨e i,(rd x i p).mp xi,(rd y i p).mp yi⟩
  · intro x y i u v j xi yi uj vj xu yv
    obtain_dep ⟨x,i,xi₀,rfl,rfl⟩ := pull xi
    obtain_dep ⟨y,i',yi₀,rfl,ei'⟩ := pull yi
    obtain_dep ⟨u,j,uj₀,rfl,rfl⟩ := pull uj
    obtain_dep ⟨v,j',vj₀,rfl,ej⟩ := pull vj
    exact (rd x y R).symm.trans ((s.relation x y i u v j xi₀ (ei ei' ▸ yi₀) uj₀ (ei ej ▸ vj₀)
      ((rd x u T).mpr xu) ((rd y v T).mpr yv)).trans (rd u v R))

/-- 相等与成员关系的共同后继见证从实际过渡边拉回。背景商保留原投影、载体及关系。 -/
theorem cl_di_limit_image_l {A p T R q C S : W.Domain} (h : Di_limit_d A p T R q C S) :
    Di_limit_d (e A) (e p) (e T) (e R) (e q) (e C) (e S) := by
  have rd x y F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 x y F
  have mem {a b} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have pull {F : W.Domain} {x y : M.Domain} (xy : Rd_entry_d x y (e F)) :=
    cl_image_entry_pull_l K k e ei full xy
  have eq x y : Di_eq_d T x y ↔ Di_eq_d (e T) (e x) (e y) := by
    constructor
    · rintro ⟨z,xz,yz⟩
      exact ⟨e z,(rd x z T).mp xz,(rd y z T).mp yz⟩
    · rintro ⟨z,xz,yz⟩
      obtain_dep ⟨x',z,xz₀,ex,rfl⟩ := pull xz
      exact ⟨z,ei ex ▸ xz₀,(rd y z T).mpr yz⟩
  have rel x y : Di_rel_d p T R x y ↔ Di_rel_d (e p) (e T) (e R) (e x) (e y) := by
    constructor
    · rintro ⟨i,u,v,ui,vi,xu,yv,uv⟩
      exact_pack ⟨e i,e u,e v,(rd u i p).mp ui,(rd v i p).mp vi,(rd x u T).mp xu,
        (rd y v T).mp yv,(rd u v R).mp uv⟩
    · rintro ⟨i,u,v,ui,vi,xu,yv,uv⟩
      obtain_dep ⟨u,i,ui₀,rfl,rfl⟩ := pull ui
      obtain_dep ⟨v,i',vi₀,rfl,eq⟩ := pull vi
      exact_pack ⟨i,u,v,ui₀,ei eq ▸ vi₀,(rd x u T).mpr xu,(rd y v T).mpr yv,(rd u v R).mpr uv⟩
  refine_pack ⟨image_fn0_weak_l k K.1 e ei full h.projection,?_,?_,?_,?_,?_⟩
  · intro B
    constructor
    · intro hB
      obtain ⟨B,hB₀,rfl⟩ := (full C B).mp hB
      obtain_dep ⟨x,hx⟩ := (h.range B).mp hB₀
      exact ⟨e x,(rd x B q).mp hx⟩
    · rintro ⟨x,hx⟩
      obtain_dep ⟨x,B,hx₀,rfl,rfl⟩ := pull hx
      exact mem.mpr ((h.range B).mpr ⟨x,hx₀⟩)
  · intro x y B D hx hy
    obtain_dep ⟨x,B,hx₀,rfl,rfl⟩ := pull hx
    obtain_dep ⟨y,D,hy₀,rfl,rfl⟩ := pull hy
    exact (show e B = e D ↔ B = D from ⟨fun h => ei h,congrArg e⟩).trans
      ((h.kernel x y B D hx₀ hy₀).trans (eq x y))
  · intro x y B D hx hy
    obtain_dep ⟨x,B,hx₀,rfl,rfl⟩ := pull hx
    obtain_dep ⟨y,D,hy₀,rfl,rfl⟩ := pull hy
    exact (rd B D S).symm.trans ((h.relation x y B D hx₀ hy₀).trans (rel x y))
  · intro B D edge
    obtain_dep ⟨B,D,edge₀,rfl,rfl⟩ := pull edge
    exact ⟨mem.mpr (h.bounded B D edge₀).1,mem.mpr (h.bounded B D edge₀).2⟩
  · intro s hs
    obtain ⟨s,hs₀,rfl⟩ := (full S s).mp hs
    obtain_dep ⟨B,D,tag⟩ := h.graph s hs₀
    exact ⟨e B,e D,image_kpair_l e full tag⟩

/-- 同一系统的标签、分量关系与迭代箭头都按原图读取。 -/
theorem cl_it_system_image_l {B L Q G A p H R : W.Domain} (h : It_system_d B L Q G A p H R) :
    It_system_d (e B) (e L) (e Q) (e G) (e A) (e p) (e H) (e R) := by
  have rd x y F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 x y F
  have mem {a b} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have pull {F : W.Domain} {x y : M.Domain} (xy : Rd_entry_d x y (e F)) :=
    cl_image_entry_pull_l K k e ei full xy
  have pair {a : W.Domain} {x y : M.Domain} (xy : KPair_d M (e a) x y) :=
    image_kpair_pull_l k K.1 e ei full xy
  have at_row i x : Ep_at_d Q i x ↔ Ep_at_d (e Q) (e i) (e x) := by
    constructor
    · rintro ⟨c,X,S,ic,tag,hx⟩
      exact_pack ⟨e c,e X,e S,(rd i c Q).mp ic,image_kpair_l e full tag,mem.mpr hx⟩
    · rintro ⟨c,X,S,ic,tag,hx⟩
      obtain_dep ⟨i',c,ic₀,eq,rfl⟩ := pull ic
      obtain_dep ⟨X,S,tag₀,rfl,rfl⟩ := pair tag
      exact_pack ⟨c,X,S,ei eq ▸ ic₀,tag₀,mem.mp hx⟩
  have row_rel i x y : Ep_rel_d Q i x y ↔ Ep_rel_d (e Q) (e i) (e x) (e y) := by
    constructor
    · rintro ⟨c,X,S,ic,tag,xy⟩
      exact_pack ⟨e c,e X,e S,(rd i c Q).mp ic,image_kpair_l e full tag,(rd x y S).mp xy⟩
    · rintro ⟨c,X,S,ic,tag,xy⟩
      obtain_dep ⟨i',c,ic₀,eq,rfl⟩ := pull ic
      obtain_dep ⟨X,S,tag₀,rfl,rfl⟩ := pair tag
      exact_pack ⟨c,X,S,ei eq ▸ ic₀,tag₀,(rd x y S).mpr xy⟩
  refine ⟨⟨?_,image_fn0_weak_l k K.1 e ei full h.tags.projection,?_,?_⟩,
    cl_di_system_image_l K k e ei full h.system,?_⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨a,ha₀,rfl⟩ := (full A a).mp ha
      obtain_dep ⟨i,x,hi,tag,hx⟩ := (h.tags.nodes a).mp ha₀
      exact ⟨e i,e x,mem.mpr hi,image_kpair_l e full tag,(at_row i x).mp hx⟩
    · rintro ⟨i,x,hi,tag,c,X,S,ic,code,hx⟩
      obtain ⟨i,hi₀,rfl⟩ := (full B i).mp hi
      obtain_dep ⟨i',c,ic₀,eq,rfl⟩ := pull ic
      obtain_dep ⟨X,S,code₀,rfl,rfl⟩ := pair code
      obtain ⟨x,hx₀,rfl⟩ := (full X x).mp hx
      obtain ⟨a,tag₀⟩ := (kp_pair_l k).total i x
      have same := kpair_unique_l M K.1 (image_kpair_l e full tag₀) tag
      exact same ▸ mem.mpr ((h.tags.nodes a).mpr ⟨i,x,hi₀,tag₀,c,X,S,ei eq ▸ ic₀,code₀,hx₀⟩)
  · intro a i x tag
    constructor
    · intro ai
      obtain_dep ⟨a,i,ai₀,rfl,rfl⟩ := pull ai
      exact mem.mpr (h.tags.projection.bound_l ai₀).1
    · intro ha
      obtain ⟨a,ha₀,rfl⟩ := (full A a).mp ha
      obtain_dep ⟨i,x,tag₀,rfl,rfl⟩ := pair tag
      exact (rd a i p).mp ((h.tags.index a i x tag₀).mpr ha₀)
  · intro a b
    constructor
    · intro ab
      obtain_dep ⟨a,b,ab₀,rfl,rfl⟩ := pull ab
      obtain_dep ⟨ha,hb,i,x,y,ax,by',xy⟩ := (h.tags.relations a b).mp ab₀
      exact_pack ⟨mem.mpr ha,mem.mpr hb,e i,e x,e y,image_kpair_l e full ax,image_kpair_l e full by',
        (row_rel i x y).mp xy⟩
    · rintro ⟨ha,hb,i,x,y,ax,by',xy⟩
      obtain ⟨a,ha₀,rfl⟩ := (full A a).mp ha
      obtain ⟨b,hb₀,rfl⟩ := (full A b).mp hb
      obtain_dep ⟨i,x,ax₀,rfl,rfl⟩ := pair ax
      obtain_dep ⟨i',y,by₀,eq,rfl⟩ := pair by'
      exact (rd a b R).mp ((h.tags.relations a b).mpr ⟨ha₀,hb₀,i,x,y,ax₀,ei eq ▸ by₀,
        (row_rel i x y).mpr xy⟩)
  · intro a b i j x y ax by'
    constructor
    · intro ab
      obtain_dep ⟨a,b,ab₀,rfl,rfl⟩ := pull ab
      obtain_dep ⟨i,x,ax₀,rfl,rfl⟩ := pair ax
      obtain_dep ⟨j,y,by₀,rfl,rfl⟩ := pair by'
      obtain_dep ⟨ha,hb,f,ij,xy⟩ := (h.arrows a b i j x y ax₀ by₀).mp ab₀
      exact ⟨mem.mpr ha,mem.mpr hb,e f,(cl_image_it_map_iff_l K k e ei full).mp ij,(rd x y f).mp xy⟩
    · rintro ⟨ha,hb,f,ij,xy⟩
      obtain ⟨a,ha₀,rfl⟩ := (full A a).mp ha
      obtain ⟨b,hb₀,rfl⟩ := (full A b).mp hb
      obtain_dep ⟨i,x,ax₀,rfl,rfl⟩ := pair ax
      obtain_dep ⟨j,y,by₀,rfl,rfl⟩ := pair by'
      obtain_dep ⟨i',j',f,ij₀,ei',ej',rfl⟩ := cl_image_it_map_pull_l K k e ei full ij
      exact (rd a b H).mp ((h.arrows a b i j x y ax₀ by₀).mpr ⟨ha₀,hb₀,f,ei ei' ▸ ei ej' ▸ ij₀,(rd x y f).mpr xy⟩)

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NativeLimitImage
