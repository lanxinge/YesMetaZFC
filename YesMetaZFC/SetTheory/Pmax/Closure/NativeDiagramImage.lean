import YesMetaZFC.SetTheory.Pmax.Closure.NativeRowImage
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.MapBounded
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelCheck

/-! # 同一实际迭代图在成员满背景中的读法 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}} (K : M.Models KP) (k : W.Models KP)
variable (e : W.Domain → M.Domain) (ei : Function.Injective e)
variable (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l K
include K k ei full

/-- 任意像关系中的一条边都有原边，其他成员无需附带关系检查。 -/
theorem cl_image_entry_pull_l {F : W.Domain} {x y : M.Domain} (xy : Rd_entry_d x y (e F)) :
    ∃ a b, Rd_entry_d a b F ∧ e a = x ∧ e b = y := by
  obtain_dep ⟨p,tag,pF⟩ := xy
  obtain ⟨q,_,rfl⟩ := (full F p).mp pF
  obtain_dep ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := cl_pair_coordinates_l e full tag
  exact ⟨a,b,(image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F).mpr ⟨e q,tag,pF⟩,rfl,rfl⟩

theorem cl_image_it_map_iff_l {G t s f : W.Domain} :
    It_map_d G t s f ↔ It_map_d (e G) (e t) (e s) (e f) := by
  let ρ : Env W 4 := ⟨fun j => [G,t,s,f].get j,fun _ => G⟩
  exact it_map0_iff_l.symm.trans ((it_map0_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((delta0_image_l e ei full (it_map0_delta_l ..) ρ).trans
      ((it_map0_sat_l K.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).trans it_map0_iff_l)))

theorem cl_image_it_map_pull_l {G : W.Domain} {t s f : M.Domain} (tf : It_map_d (e G) t s f) :
    ∃ a b g, It_map_d G a b g ∧ e a = t ∧ e b = s ∧ e g = f := by
  obtain_dep ⟨p,tag,pf⟩ := tf
  obtain_dep ⟨p₀,g,_,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full pf
  obtain_dep ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := cl_pair_coordinates_l e full tag
  exact_pack ⟨a,b,g,(cl_image_it_map_iff_l K k e ei full).mpr ⟨e p₀,tag,pf⟩,rfl,rfl,rfl⟩

/-- 同一实际关系的函数性与定义域在成员满准备行中成立。 -/
theorem cl_fn_domain_pull_l {A F : W.Domain} (fn : M.IsSetFunction J (e F))
    (dom : M.IsDomainOf J (e A) (e F)) :
    W.IsSetFunction I F ∧ W.IsDomainOf I A F := by
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain_dep ⟨x,y,tag⟩ := fn.1 (e p) ((full F _).mpr ⟨p,hp,rfl⟩)
    obtain_dep ⟨a,b,h,_,_⟩ := image_kpair_pull_l k K.1 e ei full tag
    exact ⟨a,b,h⟩
  · intro a b c ab ac
    exact ei (fn.2 _ _ _ ((rd a b F).mp ab) ((rd a c F).mp ac))
  · intro a
    rw [← image_member_l e ei full,dom]
    constructor
    · rintro ⟨y,ay⟩
      obtain_dep ⟨a',b,ab,eq,_⟩ := cl_image_entry_pull_l K k e ei full ay
      exact ⟨b,ei eq ▸ ab⟩
    · rintro ⟨b,ab⟩
      exact ⟨e b,(rd a b F).mp ab⟩

/-- 将实际图读回准备行。图的函数性和交换律逐边反映，完整初等性由原有赋值空间回收。 -/
theorem cl_diagram_pull_l {ω α T Q G : W.Domain} (ord : It_order_d α T)
    (ambient : It_diagram_d J (e ω) (e α) (e T) (e Q) (e G))
    (lower : ∀ t s f c X R d Y S, It_map_d G t s f → Rd_entry_d t c Q → Rd_entry_d s d Q →
      Smdl_d I c X R → Smdl_d I d Y S →
      Smap_d J (e ω) (e c) (e d) (e X) (e Y) (e f) → Smap_d I ω c d X Y f) :
    It_diagram_d I ω α T Q G := by
  have qd := cl_fn_domain_pull_l K k e ei full ambient.model_function ambient.model_domain
  have gd := cl_fn_domain_pull_l K k e ei full ambient.map_function ambient.map_domain
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have arrow {t s f : W.Domain} : It_map_d G t s f ↔ It_map_d (e G) (e t) (e s) (e f) :=
    cl_image_it_map_iff_l K k e ei full
  refine_pack ⟨ord,qd.1,qd.2,?_,gd.1,gd.2,?_,?_,?_⟩
  · intro t c tc
    obtain_dep ⟨X,R,sm⟩ := ambient.models (e t) (e c) ((rd t c Q).mp tc)
    obtain_dep ⟨⟨X,rfl⟩,⟨R,rfl⟩⟩ := cl_pair_coordinates_l e full sm.1
    let ρ : Env W 3 := ⟨fun i => [c,X,R].get i,fun _ => c⟩
    exact ⟨X,R,(smdl0_iff_l k).mp ((smdl0_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei full (smdl0_delta_l ..) ρ).mpr
        ((smdl0_sat_l K.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr ((smdl0_iff_l K).mpr sm))))⟩
  · intro t s f c X R d Y S tf tc sd left right
    exact lower t s f c X R d Y S tf tc sd left right
      (ambient.elementary _ _ _ _ _ _ _ _ _ (arrow.mp tf) ((rd t c Q).mp tc) ((rd s d Q).mp sd)
        (image_smdl_l e ei full k K left) (image_smdl_l e ei full k K right))
  · intro t f tf x y xy
    exact ei (ambient.identity _ _ (arrow.mp tf) _ _ ((rd x y f).mp xy))
  · intro t s u f g p tf sg tp x y z xy yz
    exact (rd x z p).mpr (ambient.comp _ _ _ _ _ _ (arrow.mp tf) (arrow.mp sg) (arrow.mp tp) _ _ _
      ((rd x y f).mp xy) ((rd y z g).mp yz))

/-- 原运行的树序是全线序，像精确等于背景在同一序数上的线序。 -/
theorem cl_linear_order_image_l {α T : W.Domain} (ord : It_order_d α T)
    (lin : ∀ t s, W.mem s α → W.mem t s → Rd_entry_d t s T) : It_order_d (e α) (e T) := by
  let ρ : Env W 1 := ⟨fun _ => α,fun _ => α⟩
  have oa := (KP.ord0_sat_l K (image_env_l e ρ) .newest).mp
    ((delta0_image_l e ei full (KP.ord0_delta_l .newest) ρ).mp ((KP.ord0_sat_l k ρ .newest).mpr ord.ordinal))
  obtain_dep ⟨U,d,read,_⟩ := it_linear_order_l K oa
  have rel : M.IsSetRelation J (e T) := by
    intro p hp
    obtain ⟨q,qT,rfl⟩ := (full T p).mp hp
    obtain_dep ⟨x,y,tag⟩ := ord.relation q qT
    exact ⟨e x,e y,image_kpair_l e full tag⟩
  have mem {a b : W.Domain} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have eq : e T = U := rel.eq_of_pairMember_iff K.1 d.relation (fun x y => by
    constructor
    · intro xy
      obtain_dep ⟨a,b,ab,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full xy
      obtain_dep ⟨ha,hb⟩ := ord.bound a b ab
      exact (read (e a) (e b)).mpr ⟨mem.mpr ha,mem.mpr hb,(ord.forward a b ab).imp (congrArg e) mem.mpr⟩
    · intro xy
      obtain_dep ⟨ha,hb,ab⟩ := (read x y).mp xy
      obtain ⟨a,_,rfl⟩ := (full α x).mp ha
      obtain ⟨b,bα,rfl⟩ := (full α y).mp hb
      exact (image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b T).mp
        (ab.elim (fun h => (ei h).symm ▸ ord.refl b bα) (fun h => lin a b bα (mem.mp h))))
  exact eq.symm ▸ d

/-- 已有初等图的所有集合字段和交换律都沿原有序对图保持。初等性由同一原箭头的上推给出。 -/
theorem cl_diagram_image_l {ω α T Q G : W.Domain} (d : It_diagram_d I ω α T Q G)
    (ord : It_order_d (e α) (e T))
    (lift : ∀ t s f c X R b Y S, It_map_d G t s f → Rd_entry_d t c Q → Rd_entry_d s b Q →
      Smdl_d I c X R → Smdl_d I b Y S → Smap_d J (e ω) (e c) (e b) (e X) (e Y) (e f)) :
    It_diagram_d J (e ω) (e α) (e T) (e Q) (e G) := by
  have qd := cl_fn_domain_image_l K k e ei full d.model_function d.model_domain
  have gd := cl_fn_domain_image_l K k e ei full d.map_function d.map_domain
  have entry x y F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 x y F
  have pull {F : W.Domain} {x y : M.Domain} (h : Rd_entry_d x y (e F)) := cl_image_entry_pull_l K k e ei full h
  have arrow {t s f : M.Domain} (h : It_map_d (e G) t s f) := cl_image_it_map_pull_l K k e ei full h
  have chart {t : W.Domain} {c : M.Domain} (tc : Rd_entry_d (e t) c (e Q)) : ∃ c₀ X R,
      Rd_entry_d t c₀ Q ∧ Smdl_d I c₀ X R ∧ e c₀ = c := by
    obtain_dep ⟨a,b,ab,ea,eb⟩ := pull tc
    have eq := ei ea
    subst a
    obtain_dep ⟨X,R,sm⟩ := d.models t b ab
    exact_pack ⟨b,X,R,ab,sm,eb⟩
  refine_pack ⟨ord,qd.1,qd.2,?_,gd.1,gd.2,?_,?_,?_⟩
  · intro t c tc
    obtain_dep ⟨t,c,tc₀,rfl,rfl⟩ := pull tc
    obtain_dep ⟨X,R,sm⟩ := d.models t c tc₀
    exact ⟨e X,e R,image_smdl_l e ei full k K sm⟩
  · intro t s f c X R b Y S tf tc sb sx sy
    obtain_dep ⟨t,s,g,tg,rfl,rfl,rfl⟩ := arrow tf
    obtain_dep ⟨c,X₀,R₀,tc₀,sm,rfl⟩ := chart tc
    obtain_dep ⟨b,Y₀,S₀,sb₀,sn,rfl⟩ := chart sb
    obtain_dep ⟨ex,er⟩ := smdl_unique_l J (image_smdl_l e ei full k K sm) sx
    obtain_dep ⟨ey,es⟩ := smdl_unique_l J (image_smdl_l e ei full k K sn) sy
    exact ex ▸ ey ▸ lift t s g c X₀ R₀ b Y₀ S₀ tg tc₀ sb₀ sm sn
  · intro t f tf x y xy
    obtain_dep ⟨t,s,f,tf₀,rfl,eq,rfl⟩ := arrow tf
    have eq := ei eq
    subst s
    obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    exact congrArg e (d.identity t f tf₀ x y xy₀)
  · intro t s u f g p tf sg tp x y z xy yz
    obtain_dep ⟨t,s,f,tf₀,rfl,rfl,rfl⟩ := arrow tf
    obtain_dep ⟨s',u,g,sg₀,es,rfl,rfl⟩ := arrow sg
    obtain_dep ⟨t',u',p,tp₀,et,eu,rfl⟩ := arrow tp
    have es := ei es
    have et := ei et
    have eu := ei eu
    subst s' t' u'
    obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    obtain_dep ⟨y',z,yz₀,ey,rfl⟩ := pull yz
    have ey := ei ey
    subst y'
    exact (entry x z p).mp (d.comp t s u f g p tf₀ sg₀ tp₀ x y z xy₀ yz₀)

end YesMetaZFC.SetTheory.Pmax
