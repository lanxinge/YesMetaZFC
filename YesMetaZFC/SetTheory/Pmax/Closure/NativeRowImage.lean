import YesMetaZFC.SetTheory.Pmax.Closure.StageRowSyntax
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport

/-! # 由任意实际阶段码恢复同一背景行表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 函数连同精确域运输，值域由原图的实际值域给出。 -/
theorem cl_fn_domain_image_l (K : M.Models KP) (k : W.Models KP) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {D G : W.Domain} (gf : W.IsSetFunction (kp_pair_l k) G) (gd : W.IsDomainOf (kp_pair_l k) D G) :
    M.IsSetFunction (kp_pair_l K) (e G) ∧ M.IsDomainOf (kp_pair_l K) (e D) (e G) := by
  obtain ⟨A,ran⟩ := rd_fun_exists_l k .range G G G
  have fn : W.IsSetFunctionFromTo (kp_pair_l k) G D A := ⟨gf,gd,fun i iw => by
    obtain ⟨x,ix⟩ := (gd i).mp iw
    exact ⟨x,(ran x).mpr ⟨i,ix⟩,ix⟩⟩
  have fn' := image_function_l (hEN := K.1) (hPN := KP.exists_pair K) e ei full fn
  exact ⟨fn'.1,fn'.2.1⟩

/-- 成员满嵌入运输旧档案、行理想及计数图。所有坐标均来自原表，背景可从它恢复行理论。 -/
theorem cl_countable_rows_image_l (K : M.Models KP) (k : W.Models KP) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω z δ a E F N J X : W.Domain} (rows : Cl_countable_rows_native_d k ω z δ a E F N J X) :
    Cl_countable_rows_native_d K (e ω) (e z) (e δ) (e a) (e E) (e F) (e N) (e J) (e X) := by
  let I := kp_pair_l k
  let J₀ := kp_pair_l K
  have mem {x y : W.Domain} : M.mem (e x) (e y) ↔ W.mem x y := image_member_l e ei full
  have entry x y A := image_entry_iff_l e ei full (KP.exists_pair k) K.1 x y A
  have value {G i : W.Domain} (gf : W.IsSetFunction I G) {y : M.Domain} (iy : Rd_entry_d (e i) y (e G)) :
      ∃ x, Rd_entry_d i x G ∧ e x = y := by
    obtain_dep ⟨j,x,jx,ej,ex⟩ := (image_entries_l e full gf.1 (e i) y).mp iy
    have eq := ei ej
    exact ⟨x,eq ▸ jx,ex⟩
  obtain_dep ⟨⟨ff,fd,nf,nd,jf,jd,valid,links,un⟩,f,fi⟩ := rows
  have af := cl_fn_domain_image_l K k e ei full ff fd
  have an := cl_fn_domain_image_l K k e ei full nf nd
  have aj := cl_fn_domain_image_l K k e ei full jf jd
  have hcount := image_injection_l (hEN := K.1) (hPN := KP.exists_pair K) e ei full ((co_inj0_iff_l k).mp fi)
  refine ⟨⟨af.1,af.2,an.1,an.2,aj.1,aj.2,?_,?_,?_⟩,e f,(co_inj0_iff_l K).mpr hcount⟩
  · intro i r ir
    obtain_dep ⟨i,r,entryF,rfl,rfl⟩ := (image_entries_l e full ff.1 i r).mp ir
    obtain_dep ⟨p,v,ip,tag,cert,iy,il⟩ := valid i r entryF
    exact_pack ⟨e p,fun j => e (v j),(entry i p E).mp ip,(cl_tuple_image_l K.1 k.1 e ei full).mp tag,
      (cl_limit_record_image_l K k e ei full).mp cert,(entry i (v 12) N).mp iy,(entry i (v 15) J).mp il⟩
  · intro i j Y U L V ij iy il ju jv
    obtain_dep ⟨i,Y,iY,rfl,rfl⟩ := (image_entries_l e full nf.1 i Y).mp iy
    obtain_dep ⟨j,U,jU,rfl,rfl⟩ := (image_entries_l e full nf.1 j U).mp ju
    obtain ⟨L,iL,rfl⟩ := value jf il
    obtain ⟨V,jV,rfl⟩ := value jf jv
    obtain_dep ⟨yU,tr,⟨f,fU,fi⟩,p,r,rU,T,tU,g,gU,v,ip,hc,tag,cert,vy,vl⟩ := links i j Y U L V (mem.mp ij) iY iL jU jV
    let ρ : Env W 3 := ⟨fun i => [L,Y,V].get i,fun _ => L⟩
    let σ : Env W 4 := ⟨fun i => [ω,T,g,p].get i,fun _ => ω⟩
    have tr' : Co_ns_trace0_d (e L) (e Y) (e V) :=
      (co_ns_trace0_sat_l (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mp
        ((delta0_image_l e ei full (co_ns_trace0_delta_l ..) ρ).mp ((co_ns_trace0_sat_l ρ ..).mpr tr))
    have hc' : Kc_cover_d (e ω) (e T) (e g) (e p) :=
      (kc_cover_sat_l K.1 (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
        ((delta0_image_l e ei full (kc_cover_delta_l ..) σ).mp ((kc_cover_sat_l k.1 σ ..).mpr hc))
    have fi' := image_injection_l (hEN := K.1) (hPN := KP.exists_pair K) e ei full ((co_inj0_iff_l k).mp fi)
    exact_pack ⟨mem.mpr yU,tr',⟨e f,mem.mpr fU,(co_inj0_iff_l K).mpr fi'⟩,e p,e r,mem.mpr rU,e T,mem.mpr tU,e g,mem.mpr gU,
      fun j => e (v j),(entry i p E).mp ip,hc',(cl_tuple_image_l K.1 k.1 e ei full).mp tag,
      (cl_limit_record_image_l K k e ei full).mp cert,congrArg e vy,congrArg e vl⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (full X x).mp hx
      obtain_dep ⟨i,iw,Y,iy,hy⟩ := (un y).mp hy
      exact ⟨e i,mem.mpr iw,e Y,(entry i Y N).mp iy,mem.mpr hy⟩
    · rintro ⟨i,iw,Y,iy,xY⟩
      obtain_dep ⟨i,Y,iY,rfl,rfl⟩ := (image_entries_l e full nf.1 i Y).mp iy
      obtain ⟨y,hy,rfl⟩ := (full Y x).mp xY
      exact mem.mpr ((un y).mpr ⟨i,mem.mp iw,Y,iY,hy⟩)

end YesMetaZFC.SetTheory.Pmax
