import YesMetaZFC.SetTheory.Pmax.Closure.NativeDiagramImage
import YesMetaZFC.SetTheory.Pmax.Closure.NativeTruthImage
import YesMetaZFC.SetTheory.Pmax.Closure.StageTapeSyntax

/-! # 条件中的实际合并运行在背景中满足同一极限接口 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 每个阶段模型的计数图由该阶段原载体并的计数图限制得到。 -/
theorem cl_native_chart_count_l (k : W.Models KP) {ω κ z E α T Qs Gs H As L i Q G : W.Domain}
    (h : Cl_stage_view_d k (fun δ a F N J X => Cl_countable_rows_native_d k ω z δ a E F N J X)
      ω κ α T Qs Gs H As L)
    (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs)
    {t c Y R : W.Domain} (tc : Rd_entry_d t c Q) (sm : Smdl_d (kp_pair_l k) c Y R) :
    W.CardinalLessOrEqual (kp_pair_l k) Y ω := by
  have d := h.diagram i Q G iq ig
  obtain_dep ⟨δ,a,F,N,J,X,rows,_,_,charts⟩ := h.stage t ((d.model_domain t).mpr ⟨c,tc⟩)
  obtain_dep ⟨b,V,S,iv,tb,src⟩ := charts i Q iq
  have eq := d.model_function.2 t b c tb tc
  subst b
  have eq := (smdl_unique_l (kp_pair_l k) src.1 sm).1
  subst V
  obtain_dep ⟨f,fi⟩ := rows.2
  obtain_dep ⟨_,_,_,_,_,_,_,_,covered⟩ := rows.1
  have iw := (h.models.2 i).mpr ⟨Q,iq⟩
  exact co_injection_restrict_l k (fun x hx => (covered x).mpr ⟨i,iw,Y,iv,hx⟩) ((co_inj0_iff_l k).mp fi)

/-- 从旧阶段实际计数图构造逐行完整赋值空间，因而把整个同时运行原样送入背景。
    模型、箭头、高度、参数和阶段证书都来自原条件中的同一运行。 -/
theorem cl_stage_run_image_l (CM : M.Models ZFC) (k : W.Models KP) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω κ z E α T Qs Gs H As L P B : W.Domain} {Ω : M.Domain}
    (wf : WellFounded M.mem) (hw : W.IsOmega ω) (nw : M.IsOmega (e ω)) (sep : Sep_schema_d W)
    (lim : W.IsLimitOrdinal κ) (branch : Mb_branch_schema_d W κ) (sub : W.MemberSubset ω κ)
    (power : W.IsPowerSetOf B κ) (upper : M.MemberSubset (e κ) Ω)
    (roots : ∀ i p, Rd_entry_d i p (e E) → Nonempty (Co_pmax_condition_d (ZFC.models_zf_l CM) (e ω) Ω (e z) p))
    (run : Cl_stage_run_native_d k ω κ z E α T Qs Gs H As L P) :
    Cl_stage_run_d CM (e ω) Ω (e z) (e α) (e T) (e Qs) (e Gs) (e H) (e As) (e L) (e E) := by
  let Z := ZFC.models_zf_l CM
  let K := ZF.modelsKP Z
  let I := kp_pair_l k
  let J := kp_pair_l K
  let h := cl_stage_run_native_view_l k run
  have mem {a b : W.Domain} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have rd a b F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F
  have pull {F : W.Domain} {a b : M.Domain} (ab : Rd_entry_d a b (e F)) := cl_image_entry_pull_l K k e ei full ab
  have val {F i : W.Domain} {a : M.Domain} (ia : Rd_entry_d (e i) a (e F)) : ∃ b, Rd_entry_d i b F ∧ e b = a := by
    obtain_dep ⟨j,b,jb,ej,eb⟩ := pull ia
    exact ⟨b,ei ej ▸ jb,eb⟩
  have arrow {G : W.Domain} {t s f : M.Domain} (tf : It_map_d (e G) t s f) := cl_image_it_map_pull_l K k e ei full tf
  have ar {G t s f : W.Domain} := cl_image_it_map_iff_l K k e ei full (G := G) (t := t) (s := s) (f := f)
  have along {G t s : W.Domain} {f : M.Domain} (tf : It_map_d (e G) (e t) (e s) f) :
      ∃ g, It_map_d G t s g ∧ e g = f := by
    obtain_dep ⟨t₀,s₀,g,edge,et,es,eg⟩ := arrow tf
    exact ⟨g,ei et ▸ ei es ▸ edge,eg⟩
  have lift {G D : W.Domain} (fn : W.IsSetFunction I G ∧ W.IsDomainOf I D G) :=
    cl_fn_domain_image_l K k e ei full fn.1 fn.2
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨Q,oq⟩ := (h.models.2 o).mp ow
  obtain_dep ⟨G,og⟩ := (h.arrows.2 o).mp ow
  have ord := (h.diagram o Q G oq og).order
  have ord' := cl_linear_order_image_l K k e ei full ord h.linear
  obtain_dep ⟨A,j,grid,index⟩ := co_ad_nat_index_l Z k sep e ei full hw nw
  have pair := (oc_grid_read_l k.1 (KP.exists_pair k)).mp grid
  have domain {Q G t s f : W.Domain} (iq : Rd_entry_d o Q Qs) (ig : Rd_entry_d o G Gs)
      (tf : It_map_d G t s f) : W.mem t α ∧ W.mem s α := by
    obtain_dep ⟨p,tag,pf⟩ := tf
    exact ord.bound t s ⟨p,tag,((h.diagram o Q G iq ig).map_domain p).mpr ⟨f,pf⟩⟩
  have space {i Q G t c X R : W.Domain} (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs)
      (tc : Rd_entry_d t c Q) (sm : Smdl_d I c X R) : ∃ D, W.IsFunctionSpace I D ω X := by
    exact cl_countable_space_l k pair index (cl_native_chart_count_l k h iq ig tc sm) sub power
  have chart {i Q t : W.Domain} {c X R : M.Domain} (iq : Rd_entry_d i Q Qs)
      (tc : Rd_entry_d (e t) c (e Q)) (sm : Smdl_d J c X R) :
      ∃ c₀ X₀ R₀, Rd_entry_d t c₀ Q ∧ Smdl_d I c₀ X₀ R₀ ∧ e c₀ = c ∧ e X₀ = X ∧ e R₀ = R := by
    obtain ⟨c₀,tc₀,rfl⟩ := val tc
    obtain_dep ⟨G,ig⟩ := (h.arrows.2 i).mp ((h.models.2 i).mpr ⟨Q,iq⟩)
    obtain_dep ⟨Y,S,src⟩ := (h.diagram i Q G iq ig).models t c₀ tc₀
    obtain_dep ⟨ey,es⟩ := smdl_unique_l J (image_smdl_l e ei full k K src) sm
    exact_pack ⟨c₀,Y,S,tc₀,src,rfl,ey,es⟩
  have restr {f g X : W.Domain} (same : ∀ a b, Rd_entry_d a b f ↔ W.mem a X ∧ Rd_entry_d a b g) :
      ∀ a b, Rd_entry_d a b (e f) ↔ M.mem a (e X) ∧ Rd_entry_d a b (e g) := by
    intro a b
    constructor
    · intro ab
      obtain_dep ⟨x,y,xy,rfl,rfl⟩ := pull ab
      obtain_dep ⟨hx,hxy⟩ := (same x y).mp xy
      exact ⟨mem.mpr hx,(rd x y g).mp hxy⟩
    · rintro ⟨hx,ab⟩
      obtain_dep ⟨x,y,xy,rfl,rfl⟩ := pull ab
      exact (rd x y f).mp ((same x y).mpr ⟨mem.mp hx,xy⟩)
  refine_pack ⟨⟨lift h.models,lift h.arrows,lift h.parameters,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,lift h.heights,lift h.common_keys,?_,?_,?_⟩
  · intro i Q G iq ig
    obtain_dep ⟨i,Q,iq₀,rfl,rfl⟩ := pull iq
    obtain ⟨G,ig₀,rfl⟩ := val ig
    let d := h.diagram i Q G iq₀ ig₀
    apply cl_diagram_image_l K k e ei full d ord'
    intro t s f c X R b Y S tf tc sb sm sn
    obtain_dep ⟨A,sa⟩ := space iq₀ ig₀ tc sm
    obtain_dep ⟨B,sb'⟩ := space iq₀ ig₀ sb sn
    exact cl_smap_image_l k Z e ei full wf sep lim branch sub hw nw sm sn sa sb'
      (d.elementary t s f c X R b Y S tf tc sb sm sn)
  · intro t ht
    obtain ⟨t,ht₀,rfl⟩ := (full α t).mp ht
    obtain_dep ⟨δ,a,F,N,J₀,X,rows,tδ,ta,charts⟩ := h.stage t ht₀
    have table := (cl_countable_rows_iff_l CM wf nw roots).mp (cl_countable_rows_image_l K k e ei full rows)
    refine_pack ⟨e δ,e a,e F,e N,e J₀,e X,table,(rd t δ H).mp tδ,(rd t a As).mp ta,?_⟩
    intro i Q iq
    obtain_dep ⟨i,Q,iq₀,rfl,rfl⟩ := pull iq
    obtain_dep ⟨c,Y,R,iy,tc,sm⟩ := charts i Q iq₀
    exact_pack ⟨e c,e Y,e R,(rd i Y N).mp iy,(rd t c Q).mp tc,image_smem_l e ei full k K sm⟩
  · intro i l Q G Q' G' iq ig lq lg t s f g tf tg
    obtain_dep ⟨i,Q,iq₀,rfl,rfl⟩ := pull iq
    obtain_dep ⟨l,Q',lq₀,rfl,rfl⟩ := pull lq
    obtain ⟨G,ig₀,rfl⟩ := val ig
    obtain ⟨G',lg₀,rfl⟩ := val lg
    obtain_dep ⟨t,s,f,tf₀,rfl,rfl,rfl⟩ := arrow tf
    obtain ⟨g,tg₀,rfl⟩ := along tg
    obtain_dep ⟨j,tj,read⟩ := h.common i l Q G Q' G' iq₀ ig₀ lq₀ lg₀ t s f g tf₀ tg₀
    refine ⟨e j,ar.mp tj,?_⟩
    intro c X R b Y S tc tb sx sy
    obtain_dep ⟨c,X,R,tc₀,sm,rfl,rfl,rfl⟩ := chart iq₀ tc sx
    obtain_dep ⟨b,Y,S,tb₀,sn,rfl,rfl,rfl⟩ := chart lq₀ tb sy
    exact ⟨restr (read c X R b Y S tc₀ tb₀ sm sn).1,restr (read c X R b Y S tc₀ tb₀ sm sn).2⟩
  · intro i Q t s j c X R b Y S iq tj tc sb sx sy
    obtain_dep ⟨i,Q,iq₀,rfl,rfl⟩ := pull iq
    obtain_dep ⟨t,s,j,tj₀,rfl,rfl,rfl⟩ := arrow tj
    obtain_dep ⟨c,X,R,tc₀,sm,rfl,rfl,rfl⟩ := chart iq₀ tc sx
    obtain_dep ⟨b,Y,S,sb₀,sn,rfl,rfl,rfl⟩ := chart iq₀ sb sy
    exact (rd X Y j).mp (h.carrier i Q t s j c X R b Y S iq₀ tj₀ tc₀ sb₀ sm sn)
  · intro i G t s g δ β ig tg tδ sβ
    obtain_dep ⟨i,G,ig₀,rfl,rfl⟩ := pull ig
    obtain_dep ⟨t,s,g,tg₀,rfl,rfl,rfl⟩ := arrow tg
    obtain ⟨δ,tδ₀,rfl⟩ := val tδ
    obtain ⟨β,sβ₀,rfl⟩ := val sβ
    exact (rd δ β g).mp (h.move i G t s g δ β ig₀ tg₀ tδ₀ sβ₀)
  · intro i G t s g δ ig tg tδ x hx
    obtain_dep ⟨i,G,ig₀,rfl,rfl⟩ := pull ig
    obtain_dep ⟨t,s,g,tg₀,rfl,rfl,rfl⟩ := arrow tg
    obtain ⟨δ,tδ₀,rfl⟩ := val tδ
    obtain ⟨x,hx₀,rfl⟩ := (full δ x).mp hx
    exact (rd x x g).mp (h.fix i G t s g δ ig₀ tg₀ tδ₀ x hx₀)
  · intro i G t s g a b ig tg ta sb
    obtain_dep ⟨i,G,ig₀,rfl,rfl⟩ := pull ig
    obtain_dep ⟨t,s,g,tg₀,rfl,rfl,rfl⟩ := arrow tg
    obtain ⟨a,ta₀,rfl⟩ := val ta
    obtain ⟨b,sb₀,rfl⟩ := val sb
    exact (rd a b g).mp (h.parameter i G t s g a b ig₀ tg₀ ta₀ sb₀)
  · intro t s hs ts
    obtain ⟨s,hs₀,rfl⟩ := (full α s).mp hs
    obtain ⟨t,ts₀,rfl⟩ := (full s t).mp ts
    exact (rd t s T).mp (h.linear t s hs₀ ts₀)
  · intro t f tf x y xy
    obtain_dep ⟨t,s,f,tf₀,rfl,eq,rfl⟩ := arrow tf
    have eq := ei eq
    subst s
    obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
    exact congrArg e (h.diagonal t f tf₀ x y xy₀)
  · intro t δ tδ
    obtain_dep ⟨t,δ,tδ₀,rfl,rfl⟩ := pull tδ
    exact upper (e δ) (mem.mpr (h.small t δ tδ₀))
  · intro t s δ β ts tδ sβ
    obtain_dep ⟨t,δ,tδ₀,rfl,rfl⟩ := pull tδ
    obtain_dep ⟨s,β,sβ₀,rfl,rfl⟩ := pull sβ
    exact mem.mpr (h.strict t s δ β (mem.mp ts) tδ₀ sβ₀)

end YesMetaZFC.SetTheory.Pmax
