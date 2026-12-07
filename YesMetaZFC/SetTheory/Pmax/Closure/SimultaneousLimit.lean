import YesMetaZFC.SetTheory.Pmax.Closure.LimitConeTable
import YesMetaZFC.SetTheory.Pmax.Closure.LimitRowTransport

/-! # 从同时阶段史构造可数极限或第一不可数末端的行表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 极限阶段的共同高度、参数、普通迭代档案和同时极限腿均从旧阶段史恢复。
    在可数阶段得到整个载体并的计数图，在第一不可数序数处得到精确末高度。 -/
theorem Cl_stage_columns_d.limit_rows_l {ω Ω z α T Qs Gs H As L E C : M.Domain}
    (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal α)
    (lin : ∀ t s, M.mem s α → M.mem t s → Rd_entry_d t s T)
    (hh : M.IsSetFunction I H) (dom : M.IsDomainOf I α H)
    (small : ∀ i k, Rd_entry_d i k H → M.mem k Ω)
    (strict : ∀ i l k q, M.mem i l → Rd_entry_d i k H → Rd_entry_d l q H → M.mem k q)
    (ef : M.IsSetFunction I E) (table : Cl_limit_cones_d K ω α Qs Gs C) :
    ∃ β a' F' N' J' X', Cl_row_core_d CM ω Ω z β a' E F' N' J' X' ∧
      (M.mem α Ω → M.mem β Ω ∧ M.CardinalLessOrEqual I X' ω) ∧ (α = Ω → β = Ω) ∧
      (∀ x, M.mem x β ↔ ∃ t k, Rd_entry_d t k H ∧ M.mem x k) ∧
      (∀ x, M.mem x a' ↔ ∃ t a, Rd_entry_d t a As ∧ M.mem x a) ∧
      ∀ i r Q G Y, Rd_entry_d i r C → Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i Y N' →
        ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ v 1 = Y ∧ Smem_d I (v 0) Y (v 2) ∧
          It_cone_d I ω α Q G (v 0) Y (v 2) (v 3) ∧
          ∀ t a f, Rd_entry_d t a As → Rd_entry_d t f (v 3) → Rd_entry_d a a' f := by
  obtain_dep ⟨cf,cd,cones⟩ := table
  let A := {i : M.Domain // M.mem i ω}
  obtain_dep ⟨Q,iq⟩ := Classical.axiomOfChoice (fun i : A => (h.models.2 i.val).mp i.property)
  obtain_dep ⟨G,ig⟩ := Classical.axiomOfChoice (fun i : A => (h.arrows.2 i.val).mp i.property)
  obtain_dep ⟨r,ir⟩ := Classical.axiomOfChoice (fun i : A => (cd i.val).mp i.property)
  obtain_dep ⟨v,cv⟩ := Classical.axiomOfChoice (fun i : A => cones i.val (r i) (Q i) (G i) (ir i) (iq i) (ig i))
  obtain_dep ⟨t,ht⟩ := lim.2.1
  obtain_dep ⟨δ,a,F,N,J,X,old,tδ,ta,stage⟩ := h.stage t ht
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  let o₀ : A := ⟨o,ow⟩
  have stageInfo (i : A) : ∃ u : Fin 4 → M.Domain, Rd_entry_d t (u 0) (Q i) ∧ Rd_entry_d i.val (u 1) N ∧
      Rd_entry_d i.val (u 3) J ∧ Smem_d I (u 0) (u 1) (u 2) ∧ M.TransitiveSet (u 1) := by
    obtain_dep ⟨c,Y,R,_,tc,src⟩ := stage i.val (Q i) (iq i)
    obtain_dep ⟨U,iy,iu,ty,sm,_,_⟩ := h.stage_row_l CM old stage (iq i) tc src.1
    exact_pack ⟨fun k => [c,Y,R,U].get k,tc,iy,iu,sm,ty⟩
  obtain_dep ⟨u,hu⟩ := Classical.axiomOfChoice stageInfo
  obtain_dep ⟨f,hf⟩ := Classical.axiomOfChoice (fun i : A => ((cv i).2.2.2.domain t).mp ht)
  have em (i : A) := (cv i).2.2.2.elementary t (f i) (u i 0) (u i 1) (u i 2) (hf i) (hu i).1 (hu i).2.2.2.1.1
  have heights (i : A) := h.height_l CM hw ⟨t,ht⟩ lin hh dom (iq i) (ig i) (cv i).2.2.2 (cv i).2.2.1 (cv i).2.1
  obtain_dep ⟨β,ob,readβ,_,_⟩ := heights o₀
  have bounds := cl_limit_height_bounds_l CM hw hΩ lim hh dom small strict ob readβ
  have kimg (i : A) : Rd_entry_d δ β (f i) := by
    obtain_dep ⟨b,_,read,img,_⟩ := heights i
    exact (Z.1.eq_of_same_members b β (fun x => (read x).trans (readβ x).symm)) ▸ img t δ (f i) tδ (hf i)
  have compare (i l : A) (il : M.mem i.val l.val) := h.compare_l CM hw ⟨t,ht⟩ lin il (iq i) (ig i) (iq l) (ig l)
    (cv i).2.2.2 (cv l).2.2.2 (cv i).2.2.1 (cv l).2.2.1 (cv i).2.1 (cv l).2.1
  have agree (i l : A) (il : M.mem i.val l.val) {x y : M.Domain} (xy : Rd_entry_d x y (f i)) : Rd_entry_d x y (f l) :=
    (compare i l il).2.2 t (f i) (f l) x y (hf i) (hf l) xy
  have aY (i : A) := (old.toCl_row_core_d.parameter_l CM wf hw (hu i).2.1 (hu i).2.2.1).1
  obtain_dep ⟨a',_,aa⟩ := (em o₀).1.1.2.2 a (aY o₀)
  have aimg (i : A) : Rd_entry_d a a' (f i) := by
    rcases (hw.isOrdinal K).wellOrder.linear.compare i.val i.property o ow with eq | lt | gt
    · have same : i = o₀ := Subtype.ext (Z.1.eq_of_same_members i.val o eq)
      exact same.symm ▸ aa
    · obtain_dep ⟨a₀,_,ha⟩ := (em i).1.1.2.2 a (aY i)
      exact (em o₀).1.1.1.2 a a₀ a' (agree i o₀ lt ha) aa ▸ ha
    · exact agree o₀ i gt aa
  have paramInfo (i : A) {s b c Y R : M.Domain} (sb : Rd_entry_d s b As) (sc : Rd_entry_d s c (Q i))
      (src : Smdl_d I c Y R) : ∃ k, Rd_entry_d s k H ∧ M.TransitiveSet Y ∧ Smem_d I c Y R ∧
        M.mem b Y ∧ M.MemberSubset b k := by
    obtain_dep ⟨k,b',F,N,J,X,h₀,sk,sb',stage⟩ := h.stage s ((h.parameters.2 s).mpr ⟨b,sb⟩)
    obtain_dep ⟨L,iy,il,tr,sm,_,_⟩ := h.stage_row_l CM h₀ stage (iq i) sc src
    obtain_dep ⟨own,sub⟩ := h₀.toCl_row_core_d.parameter_l CM wf hw iy il
    exact ⟨k,sk,tr,sm,h.parameters.1.2 s b' b sb' sb ▸ ⟨own,sub⟩⟩
  have aAll (i : A) s b g (sb : Rd_entry_d s b As) (sg : Rd_entry_d s g (v i 3)) : Rd_entry_d b a' g := by
    have d := h.diagram i (Q i) (G i) (iq i) (ig i)
    have cone := (cv i).2.2.2
    have hs := (cone.domain s).mpr ⟨g,sg⟩
    have later : ∃ q, M.mem q α ∧ Rd_entry_d t q T ∧ Rd_entry_d s q T := by
      rcases lim.1.wellOrder.linear.compare t ht s hs with eq | ts | st
      · have e := Z.1.eq_of_same_members t s eq
        exact ⟨s,hs,e.symm ▸ d.order.refl s hs,d.order.refl s hs⟩
      · exact ⟨s,hs,lin t s hs ts,d.order.refl s hs⟩
      · exact ⟨t,ht,d.order.refl t ht,lin s t ht st⟩
    obtain_dep ⟨q,hq,tq,sq⟩ := later
    obtain_dep ⟨b',qb⟩ := (h.parameters.2 q).mp hq
    obtain_dep ⟨c,Y,R,qc,sm⟩ := d.model_l Z hq
    obtain_dep ⟨j,qj⟩ := (cone.domain q).mp hq
    obtain_dep ⟨x,tx⟩ := d.map_l Z tq
    obtain_dep ⟨y,sy⟩ := d.map_l Z sq
    obtain_dep ⟨_,_,_,_,bY,_⟩ := paramInfo i qb qc sm
    obtain_dep ⟨a₀,_,bx⟩ := (cone.elementary q j c Y R qj qc sm).1.1.2.2 b' bY
    have et := cone.commute t q x (f i) j tx (hf i) qj a b' a₀ (h.parameter i.val (G i) t q x a b' (ig i) tx ta qb) bx
    have eq := (em i).1.1.1.2 a a₀ a' et (aimg i)
    exact cone.commute s q y g j sy sg qj b b' a' (h.parameter i.val (G i) s q y b b' (ig i) sy sb qb) (eq ▸ bx)
  have readA x : M.mem x a' ↔ ∃ s b, Rd_entry_d s b As ∧ M.mem x b := by
    let i := o₀
    have d := h.diagram i (Q i) (G i) (iq i) (ig i)
    have cone := (cv i).2.2.2
    have src {s b g : M.Domain} (sb : Rd_entry_d s b As) (sg : Rd_entry_d s g (v i 3)) :
        ∃ k, Rd_entry_d s k H ∧ M.MemberSubset b k ∧
          ∀ x y, Rd_entry_d x y g → (M.mem x b ↔ M.mem y a') := by
      obtain_dep ⟨c,Y,R,sc,sm⟩ := d.model_l Z ((cone.domain s).mpr ⟨g,sg⟩)
      obtain_dep ⟨k,sk,_,mem,_,sub⟩ := paramInfo i sb sc sm
      exact ⟨k,sk,sub,fun x y xy => Smap_d.member_l I Z hw mem (cv i).2.2.1
        (cone.elementary s g c Y R sg sc sm) xy (aAll i s b g sb sg)⟩
    have fixed {s k g x : M.Domain} (sk : Rd_entry_d s k H) (sg : Rd_entry_d s g (v i 3)) (xk : M.mem x k) :
        Rd_entry_d x x g := by
      obtain_dep ⟨_,_,_,_,keep⟩ := heights i
      exact keep s k g x sk sg xk
    constructor
    · intro xa
      obtain_dep ⟨s,g,y,sg,yx⟩ := cone.cover x ((cv i).2.1 a' ((em i).1.1.output_mem_of_pairMember aa) x xa)
      have hs := (cone.domain s).mpr ⟨g,sg⟩
      obtain_dep ⟨b,sb⟩ := (h.parameters.2 s).mp hs
      obtain_dep ⟨k,sk,sub,mem⟩ := src sb sg
      have yb := (mem y x yx).mpr xa
      obtain_dep ⟨c,Y,R,sc,sm⟩ := d.model_l Z hs
      have eq := (cone.elementary s g c Y R sg sc sm).1.1.1.2 y y x (fixed sk sg (sub y yb)) yx
      exact ⟨s,b,sb,eq ▸ yb⟩
    · rintro ⟨s,b,sb,xb⟩
      obtain_dep ⟨g,sg⟩ := (cone.domain s).mp ((h.parameters.2 s).mpr ⟨b,sb⟩)
      obtain_dep ⟨k,sk,sub,mem⟩ := src sb sg
      exact (mem x x (fixed sk sg (sub x xb))).mp xb
  obtain ⟨U,hu'⟩ := Classical.axiomOfChoice (fun i : A => by
    obtain_dep ⟨_,_,_,src,_⟩ := old.theory i.val (u i 1) (u i 3) (hu i).2.1 (hu i).2.2.1
    exact (em i).1.1.2.2 (u i 3) src.ideal_mem)
  have transport (i l : A) (il : M.mem i.val l.val) :=
    old.limit_link_l CM wf hw zero ef il (hu i).2.1 (hu i).2.2.1 (hu l).2.1 (hu l).2.2.1
      (cv l).2.1 (cv l).2.2.1 (fun c R src => by
        obtain_dep ⟨eq,rel⟩ := smem_unique_l I Z.1 (hu l).2.2.2.1 src
        exact eq ▸ em l) (em i).1.1 (fun _ _ => agree i l il)
      ((compare i l il).2.1 t (u i 0) (u i 1) (u i 2) (f l) (hu i).1 (hu i).2.2.2.1.1 (hf l))
      (kimg l) (aimg l) (by
        obtain_dep ⟨_,_,_,_,fix⟩ := heights l
        exact fix t δ (f l) · tδ (hf l) ·)
  have links (i l : A) (il : M.mem i.val l.val) :
      M.mem (v i 1) (v l 1) ∧ Co_ns_trace0_d (U i) (v i 1) (U l) ∧
      (∃ s, M.mem s (v l 1) ∧ M.IsSetInjectionFromTo I s (v i 1) β) ∧
      ∃ p r, ∃ _ : Co_pmax_condition_d Z ω Ω z p, ∃ w : Fin 19 → M.Domain,
        Rd_entry_d i.val p E ∧ Kh_counted_in_d (v l 1) ω p ∧ M.mem r (v l 1) ∧ Rt_tuple_d w r ∧
          Cl_limit_record_d ω z β a' p w ∧ w 12 = v i 1 ∧ w 15 = U i := by
    obtain_dep ⟨xy,B,D,lb,ld,trace,inj,p,r,P,w,ip,hc,rW,tag,rec,y,b,_⟩ := transport i l il
    have e := (em i).1.1.1.2 _ _ _ lb (hu' i).2
    have e' := (em l).1.1.1.2 _ _ _ ld (hu' l).2
    exact_pack ⟨xy,e ▸ e' ▸ trace,inj,p,r,P,w,ip,hc,rW,tag,rec,y,b.trans e⟩
  have archive (i : A) : ∃ p r, ∃ _ : Co_pmax_condition_d Z ω Ω z p, ∃ w : Fin 19 → M.Domain,
      Rd_entry_d i.val p E ∧ Rt_tuple_d w r ∧ Cl_limit_record_d ω z β a' p w ∧ w 12 = v i 1 ∧ w 15 = U i := by
    obtain_dep ⟨l,s,lw⟩ := hw.1.2 i.val i.property
    obtain_dep ⟨_,_,_,p,r,P,w,ip,_,_,tag,rec,y,u⟩ := links i ⟨l,lw⟩ s.predecessor_mem
    exact_pack ⟨p,r,P,w,ip,tag,rec,y,u⟩
  let φ : BinarySchema 5 := {
    code := closedₛ cl_limit_code_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  let ρ : Env M 5 := ⟨fun i => [ω,z,β,a',E].get i,fun _ => z⟩
  have sat i r : φ.denote ρ i r ↔ Cl_limit_code_d ω z β a' E i r := readₛ cl_limit_code_sat_l K ..
  obtain_dep ⟨_,F',ff,cert⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun i iw => by
    obtain_dep ⟨p,r,_,w,ip,tag,rec,_,_⟩ := archive ⟨i,iw⟩
    exact ⟨r,(sat i r).mpr ⟨p,w,ip,tag,rec⟩⟩)
  have codes i r (ir : Rd_entry_d i r F') := (sat i r).mp (cert i r ir)
  have records i r (ir : Rd_entry_d i r F') : ∃ w : Fin 19 → M.Domain, Rt_tuple_d w r := by
    obtain_dep ⟨p,w,_,tag,_⟩ := codes i r ir
    exact ⟨w,tag⟩
  obtain_dep ⟨N',nf,nd,nr⟩ := cl_record_column_l CM ff records 12
  obtain_dep ⟨J',jf,jd,jr⟩ := cl_record_column_l CM ff records 15
  have record (i : A) r (ir : Rd_entry_d i.val r F') : ∃ p, ∃ _ : Co_pmax_condition_d Z ω Ω z p, ∃ w : Fin 19 → M.Domain,
      Rd_entry_d i.val p E ∧ Rt_tuple_d w r ∧ Cl_limit_record_d ω z β a' p w ∧ w 12 = v i 1 ∧ w 15 = U i := by
    obtain_dep ⟨p,w,ip,tag,rec⟩ := codes i.val r ir
    obtain_dep ⟨q,_,P,w',iq,_,rec',wy,wU⟩ := archive i
    have pq := ef.2 i.val q p iq ip
    subst q
    obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
    obtain_dep ⟨_,_,_,_,_,_,hy,_,_,hU⟩ := cl_limit_record_eq_l Z wf hw zero P root rec rec'
    exact_pack ⟨p,P,w,ip,tag,rec,hy.trans wy,hU.trans wU⟩
  have names (i : A) : Rd_entry_d i.val (v i 1) N' ∧ Rd_entry_d i.val (U i) J' := by
    obtain_dep ⟨r,ir⟩ := (ff.2.1 i.val).mp i.property
    obtain_dep ⟨_,_,w,_,tag,_,wy,wU⟩ := record i r ir
    exact ⟨(nr i.val (v i 1)).mpr ⟨r,w,ir,tag,wy⟩,(jr i.val (U i)).mpr ⟨r,w,ir,tag,wU⟩⟩
  have row i Y B (iy : Rd_entry_d i Y N') (ib : Rd_entry_d i B J') :
      ∃ p, ∃ _ : Co_pmax_condition_d Z ω Ω z p, ∃ r, ∃ w : Fin 19 → M.Domain,
        Rd_entry_d i p E ∧ Rd_entry_d i r F' ∧ Rt_tuple_d w r ∧ Cl_limit_record_d ω z β a' p w ∧ w 12 = Y ∧ w 15 = B := by
    let j : A := ⟨i,(nd i).mpr ⟨Y,iy⟩⟩
    obtain_dep ⟨r,ir⟩ := (ff.2.1 i).mp j.property
    obtain_dep ⟨p,P,w,ip,tag,rec,wy,wB⟩ := record j r ir
    exact_pack ⟨p,P,r,w,ip,ir,tag,rec,wy.trans (nf.2 i _ Y (names j).1 iy),wB.trans (jf.2 i _ B (names j).2 ib)⟩
  obtain_dep ⟨V,range⟩ := rd_fun_exists_l K .range N' N' N'
  obtain_dep ⟨X',union⟩ := KP.exists_union K V
  have un x : M.mem x X' ↔ ∃ i Y, Rd_entry_d i Y N' ∧ M.mem x Y := by
    refine (union x).trans ⟨?_,?_⟩
    · rintro ⟨Y,yV,xy⟩
      obtain_dep ⟨i,iy⟩ := (range Y).mp yV
      exact ⟨i,Y,iy,xy⟩
    · rintro ⟨i,Y,iy,xy⟩
      exact ⟨Y,(range Y).mpr ⟨i,iy⟩,xy⟩
  have full : M.IsSetFunctionFromTo I N' ω V := ⟨nf,nd,fun i iw => ⟨v ⟨i,iw⟩ 1,
    (range _).mpr ⟨i,(names ⟨i,iw⟩).1⟩,(names ⟨i,iw⟩).1⟩⟩
  have small' (βΩ : M.mem β Ω) := ZFC.cc_union_countable_l I CM hw full un (fun Y yV => by
    obtain_dep ⟨i,iy⟩ := (range Y).mp yV
    have iw := full.input_mem_of_pairMember iy
    obtain_dep ⟨l,s,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨g,_,inj⟩ := (links ⟨i,iw⟩ ⟨l,lw⟩ s.predecessor_mem).2.2.1
    obtain_dep ⟨k,inj'⟩ := (hΩ.2 β ob).mp βΩ
    exact nf.2 i _ Y (names ⟨i,iw⟩).1 iy ▸ ZF.exists_compositionInjection Z I inj inj')
  refine_pack ⟨β,a',F',N',J',X',?_,fun ha => ⟨bounds.1 ha,small' (bounds.1 ha)⟩,bounds.2,readβ,readA,?_⟩
  · refine_pack ⟨⟨ff.1,ff.2.1⟩,⟨nf,nd⟩,⟨jf,jd⟩,codes,row,?_,?_,?_,?_⟩
    · intro i Y B iy ib
      obtain_dep ⟨_,P,_,_,_,_,_,rec,hy,hb⟩ := row i Y B iy ib
      exact hy ▸ hb ▸ cl_limit_record_theory_l Z wf hw P rec
    · intro i l Y W B D il iy ib lw ld
      let i₀ : A := ⟨i,full.input_mem_of_pairMember iy⟩
      let l₀ : A := ⟨l,full.input_mem_of_pairMember lw⟩
      obtain_dep ⟨xy,trace,inj,p,r,_,w,ip,hc,rr,tag,rec,wy,wb⟩ := links i₀ l₀ il
      have y := nf.2 i _ Y (names i₀).1 iy
      have d := nf.2 l _ W (names l₀).1 lw
      have b := jf.2 i _ B (names i₀).2 ib
      have e := jf.2 l _ D (names l₀).2 ld
      exact y ▸ d ▸ b ▸ e ▸ ⟨xy,trace,inj,p,r,w,ip,hc,rr,tag,rec,wy,wb⟩
    · intro x
      exact (un x).trans ⟨fun ⟨i,Y,iy,xy⟩ => ⟨i,full.input_mem_of_pairMember iy,Y,iy,xy⟩,
        fun ⟨i,_,Y,iy,xy⟩ => ⟨i,Y,iy,xy⟩⟩
    · intro x xx y yx
      obtain_dep ⟨i,Y,iy,xy⟩ := (un x).mp xx
      let j : A := ⟨i,full.input_mem_of_pairMember iy⟩
      have tr : M.TransitiveSet Y := nf.2 i _ Y (names j).1 iy ▸ (cv j).2.1
      exact (un y).mpr ⟨i,Y,iy,tr x xy y yx⟩
  · intro i s Q' G' Y iS iQ iG iy
    let j : A := ⟨i,full.input_mem_of_pairMember iy⟩
    have eq := cf.2 i (r j) s (ir j) iS
    have eqQ := h.models.1.2 i (Q j) Q' (iq j) iQ
    have eqG := h.arrows.1.2 i (G j) G' (ig j) iG
    have ey := nf.2 i (v j 1) Y (names j).1 iy
    exact_pack ⟨v j,eq ▸ (cv j).1,ey,ey ▸ (cv j).2.2.1,eqQ ▸ eqG ▸ ey ▸ (cv j).2.2.2,aAll j⟩

end YesMetaZFC.SetTheory.Pmax
