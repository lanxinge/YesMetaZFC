import YesMetaZFC.SetTheory.Pmax.Closure.SimultaneousLimit
import YesMetaZFC.SetTheory.Pmax.Hull.BranchCover

/-! # 把逐行的极限腿并成实际共同箭头 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate Cl_limit_leg_edge_d / cl_limit_leg_edge_m (C t x y) in M using (Extensional M) :=
  ⟪∃ i r f, ∃ v : 4, rd_entry0_sat_l(i,r,C) ∧ rt_tuple_sat_l(v,r) ∧
    rd_entry0_sat_l(t,f,v[3] ) ∧ rd_entry0_sat_l(x,y,f)⟫

private set_predicate Cl_limit_leg_code_d / cl_limit_leg_code_m (C t j) in M using (Extensional M) :=
  ⟪(∀ x y, rd_entry0_sat_l(x,y,j) ↔ Cl_limit_leg_edge_d(C,t,x,y)) ∧
    (∀ q ∈ j, ∃ x y, kpair0_sat_l(q,x,y))⟫

private set_predicate Cl_limit_leg_pair_d / cl_limit_leg_pair_m (C t q) in M using (Extensional M) :=
  ⟪∃ x y, kpair0_sat_l(q,x,y) ∧ Cl_limit_leg_edge_d(C,t,x,y)⟫

structure Cl_limit_legs_d (kp : M.Models KP) (α C D : M.Domain) : Prop where
  function : M.IsSetFunction (kp_pair_l kp) D
  domain : M.IsDomainOf (kp_pair_l kp) α D
  edges : ∀ t j, Rd_entry_d t j D →
    (∀ x y, Rd_entry_d x y j ↔ ∃ i r f, ∃ v : Fin 4 → M.Domain,
      Rd_entry_d i r C ∧ Rt_tuple_d v r ∧ Rd_entry_d t f (v 3) ∧ Rd_entry_d x y f) ∧
    M.IsSetRelation (kp_pair_l kp) j

/-- 同一原条件的极限档案，在早期高度以下保留全部普通历史。 -/
noncomputable def Cl_archive_prefix_d (ω z δ a β b E : M.Domain) : Prop :=
  ∀ i p, M.mem i ω → Rd_entry_d i p E → ∀ (v w : Fin 19 → M.Domain),
    Cl_limit_record_d ω z δ a p v → Cl_limit_record_d ω z β b p w →
    ∀ t, M.mem t δ → Co_history_stage_same_d t (v 3) (w 3) (v 4) (w 4) (v 5) (w 5)

/-- 传递界内分离各行腿图的并，然后沿旧阶指标统一收集整张函数。 -/
theorem cl_limit_legs_collect_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {Ω α C B : M.Domain} (sub : M.MemberSubset α Ω) (uniform : Sc_uniform_schema_d M Ω)
    (tr : M.TransitiveSet B) (into : M.mem C B) :
    ∃ D, Cl_limit_legs_d kp α C D := by
  let φ : BinarySchema 1 := {code := closedₛ cl_limit_leg_code_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  have sat t j : φ.denote ρ t j ↔ Cl_limit_leg_code_d C t j := readₛ cl_limit_leg_code_sat_l kp.1 ..
  obtain_dep ⟨D,_,out,read⟩ := uniform φ ρ α sub (fun t _ => by
    let ψ : UnarySchema 2 := {code := closedₛ cl_limit_leg_pair_m (.bound 1) (.bound 2) .newest}
    let η : Env M 2 := ⟨fun i => [C,t].get i,fun _ => t⟩
    have sat' q : ψ.denote η q ↔ Cl_limit_leg_pair_d C t q := readₛ cl_limit_leg_pair_sat_l kp.1 ..
    obtain_dep ⟨j,cut⟩ := sep ψ η B
    refine ⟨j,(sat t j).mpr ⟨fun x y => ?_,fun q qj => ?_⟩⟩
    · constructor
      · rintro ⟨q,tag,qj⟩
        obtain_dep ⟨x',y',tag',edge⟩ := (sat' q).mp ((cut q).mp qj).2
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
        exact edge
      · intro edge
        obtain_dep ⟨i,r,f,v,ir,tag,tf,xy⟩ := edge
        have val {x y S} (sB : M.mem S B) (edge : Rd_entry_d x y S) : M.mem y B := by
          obtain_dep ⟨q,pair,qs⟩ := edge
          exact (pair.mem_l M tr (tr S sB q qs)).2
        obtain_dep ⟨q,qr,qC⟩ := ir
        have rB := (qr.mem_l M tr (tr C into q qC)).2
        have fB := val (Rt_tuple_d.members_l tag tr rB 3) tf
        obtain_dep ⟨p,pxy,pf⟩ := xy
        exact ⟨p,pxy,(cut p).mpr ⟨tr f fB p pf,(sat' p).mpr
          ⟨x,y,pxy,i,r,f,v,⟨q,qr,qC⟩,tag,tf,⟨p,pxy,pf⟩⟩⟩⟩
    · obtain_dep ⟨x,y,tag,_⟩ := (sat' q).mp ((cut q).mp qj).2
      exact ⟨x,y,tag⟩)
  have fn := fn0_function_l kp out
  exact ⟨D,⟨fn.1,fn.2.1,fun t j tj => (sat t j).mp (read t j tj)⟩⟩

/-- 背景中的同一构造用 ZFC 的替代和选择收集。 -/
theorem cl_limit_legs_zfc_l {α C : M.Domain} : ∃ D, Cl_limit_legs_d K α C D := by
  obtain_dep ⟨B,tr,inB,_⟩ := ZF.tc_exists_l I Z C
  refine cl_limit_legs_collect_l K (ZF.separates_l Z) (fun _ h => h) ?_ tr inB
  intro n φ ρ A _ total
  obtain_dep ⟨Y,F,ff,read⟩ := ZFC.collect_choice_l I CM φ ρ A total
  exact ⟨F,Y,fn0_of_function_l K ff,read⟩

/-- 同时迭代的实际极限行表连同全部旧阶段的共同极限箭头。
    各行的极限腿是共同箭头的精确限制，较晚列见证旧载体送到对应的新载体。 -/
theorem Cl_stage_columns_d.simultaneous_limit_l {ω Ω z α T Qs Gs H As L E C D : M.Domain}
    (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal α)
    (lin : ∀ t s, M.mem s α → M.mem t s → Rd_entry_d t s T)
    (hh : M.IsSetFunction I H) (dom : M.IsDomainOf I α H) (lf : M.IsSetFunction I L)
    (small : ∀ i k, Rd_entry_d i k H → M.mem k Ω)
    (strict : ∀ i l k q, M.mem i l → Rd_entry_d i k H → Rd_entry_d l q H → M.mem k q)
    (ef : M.IsSetFunction I E) (table : Cl_limit_cones_d K ω α Qs Gs C)
    (legs : Cl_limit_legs_d K α C D) :
    ∃ β a' F' N' J' X', Cl_row_core_d CM ω Ω z β a' E F' N' J' X' ∧ M.IsLimitOrdinal β ∧
      (M.mem α Ω → M.mem β Ω ∧ M.CardinalLessOrEqual I X' ω) ∧ (α = Ω → β = Ω) ∧
      (∀ x, M.mem x β ↔ ∃ t k, Rd_entry_d t k H ∧ M.mem x k) ∧
      (∀ t k, Rd_entry_d t k H → M.mem k β) ∧
      (∀ x, M.mem x a' ↔ ∃ t a, Rd_entry_d t a As ∧ M.mem x a) ∧
      (∀ i r Q G Y, Rd_entry_d i r C → Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i Y N' →
        ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ v 1 = Y ∧ Smem_d I (v 0) Y (v 2) ∧
          It_cone_d I ω α Q G (v 0) Y (v 2) (v 3) ∧
          ∀ t a f, Rd_entry_d t a As → Rd_entry_d t f (v 3) → Rd_entry_d a a' f) ∧
      (∀ t j, Rd_entry_d t j D → ∀ δ a F N J X, Cl_limit_row_table_d CM ω Ω z δ a E F N J X →
        Rd_entry_d t δ H → Rd_entry_d t a As →
        (∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d t c Q ∧ Smem_d I c Y R) →
        M.IsSetInjectionFromTo I j X X' ∧ Rd_entry_d δ β j ∧ Rd_entry_d a a' j ∧
        (∀ x, M.mem x δ → Rd_entry_d x x j) ∧
        (∀ i U U', Rd_entry_d i U J → Rd_entry_d i U' J' → Rd_entry_d U U' j) ∧
        Cl_archive_prefix_d ω z δ a β a' E ∧
        ∀ i Y A, Rd_entry_d i Y N → Rd_entry_d i A N' → Rd_entry_d Y A j ∧
          ∃ Q G r f c R, ∃ v : Fin 4 → M.Domain, Rd_entry_d i Q Qs ∧ Rd_entry_d i G Gs ∧ Rd_entry_d i r C ∧
            Rt_tuple_d v r ∧ Rd_entry_d t f (v 3) ∧ Rd_entry_d t c Q ∧ Smem_d I c Y R ∧
            v 1 = A ∧ Smem_d I (v 0) A (v 2) ∧ Smap_d I ω c (v 0) Y A f ∧
            ∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j) ∧
      (∀ t s g j k X Y, Rd_entry_d t j D → Rd_entry_d s k D → Rd_entry_d t s T → It_map_d L t s g →
        M.IsSetFunctionFromTo I g X Y → M.IsSetFunctionFromTo I j X X' → M.IsSetFunctionFromTo I k Y X' →
        It_comp_d g k j) ∧
      (∀ y, M.mem y X' ↔ ∃ t j x, Rd_entry_d t j D ∧ Rd_entry_d x y j) := by
  obtain_dep ⟨β,a',F',N',J',X',new,small',last,sup,params,cones⟩ :=
    h.limit_rows_l CM wf hw zero hΩ lim lin hh dom small strict ef table
  obtain_dep ⟨cf,cd,_⟩ := table
  obtain_dep ⟨_,dd,read⟩ := legs
  have ne := lim.2.1
  have βlim : M.IsLimitOrdinal β := by
    obtain_dep ⟨i,_,iw⟩ := hw.1.1
    obtain_dep ⟨Y,iy⟩ := (new.models.2 i).mp iw
    obtain_dep ⟨U,iu⟩ := (new.ideals.2 i).mp iw
    obtain_dep ⟨_,_,_,row,_⟩ := new.theory i Y U iy iu
    exact row.limit
  have βstrict t k (tk : Rd_entry_d t k H) : M.mem k β := by
    obtain_dep ⟨s,hs,ts⟩ := lim.2.2 t ((dom t).mpr ⟨k,tk⟩)
    obtain_dep ⟨q,sq⟩ := (dom s).mp hs
    exact (sup k).mpr ⟨s,q,sq,strict t s k q ts tk sq⟩
  have cover y : M.mem y X' ↔ ∃ t j x, Rd_entry_d t j D ∧ Rd_entry_d x y j := by
    constructor
    · intro yy
      obtain_dep ⟨i,iw,B,ib,yB⟩ := (new.union y).mp yy
      obtain_dep ⟨r,ir⟩ := (cd i).mp iw
      obtain_dep ⟨Q,iq⟩ := (h.models.2 i).mp iw
      obtain_dep ⟨G,ig⟩ := (h.arrows.2 i).mp iw
      obtain_dep ⟨v,tag,_,_,cone,_⟩ := cones i r Q G B ir iq ig ib
      obtain_dep ⟨t,f,x,tf,xy⟩ := cone.cover y yB
      obtain_dep ⟨j,tj⟩ := (dd t).mp ((cone.domain t).mpr ⟨f,tf⟩)
      exact ⟨t,j,x,tj,((read t j tj).1 x y).mpr ⟨i,r,f,v,ir,tag,tf,xy⟩⟩
    · rintro ⟨t,j,x,tj,xy⟩
      obtain_dep ⟨i,r,f,v,ir,tag,tf,xf⟩ := ((read t j tj).1 x y).mp xy
      have iw := (cd i).mpr ⟨r,ir⟩
      obtain_dep ⟨Q,iq⟩ := (h.models.2 i).mp iw
      obtain_dep ⟨G,ig⟩ := (h.arrows.2 i).mp iw
      obtain_dep ⟨B,ib⟩ := (new.models.2 i).mp iw
      obtain_dep ⟨w,tag',_,_,cone,_⟩ := cones i r Q G B ir iq ig ib
      have e := rt_tuple_inj_l tag tag'
      subst w
      obtain_dep ⟨c,Y,R,tc,sm⟩ := (h.diagram i Q G iq ig).model_l Z ((dd t).mpr ⟨j,tj⟩)
      exact (new.union y).mpr ⟨i,iw,B,ib,
        (cone.elementary t f c Y R tf tc sm).1.1.output_mem_of_pairMember xf⟩
  have comp t s g j k X Y (tj : Rd_entry_d t j D) (sk : Rd_entry_d s k D) (ts : Rd_entry_d t s T)
      (tg : It_map_d L t s g) (gf : M.IsSetFunctionFromTo I g X Y) (jf : M.IsSetFunctionFromTo I j X X')
      (kf : M.IsSetFunctionFromTo I k Y X') : It_comp_d g k j := by
    have fwd x z (xz : Rd_entry_d x z j) : ∃ y, Rd_entry_d x y g ∧ Rd_entry_d y z k := by
      obtain_dep ⟨i,r,u,v,ir,tag,tu,xu⟩ := ((read t j tj).1 x z).mp xz
      have iw := (cd i).mpr ⟨r,ir⟩
      obtain_dep ⟨Q,iq⟩ := (h.models.2 i).mp iw
      obtain_dep ⟨G,ig⟩ := (h.arrows.2 i).mp iw
      obtain_dep ⟨B,ib⟩ := (new.models.2 i).mp iw
      obtain_dep ⟨w,tag',_,_,cone,_⟩ := cones i r Q G B ir iq ig ib
      have eq := rt_tuple_inj_l tag tag'
      subst w
      have d := h.diagram i Q G iq ig
      obtain_dep ⟨f,tf⟩ := d.map_l Z ts
      obtain_dep ⟨b,sb⟩ := (cone.domain s).mp ((dd s).mpr ⟨k,sk⟩)
      obtain_dep ⟨y,xy,yz⟩ := ((cone.toIt_embedding_d.comp_l Z d (fun _ hx => hx) tf tu sb).2 x z).mp xu
      obtain_dep ⟨g',tg',agree⟩ := h.common i i Q G Q G iq ig iq ig t s f f tf tf
      obtain_dep ⟨p,hp,pg⟩ := tg
      obtain_dep ⟨q,hq,qg⟩ := tg'
      have gg := lf.2 p g' g (kpair_unique_l M Z.1 hq hp ▸ qg) pg
      obtain_dep ⟨c,A,R,tc,mc⟩ := d.model_l Z ((d.order.bound t s ts).1)
      exact ⟨y,gg ▸ ((agree c A R c A R tc tc mc mc).1 x y).mp xy |>.2,
        ((read s k sk).1 y z).mpr ⟨i,r,b,v,ir,tag,sb,yz⟩⟩
    refine ⟨(read t j tj).2,fun x z => ⟨fwd x z,?_⟩⟩
    rintro ⟨y,xy,yz⟩
    obtain_dep ⟨b,_,xb⟩ := jf.2.2 x (gf.input_mem_of_pairMember xy)
    obtain_dep ⟨a,xa,ab⟩ := fwd x b xb
    have e := gf.1.2 x a y xa xy
    exact kf.1.2 y b z (e ▸ ab) yz ▸ xb
  refine_pack ⟨β,a',F',N',J',X',new,βlim,small',last,sup,βstrict,params,cones,?_,comp,cover⟩
  intro t j tj δ a F N J X old tδ ta stage
  have ht := (dd t).mpr ⟨j,tj⟩
  let A := {i : M.Domain // M.mem i ω}
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  let o₀ : A := ⟨o,ow⟩
  obtain_dep ⟨Q,iq⟩ := Classical.axiomOfChoice (fun i : A => (h.models.2 i.val).mp i.property)
  obtain_dep ⟨G,ig⟩ := Classical.axiomOfChoice (fun i : A => (h.arrows.2 i.val).mp i.property)
  obtain_dep ⟨r,ir⟩ := Classical.axiomOfChoice (fun i : A => (cd i.val).mp i.property)
  obtain_dep ⟨B,ib⟩ := Classical.axiomOfChoice (fun i : A => (new.models.2 i.val).mp i.property)
  obtain_dep ⟨v,cv⟩ := Classical.axiomOfChoice (fun i : A => cones i.val (r i) (Q i) (G i) (B i) (ir i) (iq i) (ig i) (ib i))
  obtain_dep ⟨f,hf⟩ := Classical.axiomOfChoice (fun i : A => ((cv i).2.2.2.1.domain t).mp ht)
  have stageInfo (i : A) : ∃ u : Fin 3 → M.Domain, Rd_entry_d i.val (u 1) N ∧
      Rd_entry_d t (u 0) (Q i) ∧ Smem_d I (u 0) (u 1) (u 2) := by
    obtain_dep ⟨c,Y,R,iy,tc,src⟩ := stage i.val (Q i) (iq i)
    exact ⟨fun k => [c,Y,R].get k,iy,tc,src⟩
  obtain_dep ⟨u,hu⟩ := Classical.axiomOfChoice stageInfo
  have em (i : A) := (cv i).2.2.2.1.elementary t (f i) (u i 0) (u i 1) (u i 2) (hf i) (hu i).2.1 (hu i).2.2.1
  have tr (i : A) : M.TransitiveSet (B i) := fun x hx y yx => by
    obtain_dep ⟨U,iU⟩ := (new.ideals.2 i.val).mp i.property
    obtain_dep ⟨_,_,_,work,_⟩ := new.theory i.val (B i) U (ib i) iU
    exact work.transitive x hx y yx
  have compare (i l : A) (il : M.mem i.val l.val) := h.compare_l CM hw ne lin il (iq i) (ig i) (iq l) (ig l)
    (cv i).2.2.2.1 (cv l).2.2.2.1 (cv i).2.2.1 (cv l).2.2.1 (tr i) (tr l)
  have same (i l : A) (il : M.mem i.val l.val) {x y : M.Domain} (xy : Rd_entry_d x y (f i)) : Rd_entry_d x y (f l) :=
    (compare i l il).2.2 t (f i) (f l) x y (hf i) (hf l) xy
  have vals x y : Rd_entry_d x y j ↔ ∃ i : A, Rd_entry_d x y (f i) := by
    refine ((read t j tj).1 x y).trans ⟨?_,?_⟩
    · rintro ⟨i,s,g,w,is,tag,tg,xy⟩
      let k : A := ⟨i,(cd i).mpr ⟨s,is⟩⟩
      have eq := cf.2 i s (r k) is (ir k)
      have vec := rt_tuple_inj_l (eq ▸ tag) (cv k).1
      have gf := (cv k).2.2.2.1.function.2 t g (f k) (vec ▸ tg) (hf k)
      exact ⟨k,gf ▸ xy⟩
    · rintro ⟨i,xy⟩
      exact_pack ⟨i.val,r i,f i,v i,ir i,(cv i).1,hf i,xy⟩
  have together (i l : A) {x y a b : M.Domain} (xy : Rd_entry_d x y (f i)) (ab : Rd_entry_d a b (f l)) :
      ∃ k : A, Rd_entry_d x y (f k) ∧ Rd_entry_d a b (f k) := by
    rcases (hw.isOrdinal K).wellOrder.linear.compare i.val i.property l.val l.property with eq | lt | gt
    · have e : i = l := Subtype.ext (Z.1.eq_of_same_members i.val l.val eq)
      exact ⟨l,e ▸ xy,ab⟩
    · exact ⟨l,same i l lt xy,ab⟩
    · exact ⟨i,xy,same l i gt ab⟩
  have funj : M.IsSetFunction I j := ⟨(read t j tj).2,fun x y b xy xb => by
    obtain_dep ⟨i,h⟩ := (vals x y).mp xy
    obtain_dep ⟨l,k⟩ := (vals x b).mp xb
    obtain_dep ⟨s,h',k'⟩ := together i l h k
    exact (em s).1.1.1.2 x y b h' k'⟩
  have domain x : M.mem x X ↔ ∃ y, Rd_entry_d x y j := by
    constructor
    · intro xx
      obtain_dep ⟨i,iw,Y,iy,xy⟩ := (old.union x).mp xx
      let k : A := ⟨i,iw⟩
      have e := old.models.1.2 i Y (u k 1) iy (hu k).1
      obtain_dep ⟨y,_,edge⟩ := (em k).1.1.2.2 x (e ▸ xy)
      exact ⟨y,(vals x y).mpr ⟨k,edge⟩⟩
    · rintro ⟨y,xy⟩
      obtain_dep ⟨i,edge⟩ := (vals x y).mp xy
      exact (old.union x).mpr ⟨i.val,i.property,u i 1,(hu i).1,(em i).1.1.input_mem_of_pairMember edge⟩
  have fn : M.IsSetFunctionFromTo I j X X' := ⟨funj,domain,fun x hx => by
    obtain_dep ⟨y,xy⟩ := (domain x).mp hx
    obtain_dep ⟨i,edge⟩ := (vals x y).mp xy
    exact ⟨y,(new.union y).mpr ⟨i.val,i.property,B i,ib i,(em i).1.1.output_mem_of_pairMember edge⟩,xy⟩⟩
  have inj : M.IsSetInjectionFromTo I j X X' := ⟨fn,fun x y z xz yz => by
    obtain_dep ⟨i,h⟩ := (vals x z).mp xz
    obtain_dep ⟨l,k⟩ := (vals y z).mp yz
    obtain_dep ⟨s,h',k'⟩ := together i l h k
    exact (em s).1.2 x y z h' k'⟩
  have heights (i : A) := h.height_l CM hw ne lin hh dom (iq i) (ig i) (cv i).2.2.2.1 (cv i).2.2.1 (tr i)
  have crit (i : A) : Rd_entry_d δ β (f i) ∧ ∀ x, M.mem x δ → Rd_entry_d x x (f i) := by
    obtain_dep ⟨b,_,rb,move,fix⟩ := heights i
    have eβ := Z.1.eq_of_same_members b β fun x => (rb x).trans (sup x).symm
    exact ⟨eβ ▸ move t δ (f i) tδ (hf i),fun x => fix t δ (f i) x tδ (hf i)⟩
  have param (i : A) := (cv i).2.2.2.2 t a (f i) ta (hf i)
  have transport i U V (iU : Rd_entry_d i U J) (iV : Rd_entry_d i V J') :
      Rd_entry_d U V j ∧
      ∀ p, Rd_entry_d i p E → ∀ (v w : Fin 19 → M.Domain),
        Cl_limit_record_d ω z δ a p v → Cl_limit_record_d ω z β a' p w →
        ∀ s, M.mem s δ → Co_history_stage_same_d s (v 3) (w 3) (v 4) (w 4) (v 5) (w 5) := by
    let n : A := ⟨i,(old.ideals.2 i).mpr ⟨U,iU⟩⟩
    obtain_dep ⟨l,s,lw⟩ := hw.1.2 i n.property
    let m : A := ⟨l,lw⟩
    obtain ⟨U₀,lU⟩ := (old.ideals.2 l).mp lw
    have pair := compare n m s.predecessor_mem
    obtain_dep ⟨_,B₀,_,edge,_,_,_,p,_,P,w,ip,_,_,_,rec,_,wB,_,v₀,_,_,early₀,keep⟩ := old.limit_link_l CM wf hw zero ef
      s.predecessor_mem (hu n).1 iU (hu m).1 lU (tr m) (cv m).2.2.1 (fun c R src => by
        have eq := (smem_unique_l I Z.1 (hu m).2.2 src).1
        exact eq ▸ em m) (em n).1.1 (fun _ _ => same n m s.predecessor_mem)
      (pair.2.1 t (u n 0) (u n 1) (u n 2) (f m) (hu n).2.1 (hu n).2.2.1 (hf m)) (crit m).1 (param m) (crit m).2
    obtain_dep ⟨q,_,_,v,jp,_,_,record,_,vV⟩ := new.row i (B n) V (ib n) iV
    have eq := ef.2 i q p jp ip
    subst q
    obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,eq⟩ := cl_limit_record_eq_l Z wf hw zero P root rec record
    refine ⟨(vals U V).mpr ⟨n,(wB.symm.trans (eq.trans vV)) ▸ edge⟩,?_⟩
    intro p' ip' v' w' early late s' sd
    have sameRoot := ef.2 i p' p ip' ip
    subst p'
    obtain_dep ⟨_,_,q₀,g₀,h₀,_⟩ := cl_limit_record_eq_l Z wf hw zero P root early early₀
    obtain_dep ⟨_,_,q₁,g₁,h₁,_⟩ := cl_limit_record_eq_l Z wf hw zero P root late rec
    rw [q₀,g₀,h₀,q₁,g₁,h₁]
    exact keep s' sd
  have kept : Cl_archive_prefix_d ω z δ a β a' E := by
    intro i p iw
    obtain_dep ⟨U,iu⟩ := (old.ideals.2 i).mp iw
    obtain_dep ⟨V,iv⟩ := (new.ideals.2 i).mp iw
    exact (transport i U V iu iv).2 p
  refine_pack ⟨inj,(vals δ β).mpr ⟨o₀,(crit o₀).1⟩,(vals a a').mpr ⟨o₀,param o₀⟩,
    fun x xd => (vals x x).mpr ⟨o₀,(crit o₀).2 x xd⟩,fun i U V iu iv => (transport i U V iu iv).1,kept,?_⟩
  intro i Y W iy iw
  let k : A := ⟨i,(old.models.2 i).mpr ⟨Y,iy⟩⟩
  have eqY := old.models.1.2 i (u k 1) Y (hu k).1 iy
  have eqW := new.models.1.2 i (B k) W (ib k) iw
  obtain_dep ⟨l,s,lw⟩ := hw.1.2 i k.property
  let m : A := ⟨l,lw⟩
  have image := (compare k m s.predecessor_mem).2.1 t (u k 0) (u k 1) (u k 2) (f m)
    (hu k).2.1 (hu k).2.2.1 (hf m)
  have restriction x y : Rd_entry_d x y (f k) ↔ M.mem x (u k 1) ∧ Rd_entry_d x y j := by
    refine ⟨fun edge => ⟨(em k).1.1.input_mem_of_pairMember edge,(vals x y).mpr ⟨k,edge⟩⟩,?_⟩
    rintro ⟨xx,xy⟩
    obtain_dep ⟨b,_,xb⟩ := (em k).1.1.2.2 x xx
    exact funj.2 x b y ((vals x b).mpr ⟨k,xb⟩) xy ▸ xb
  exact_pack ⟨(vals Y W).mpr ⟨m,eqY ▸ eqW ▸ image⟩,Q k,G k,r k,f k,u k 0,u k 2,v k,iq k,ig k,ir k,(cv k).1,
    hf k,(hu k).2.1,eqY ▸ (hu k).2.2, (cv k).2.1.trans eqW,eqW ▸ (cv k).2.2.1,
    eqY ▸ eqW ▸ em k,eqY ▸ restriction⟩

end YesMetaZFC.SetTheory.Pmax
