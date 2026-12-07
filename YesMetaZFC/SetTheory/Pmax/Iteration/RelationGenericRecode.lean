import YesMetaZFC.SetTheory.Pmax.Iteration.RelationRecode

/-! # 同一实际小泛型沿原关系同构的换码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 沿源结构的实际双射收集同一个小泛型。任意目标稠密集都由原模型中的对象码回拉。 -/
theorem il_ideal_generic_iso_l {ω c X R d Y S π κ ζ J J' H : M.Domain}
    (hw : M.IsOmega ω) (mx : Smdl_d I c X R) (my : Smdl_d I d Y S)
    (map : Smap_d I ω c d X Y π) (bij : M.IsSetBijectionFromTo I π X Y)
    (k : Rd_entry_d κ ζ π) (jj : Rd_entry_d J J' π) (ext : Rf_ext_d I Y S)
    (hX : M.MemberSubset H X) :
    let L := smdl_structure_l I (R := R) mx.2.1
    let K := smdl_structure_l I (R := S) my.2.1
    ∀ q s : L.Domain,
      Id_pos_carrier_d (M := L) ⟨κ,bij.1.1.input_mem_of_pairMember k⟩ ⟨J,bij.1.1.input_mem_of_pairMember jj⟩ q →
      (∀ x y, Entry_d L x y s ↔ L.mem x q ∧ L.mem y q ∧ L.MemberSubset x y) →
      Generic_d L q s q (fun x => M.mem x.val H) →
      ∃ H', M.MemberSubset H' Y ∧ (∀ y, M.mem y H' ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y π) ∧
        (∀ x y, Rd_entry_d x y π → (M.mem x H ↔ M.mem y H')) ∧
        ∀ q' s' : K.Domain,
          Id_pos_carrier_d (M := K) ⟨ζ,bij.1.1.output_mem_of_pairMember k⟩ ⟨J',bij.1.1.output_mem_of_pairMember jj⟩ q' →
          (∀ x y, Entry_d K x y s' ↔ K.mem x q' ∧ K.mem y q' ∧ K.MemberSubset x y) →
          Generic_d K q' s' q' (fun y => M.mem y.val H') := by
  dsimp only
  intro q s pos order G
  let L := smdl_structure_l I (R := R) mx.2.1
  let K := smdl_structure_l I (R := S) my.2.1
  let ρ : Env M 2 := ⟨Fin.cases H (fun _ => π),fun _ => H⟩
  let φ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))}
  obtain_dep ⟨H',sep⟩ := ZF.separation_exists_d Z φ ρ Y
  have pred y : φ.denote ρ y ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y π := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have values y : M.mem y H' ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y π :=
    ((sep y).trans (and_congr_right fun _ => pred y)).trans
    ⟨And.right,fun ⟨x,hx,xy⟩ => ⟨bij.1.1.output_mem_of_pairMember xy,x,hx,xy⟩⟩
  have paired x y (xy : Rd_entry_d x y π) : M.mem x H ↔ M.mem y H' :=
    ⟨fun h => (values y).mpr ⟨x,h,xy⟩,fun h => by
      obtain_dep ⟨a,ha,ay⟩ := (values y).mp h
      exact bij.1.2 a x y ay xy ▸ ha⟩
  refine ⟨H',fun _ h => ((sep _).mp h).1,values,paired,?_⟩
  intro q' s' pos' order'
  have mem {a b : L.Domain} {x y : K.Domain} (ax : Rd_entry_d a.val x.val π) (by₀ : Rd_entry_d b.val y.val π) :
      L.mem a b ↔ K.mem x y := map.relation_l I Z hw mx my ax by₀
  have sub {a b : L.Domain} {x y : K.Domain} (ax : Rd_entry_d a.val x.val π) (by₀ : Rd_entry_d b.val y.val π) :
      L.MemberSubset a b ↔ K.MemberSubset x y := by
    constructor
    · intro h z zx
      obtain_dep ⟨w,hw,wz⟩ := bij.2 z.val z.property
      exact (mem (a := ⟨w,hw⟩) wz by₀).mp (h ⟨w,hw⟩ ((mem (a := ⟨w,hw⟩) wz ax).mpr zx))
    · intro h w wa
      obtain_dep ⟨z,hz,wz⟩ := bij.1.1.2.2 w.val w.property
      exact (mem (x := ⟨z,hz⟩) wz by₀).mpr (h ⟨z,hz⟩ ((mem (x := ⟨z,hz⟩) wz ax).mp wa))
  have condition (a : L.Domain) (x : K.Domain) (ax : Rd_entry_d a.val x.val π) : L.mem a q ↔ K.mem x q' :=
    (pos a).trans ((and_congr (sub (a := a) (x := x)
      (b := ⟨κ,bij.1.1.input_mem_of_pairMember k⟩) (y := ⟨ζ,bij.1.1.output_mem_of_pairMember k⟩) ax k)
      (not_congr (mem (a := a) (x := x) (b := ⟨J,bij.1.1.input_mem_of_pairMember jj⟩)
        (y := ⟨J',bij.1.1.output_mem_of_pairMember jj⟩) ax jj))).trans (pos' x).symm)
  obtain_dep ⟨r,hr,qr⟩ := bij.1.1.2.2 q.val q.property
  have qeq : r = q'.val := ext r hr q'.val q'.property (fun y hy => by
    obtain_dep ⟨x,hx,xy⟩ := bij.2 y hy
    exact (mem (a := ⟨x,hx⟩) (x := ⟨y,hy⟩) (y := ⟨r,hr⟩) xy qr).symm.trans (condition ⟨x,hx⟩ ⟨y,hy⟩ xy))
  have qq : Rd_entry_d q.val q'.val π := qeq ▸ qr
  have edge {a b : L.Domain} {x y : K.Domain} (ax : Rd_entry_d a.val x.val π) (by₀ : Rd_entry_d b.val y.val π) :
      Entry_d L a b s ↔ Entry_d K x y s' :=
    (order a b).trans ((and_congr (condition a x ax) (and_congr (condition b y by₀) (sub ax by₀))).trans (order' x y).symm)
  have nz (a : L.Domain) (x : K.Domain) (ax : Rd_entry_d a.val x.val π) : a ≠ q ↔ x ≠ q' := by
    apply not_congr
    exact ⟨fun e => Subtype.ext (bij.1.1.1.2 q.val x.val q'.val (e ▸ ax) qq),
      fun e => Subtype.ext (bij.1.2 a.val q.val q'.val (e ▸ ax) qq)⟩
  have below {a b : L.Domain} {x y : K.Domain} (ax : Rd_entry_d a.val x.val π) (by₀ : Rd_entry_d b.val y.val π) :
      Below_d L q s q a b ↔ Below_d K q' s' q' x y := and_congr (condition a x ax) (and_congr (nz a x ax) (edge ax by₀))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain_dep ⟨a,ha,ax⟩ := (values x.val).mp hx
    let p : L.Domain := ⟨a,hX a ha⟩
    exact ⟨(condition p x ax).mp (G.proper p ha).1,(nz p x ax).mp (G.proper p ha).2⟩
  · obtain_dep ⟨a,ha⟩ := G.inhabited
    obtain_dep ⟨x,hx,ax⟩ := bij.1.1.2.2 a.val a.property
    exact ⟨⟨x,hx⟩,(paired a.val x ax).mp ha⟩
  · intro x y hx hy xy
    obtain_dep ⟨a,ha,ax⟩ := (values x.val).mp hx
    obtain_dep ⟨b,bX,by₀⟩ := bij.2 y.val y.property
    let p : L.Domain := ⟨a,hX a ha⟩
    let q₀ : L.Domain := ⟨b,bX⟩
    exact (paired b y.val by₀).mp (G.upward p q₀ ha ((condition q₀ y by₀).mpr hy)
      ((edge (a := p) (b := q₀) (x := x) (y := y) ax by₀).mpr xy))
  · intro x y hx hy
    obtain_dep ⟨a,ha,ax⟩ := (values x.val).mp hx
    obtain_dep ⟨b,hb,by₀⟩ := (values y.val).mp hy
    obtain_dep ⟨v,hv,va,vb⟩ := G.directed ⟨a,hX a ha⟩ ⟨b,hX b hb⟩ ha hb
    obtain_dep ⟨w,hW,vw⟩ := bij.1.1.2.2 v.val v.property
    let z : K.Domain := ⟨w,hW⟩
    exact ⟨z,(paired v.val w vw).mp hv,(edge (x := z) (y := x) vw ax).mp va,(edge (x := z) (y := y) vw by₀).mp vb⟩
  · intro x hx D' dense
    obtain_dep ⟨a,ha,ax⟩ := (values x.val).mp hx
    obtain_dep ⟨D,hd,dd⟩ := bij.2 D'.val D'.property
    let p : L.Domain := ⟨a,hX a ha⟩
    let E : L.Domain := ⟨D,hd⟩
    have dense₀ : Dense_d L q s q (fun z => L.mem z E) p := by
      intro z hz
      obtain_dep ⟨w,hw,zw⟩ := bij.1.1.2.2 z.val z.property
      let w₀ : K.Domain := ⟨w,hw⟩
      obtain_dep ⟨v,hv,vE⟩ := dense w₀ ((below (x := w₀) (y := x) zw ax).mp hz)
      obtain_dep ⟨u,hu,uv⟩ := bij.2 v.val v.property
      let u₀ : L.Domain := ⟨u,hu⟩
      exact ⟨u₀,(below (a := u₀) (x := v) (y := w₀) uv zw).mpr hv,
        (mem (a := u₀) (b := E) (x := v) (y := D') uv dd).mpr vE⟩
    obtain_dep ⟨v,hv,vE⟩ := G.meets p ha E dense₀
    obtain_dep ⟨w,hw,vw⟩ := bij.1.1.2.2 v.val v.property
    let w₀ : K.Domain := ⟨w,hw⟩
    exact ⟨w₀,(paired v.val w vw).mp hv,(mem (a := v) (b := E) (x := w₀) (y := D') vw dd).mp vE⟩

/-- 原正集滤子的坐标迹在两边使用同一个支撑。 -/
theorem il_trace_filter_iso_l {ω c X R d Y S π E D t u b H H' U V : M.Domain}
    (hw : M.IsOmega ω) (mx : Smdl_d I c X R) (my : Smdl_d I d Y S)
    (map : Smap_d I ω c d X Y π) (bij : M.IsSetBijectionFromTo I π X Y)
    (ft : M.IsSetFunctionFromTo I t E X) (fu : M.IsSetFunctionFromTo I u D Y)
    (cb : M.IsSetFunctionFromTo I b E D)
    (chart : ∀ s s' x x', Rd_entry_d s s' b → Rd_entry_d s x t → Rd_entry_d s' x' u → Rd_entry_d x x' π)
    (left : M.MemberSubset H X) (right : M.MemberSubset H' Y)
    (paired : ∀ x y, Rd_entry_d x y π → (M.mem x H ↔ M.mem y H'))
    (us : ∀ A, M.mem A U ↔ ∃ x, M.mem x H ∧ Rt_trace_d I E t R x A)
    (vs : ∀ B, M.mem B V ↔ ∃ x, M.mem x H' ∧ Rt_trace_d I D u S x B) : Il_filter_recode_d b U V := by
  have compare {x y A B} (xy : Rd_entry_d x y π) (trace : Rt_trace_d I E t R x A) (trace' : Rt_trace_d I D u S y B) :
      ∀ s s', Rd_entry_d s s' b → (M.mem s A ↔ M.mem s' B) := by
    intro s s' ss
    obtain_dep ⟨a,_,sa⟩ := ft.2.2 s (cb.input_mem_of_pairMember ss)
    obtain_dep ⟨a',_,sa'⟩ := fu.2.2 s' (cb.output_mem_of_pairMember ss)
    exact (trace.value_l I ft sa).trans ((map.relation_l I Z hw mx my (chart s s' a a' ss sa sa') xy).trans
      (trace'.value_l I fu sa').symm)
  constructor
  · intro A hA
    obtain_dep ⟨x,hx,trace⟩ := (us A).mp hA
    obtain_dep ⟨y,_,xy⟩ := bij.1.1.2.2 x (left x hx)
    obtain_dep ⟨B,trace'⟩ := rt_trace_exists_l I Z D u S y
    exact ⟨B,(vs B).mpr ⟨y,(paired x y xy).mp hx,trace'⟩,compare xy trace trace'⟩
  · intro B hB
    obtain_dep ⟨y,hy,trace'⟩ := (vs B).mp hB
    obtain_dep ⟨x,_,xy⟩ := bij.2 y (right y hy)
    obtain_dep ⟨A,trace⟩ := rt_trace_exists_l I Z E t R x
    exact ⟨A,(us A).mpr ⟨x,(paired x y xy).mpr hy,trace⟩,compare xy trace trace'⟩

end YesMetaZFC.SetTheory.Pmax
