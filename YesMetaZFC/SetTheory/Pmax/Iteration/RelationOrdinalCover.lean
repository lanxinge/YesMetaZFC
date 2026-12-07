import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 原始超幂的常值容器及序数共尾性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 在 KP 中，任一集合的全部序数成员存在一个实际的严格序数界。 -/
private theorem il_ord_bound_l (kp : M.Models KP) (B : M.Domain) :
    ∃ η, M.IsOrdinal η ∧ ∀ x, M.mem x B → M.IsOrdinal x → M.mem x η := by
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => B⟩
  let φ : Delta0UnarySchema 0 := {code := closedₛ KP.ord0_m .newest,delta0 := deltaₛ KP.ord0_delta_l _}
  obtain_dep ⟨A,sep⟩ := KP.separation_exists_d kp φ ρ B
  have elements x : M.mem x A ↔ M.mem x B ∧ M.IsOrdinal x :=
    (sep x).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l kp (ρ.push x) .newest)
  obtain ⟨β,un⟩ := KP.exists_union kp A
  have ob := Structure.IsOrdinal.of_union kp un (fun x hx => ((elements x).mp hx).2)
  obtain_dep ⟨η,oη,s⟩ := KP.ordinal_successor_l kp ob
  exact ⟨η,oη,fun x xB ox => ordinal_down_l kp ox oη
    (fun y hy => (un y).mpr ⟨x,(elements x).mpr ⟨xB,ox⟩,hy⟩) s.predecessor_mem⟩

section
variable (kp : M.Models KP)
private set_predicate Il_ord_bound_d / il_ord_bound_m (B η) in M using kp :=
  ⟪KP.ord0_sat_l(η) ∧ ∀ x ∈ B, KP.ord0_sat_l(x) → x ∈ η⟫
end

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 每个实际商元素都属于一个源集合的常值像。沿同一代表读取其源内值域界，点态关系在全部坐标成立。 -/
theorem Il_rel_ultra_d.constant_container_l {ω H E t A₀ U c X R κ a F p B T j y : M.Domain}
    (src : Smdl_d I c X R) (k : M.mem κ X)
    (h : Il_rel_ultra_d I ω c X R κ H E t A₀ U a F p B T j)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (hy : M.mem y B) :
    ∃ A A', Rd_entry_d A A' j ∧ Rd_entry_d y A' T := by
  obtain_dep ⟨ft,_,_,_,ultra,_,family,model,map,rows⟩ := h
  obtain_dep ⟨g,gy⟩ := (model.map.range y).mp hy
  have gF := model.map.projection.input_mem_of_pairMember gy
  have rep := (rc_family_native_l I src.2.1 kp.1 ⟨κ,k⟩ ft).mp family
  obtain_dep ⟨fg,A,f,ff,values⟩ := (rep g).mp gF
  obtain_dep ⟨A',_,AA⟩ := map.1.1.2.2 A.val A.property
  obtain_dep ⟨_,r,_,hr,rA⟩ := (rows A.val A').mp AA
  refine ⟨A.val,A',AA,(model.relation g r y A' gy rA).mpr ⟨E,ultra.base.top,?_⟩⟩
  intro s hs
  obtain_dep ⟨x,xX,sx⟩ := ft.2.1 s hs
  obtain_dep ⟨v,vX,sv⟩ := fg.2.1 s hs
  have fv := (values s ⟨x,xX⟩ ⟨v,vX⟩ sx).mp sv
  exact_pack ⟨v,vX,A.val,A.property,sv,hr s hs,(ff.bound_l fv).2⟩

/-- 原后继的实际换码保留每个商元素的常值容器。 -/
theorem Il_succ_d.constant_container_l {ω c X R κ J H a B T j y : M.Domain}
    (h : Il_succ_d I ω c X R κ J H a B T j) (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (dst : Smdl_d I a B T) (k : M.mem κ X)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP) (hy : M.mem y B) :
    ∃ A A', Rd_entry_d A A' j ∧ Rd_entry_d y A' T := by
  obtain_dep ⟨q,E,t,A,U,b,F,p,C,S,g,ν,_,power,_,bij,rec,comp⟩ := h
  have md := power.2.2.2.2.2.2.2.1.code
  have mp := power.2.2.2.2.2.2.2.2.1
  obtain_dep ⟨x,hx,xy⟩ := bij.2 y hy
  obtain_dep ⟨D,D',dd,xd⟩ := power.constant_container_l Z src k kp hx
  obtain_dep ⟨Y,_,mv⟩ := bij.1.1.2.2 D' (mp.1.1.output_mem_of_pairMember dd)
  exact ⟨D,Y,(comp.2 _ _).mpr ⟨D',dd,mv⟩,(rec.relation_l I Z hw md dst xy mv).mp xd⟩

/-- 常值序数在真实后继的全部内部序数中严格共尾，包括尚未判定良基的后继。 -/
theorem Il_rel_ultra_d.ordinal_cofinal_l {ω H E t A₀ U c X R κ a F p B T j y : M.Domain}
    (src : Smdl_d I c X R) (dst : Smdl_d I a B T) (k : M.mem κ X)
    (h : Il_rel_ultra_d I ω c X R κ H E t A₀ U a F p B T j)
    (hw : M.IsOmega ω) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (hy : M.mem y B) (oy : (smdl_structure_l I (R := T) dst.2.1).IsOrdinal ⟨y,hy⟩) :
    ∃ η : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ η',
      (smdl_structure_l I (R := R) src.2.1).IsOrdinal η ∧ Rd_entry_d η.val η' j ∧ Rd_entry_d y η' T := by
  let A := smdl_structure_l I (R := R) src.2.1
  let C := smdl_structure_l I (R := T) dst.2.1
  obtain_dep ⟨D,D',dd,yd⟩ := h.constant_container_l Z src k kp hy
  obtain_dep ⟨_,_,_,_,_,_,_,_,map,_⟩ := h
  let d : A.Domain := ⟨D,map.1.1.input_mem_of_pairMember dd⟩
  let d' : C.Domain := ⟨D',map.1.1.output_mem_of_pairMember dd⟩
  obtain_dep ⟨η,oη,bound⟩ := il_ord_bound_l kp d
  obtain_dep ⟨η',hη',edge⟩ := map.1.1.2.2 η.val η.property
  let u : C.Domain := ⟨η',hη'⟩
  let ρ : Env A 2 := ⟨Fin.cases d (fun _ => η),fun _ => d⟩
  let σ : Env C 2 := ⟨Fin.cases d' (fun _ => u),fun _ => d'⟩
  let φ := il_ord_bound_m (.bound (0 : Fin 2)) (.bound 1)
  have kpC := map.native_models_l Z hw src dst kp
  have old : Formula.satisfies ρ φ := (il_ord_bound_sat_l kp ρ ..).mpr ⟨oη,bound⟩
  have tr := smap_source_l I Z hw src dst map φ (il_ord_bound_m_freeClosed _ _ rfl rfl)
    ρ σ (Fin.cases dd (Fin.cases edge (fun i => Fin.elim0 i)))
  have new := (il_ord_bound_sat_l kpC σ ..).mp (tr.mp old)
  exact ⟨η,η',oη,edge,new.2 ⟨y,hy⟩ yd oy⟩

/-- 同一个原生序数谓词沿初等箭头双向运输。 -/
theorem il_ord_arrow_l {ω c X R a Y T j x y : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (dst : Smdl_d I a Y T) (map : Smap_d I ω c a X Y j)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (xy : Rd_entry_d x y j) :
    (smdl_structure_l I (R := R) src.2.1).IsOrdinal ⟨x,map.1.1.input_mem_of_pairMember xy⟩ ↔
      (smdl_structure_l I (R := T) dst.2.1).IsOrdinal ⟨y,map.1.1.output_mem_of_pairMember xy⟩ := by
  let L := smdl_structure_l I (R := R) src.2.1
  let K := smdl_structure_l I (R := T) dst.2.1
  let p : L.Domain := ⟨x,map.1.1.input_mem_of_pairMember xy⟩
  let q : K.Domain := ⟨y,map.1.1.output_mem_of_pairMember xy⟩
  let ρ : Env L 1 := ⟨fun _ => p,fun _ => p⟩
  let σ : Env K 1 := ⟨fun _ => q,fun _ => q⟩
  let φ := KP.ord0_m (.newest : Term 1)
  exact (KP.ord0_sat_l kp ρ .newest).symm.trans ((smap_source_l I Z hw src dst map
    φ (KP.ord0_m_freeClosed _ rfl) ρ σ (fun _ => xy)).trans
    (KP.ord0_sat_l (map.native_models_l Z hw src dst kp) σ .newest))

/-- 指定换码后的实际箭头仍在目标的所有内部序数上严格共尾。 -/
theorem Il_succ_d.ordinal_cofinal_l {ω c X R κ J H a B T j y : M.Domain}
    (h : Il_succ_d I ω c X R κ J H a B T j) (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (dst : Smdl_d I a B T) (k : M.mem κ X)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (hy : M.mem y B) (oy : (smdl_structure_l I (R := T) dst.2.1).IsOrdinal ⟨y,hy⟩) :
    ∃ η : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ η',
      (smdl_structure_l I (R := R) src.2.1).IsOrdinal η ∧ Rd_entry_d η.val η' j ∧ Rd_entry_d y η' T := by
  obtain_dep ⟨q,E,t,A,U,b,F,p,C,S,g,ν,_,power,_,bij,rec,comp⟩ := h
  have md := power.2.2.2.2.2.2.2.1.code
  have mp := power.2.2.2.2.2.2.2.2.1
  have kpC := mp.native_models_l Z hw src md kp
  obtain_dep ⟨x,hx,xy⟩ := bij.2 y hy
  have ox := (il_ord_arrow_l Z hw md dst rec kpC xy).mpr oy
  obtain_dep ⟨η,η₀,oη,edge,lt⟩ := power.ordinal_cofinal_l Z src md k hw kp hx ox
  obtain_dep ⟨η',_,mv⟩ := bij.1.1.2.2 η₀ (mp.1.1.output_mem_of_pairMember edge)
  exact ⟨η,η',oη,(comp.2 _ _).mpr ⟨η₀,edge,mv⟩,(rec.relation_l I Z hw md dst xy mv).mp lt⟩

end YesMetaZFC.SetTheory.Pmax
