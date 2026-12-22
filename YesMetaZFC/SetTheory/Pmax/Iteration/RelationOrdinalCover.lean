import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 原始超幂的常值容器及序数共尾性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 在 KP 中，任一集合的全部序数成员存在一个实际的严格序数界。 -/
private theoremₛ il_ord_bound_l (kp : M.Models KP) (B : M.Domain) :
    ∃ η, M.IsOrdinal η ∧ ∀ x, M.mem x B → M.IsOrdinal x → M.mem x η := by
  obtainₛ A, elements := ⟪x ∈ B | Ord(x)⟫ via₀ kp
  obtainₛ β, un := ⟪⋃A⟫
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
theoremₛ Il_rel_ultra_d.constant_container_l {ω H E t A₀ U c X R κ a F p B T j y}
    (src : Smdl_d I c X R) (k : M.mem κ X)
    (h : Il_rel_ultra_d I ω c X R κ H E t A₀ U a F p B T j)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (hy : M.mem y B) :
    ∃ A A', Rd_entry_d A A' j ∧ Rd_entry_d y A' T := by
  obtain_dep ⟨ft,_,_,_,ultra,_,family,model,map,rows⟩ := h
  obtain_dep ⟨g,gy⟩ := (model.map.range y).mp hy
  chaseₛ [model.map.projection] as gF : M.mem g F
  have rep := (rc_family_native_l I src.2.1 kp.1 ⟨κ,k⟩ ft).mp family
  obtain_dep ⟨fg,A,f,ff,values⟩ := (rep g).mp gF
  chaseₛ [map.1, A.property] at A.val as ⟨A',_,AA⟩
  obtain_dep ⟨_,r,_,hr,rA⟩ := (rows A.val A').mp AA
  refine ⟨A.val,A',AA,(model.relation g r y A' gy rA).mpr ⟨E,ultra.base.top,?_⟩⟩
  intro s hs
  chaseₛ [ft] at s as ⟨x,xX,sx⟩
  chaseₛ [fg] at s as ⟨v,vX,sv⟩
  have fv := (values s ⟨x,xX⟩ ⟨v,vX⟩ sx).mp sv
  exact_pack ⟨v,vX,A.val,A.property,sv,hr s hs,(ff.bound_l fv).2⟩

/-- 原后继的实际换码保留每个商元素的常值容器。 -/
theoremₛ Il_succ_d.constant_container_l {ω c X R κ J H a B T j y}
    (h : Il_succ_d I ω c X R κ J H a B T j) (hw : M.IsOmega ω)
    (src) (dst : Smdl_d I a B T) (k)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP) (hy) :
    ∃ A A', Rd_entry_d A A' j ∧ Rd_entry_d y A' T := by
  obtain_dep ⟨q,E,t,A,U,b,F,p,C,S,g,ν,_,power,_,bij,rec,comp⟩ := h
  have md := power.2.2.2.2.2.2.2.1.code
  have mp := power.2.2.2.2.2.2.2.2.1
  obtain_dep ⟨x,hx,xy⟩ := bij.2 y hy
  obtain_dep ⟨D,D',dd,xd⟩ := power.constant_container_l Z src k kp hx
  chaseₛ [bij] at D' as ⟨Y,_,mv⟩
  balance [comp.2, Iff.mp, rec.relation_l]

/-- 常值序数在真实后继的全部内部序数中严格共尾，包括尚未判定良基的后继。 -/
theoremₛ Il_rel_ultra_d.ordinal_cofinal_l {ω H E t A₀ U c X R κ a F p B T j y}
    (src dst k h hw) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (hy) (oy : (smdl_structure_l I (R := T) dst.2.1).IsOrdinal ⟨y,hy⟩) :
    ∃ η : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ η',
      (smdl_structure_l I (R := R) src.2.1).IsOrdinal η ∧ Rd_entry_d η.val η' j ∧ Rd_entry_d y η' T := by
  let A := smdl_structure_l I (R := R) src.2.1
  let C := smdl_structure_l I (R := T) dst.2.1
  obtain_dep ⟨D,D',dd,yd⟩ := h.constant_container_l Z src k kp hy
  obtain_dep ⟨_,_,_,_,_,_,_,_,map,_⟩ := h
  let d : A.Domain := ⟨D,by chaseₛ⟩
  let d' : C.Domain := ⟨D',by chaseₛ⟩
  obtain_dep ⟨η,oη,bound⟩ := il_ord_bound_l kp d
  chaseₛ [map.1, η.property] at η.val as ⟨η',hη',edge⟩
  let u : C.Domain := ⟨η',hη'⟩
  let ρ := envₛ[d, η]
  let σ := envₛ[d', u]
  let φ := il_ord_bound_m (.bound (0 : Fin 2)) (.bound 1)
  haveₛ kpC := map.native_models_l via []
  have old : Formula.satisfies ρ φ := (il_ord_bound_sat_l kp ρ ..).mpr ⟨oη,bound⟩
  have tr : Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by transferₛ via map
  have new := (il_ord_bound_sat_l kpC σ ..).mp (tr.mp old)
  exact ⟨η,η',oη,edge,new.2 ⟨y,hy⟩ yd oy⟩

/-- 同一个原生序数谓词沿初等箭头双向运输。 -/
theoremₛ il_ord_arrow_l {ω c X R a Y T j x y} (hw src) (dst : Smdl_d I a Y T) (map : Smap_d I ω c a X Y j)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (xy : Rd_entry_d x y j) :
    (smdl_structure_l I (R := R) src.2.1).IsOrdinal ⟨x,map.1.1.input_mem_of_pairMember xy⟩ ↔
      (smdl_structure_l I (R := T) dst.2.1).IsOrdinal ⟨y,map.1.1.output_mem_of_pairMember xy⟩ := by
  let L := smdl_structure_l I (R := R) src.2.1
  let K := smdl_structure_l I (R := T) dst.2.1
  let p : L.Domain := ⟨x,by chaseₛ [map.1.1]⟩
  let q : K.Domain := ⟨y,by chaseₛ [map.1.1]⟩
  transferₛ via map

/-- 指定换码后的实际箭头仍在目标的所有内部序数上严格共尾。 -/
theoremₛ Il_succ_d.ordinal_cofinal_l {ω c X R κ J H a B T j y}
    (h hw src dst k)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (hy oy) :
    ∃ η : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ η',
      (smdl_structure_l I (R := R) src.2.1).IsOrdinal η ∧ Rd_entry_d η.val η' j ∧ Rd_entry_d y η' T := by
  obtain_dep ⟨q,E,t,A,U,b,F,p,C,S,g,ν,_,power,_,bij,rec,comp⟩ := h
  have md := power.2.2.2.2.2.2.2.1.code
  have mp := power.2.2.2.2.2.2.2.2.1
  haveₛ kpC := mp.native_models_l via []
  obtain_dep ⟨x,hx,xy⟩ := bij.2 y hy
  have ox := (il_ord_arrow_l Z hw md dst rec kpC xy).mpr oy
  obtain_dep ⟨η,η₀,oη,edge,lt⟩ := power.ordinal_cofinal_l Z src md k hw kp hx ox
  chaseₛ [bij] at η₀ as ⟨η',_,mv⟩
  balance [comp.2, Iff.mp, rec.relation_l]

end YesMetaZFC.SetTheory.Pmax
