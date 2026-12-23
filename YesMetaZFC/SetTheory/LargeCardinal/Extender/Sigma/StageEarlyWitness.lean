import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageTables
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Supremum

/-! # 上确界内整表输入的共同界判准
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r δ A n z t h H : M.Domain}
variable {F q p u w β E B J L Q s T U W G ρ τ ν θ δ' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 对角图的一个集合像，恰由逐点落入原集合的名字给出。 -/
theoremₛ Eu_action_d.member_l (dd : Rd_entry_d δ δ' j) (pa : Rd_entry_d p a J) :
    M.mem a δ' ↔ Ew_big_d ω d L F fun e => ∀ i, Ew_value_d d L p e i → M.mem i δ := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  have sep := uq.source.separates_l Z uq.measures oa lx old
  haveₛ⟨q,qd,cq⟩ := act.diagonal dd
  have node := (uq.raw.node _).mp (uq.collapse.function.bound_l qd).1
  rw [uq.raw.member_l Z uq.source.omega uq.measures sep uq.collapse pa qd,ew_cmp_iff_l]
  exact ⟨fun h => h.mono_l fun e fe ok i pi => ok _ _ pi (cq e fe),
    fun h => h.mono_l fun e fe ok i r pi qr => node.unique_l k fe (cq e fe) qr ▸ ok i pi⟩

variable (top : Ru_top_d k ω c X θ d n A ρ kind)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν)
include top keep img

/-- 末行输入的逐点判准。需要一个共同的源界 δ 低于投射，
不能只逐点要求界在投射以内。 -/
theoremₛ Eu_action_d.sup_input_l (dst : Rth_level_d k ω b Y β n E τ) (st : Rd_entry_d s t J) :
    Rg_input_d Y E ν t ↔ ∃ δ, M.mem δ ρ ∧
      Ew_big_d ω d L F (fun e => ∀ w, Ew_value_d d L s e w → Rg_input_d X A δ w) := by
  have uq := act.quot
  have hw := uq.source.omega
  have mul := uq.measures
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨u,ux⟩ := uq.source.model.1.2.1
  have ot := (top.height.nonempty_limit_l Z oa lx ux).1
  have node {r z} (rz : Rd_entry_d r z J) := (uq.raw.node _).mp (uq.collapse.function.bound_l rz).1
  constructor
  · rintro ⟨a,av,y,yy,T,_,hit,key⟩
    haveₛ⟨δ,dr,δ',dd,ad⟩ := (img _).mp av
    have ay := uq.collapse.transitive _ (act.elementary.inject.1.output_mem_of_pairMember dd) _ ad
    haveₛ⟨p,_,pa⟩ := uq.collapse.onto _ ay
    haveₛ⟨q,_,qy⟩ := uq.collapse.onto _ yy
    haveₛ⟨r,W,nr,rw,tab,truth⟩ := act.sup_table_l Z top keep img av pa qy
    obtain rfl := dst.single_l tab hit
    have triple := uq.triple_read_l Z st pa qy rw key
    have both := ((act.member_l Z dd pa).mp ad).and_l Z mul hw (eu_hit_l.mp truth)
    refine ⟨δ,dr,(triple.and_l Z mul hw both).mono_l fun e fe h w sw => ?_⟩
    haveₛ⟨i,_,pi,_⟩ := (node pa).value_l k fe
    haveₛ⟨x,xx,qx,_⟩ := (node qy).value_l k fe
    haveₛ⟨z,zx,rz,_⟩ := nr.value_l k fe
    exact ⟨i,h.2.1 i pi,x,xx,z,zx,(h.2.2 i x z pi qx rz).2,h.1 w i x z sw pi qx rz⟩
  rintro ⟨δ,dr,good⟩
  haveₛ⟨a,y,T,ay,yy,ty,key⟩ := uq.unpack_l Z st (good.mono_l fun _ _ h w sw => by
    haveₛ⟨i,_,x,_,z,_,_,tag⟩ := h w sw
    exact ⟨i,x,z,tag⟩)
  haveₛ⟨p,_,pa⟩ := uq.collapse.onto _ ay
  haveₛ⟨q,_,qy⟩ := uq.collapse.onto _ yy
  haveₛ⟨r,_,rt⟩ := uq.collapse.onto _ ty
  have joint : Eu_hit_d ω d L F A δ p q r := by
    have triple := uq.triple_read_l Z st pa qy rt key
    refine eu_hit_l.mpr ((triple.and_l Z mul hw good).mono_l fun e fe h i x z pi qx rz => ?_)
    haveₛ⟨w,_,sw,_⟩ := (node st).value_l k fe
    haveₛ⟨_,id',_,_,_,_,tab,tag⟩ := h.2 w sw
    obtain ⟨rfl,rfl,rfl⟩ := (h.1 w i x z sw pi qx rz).unique_l tag
    exact ⟨id',tab⟩
  have dt := top.layer.theory.unfold_l.2.1.sub_l ot _ dr
  haveₛ⟨δ',_,dd⟩ := act.elementary.inject.1.2.2 _ ((top.height _).mp dt).1
  have ad := (act.member_l Z dd pa).mpr ((eu_hit_l.mp joint).mono_l fun e fe h i pi => by
    haveₛ⟨x,_,qx,_⟩ := (node qy).value_l k fe
    haveₛ⟨z,_,rz,_⟩ := (node rt).value_l k fe
    exact (h i x z pi qx rz).1)
  exact ⟨a,(img a).mpr ⟨δ,dr,δ',dd,ad⟩,y,yy,T,ty,(keep.restrict_l (ot.transitive _ dt))
    _ _ _ _ _ _ pa qy rt joint,key⟩

end YesMetaZFC.SetTheory.LargeCardinal
