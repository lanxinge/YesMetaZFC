import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCofinality

/-! # 最小下降链的全部值不能在 K 中压缩

只需重标链中代表的实际取值，坐标和行间比较矩阵均可原样保留。
故能盖住所有取值的 K 序数子集必有原来的整个序型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ X Y j α β f g ξ η F T G P A : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

def Dj_values_d (F A : M.Domain) : Prop :=
  ∀ ⦃n f i x⦄, Rd_entry_d n f F → Rd_entry_d i x f → M.mem x A

variable (hw : M.IsOmega ω) (ck : Dj_core_d k ω κ)
  (chain : Dj_long_chain_d k ω κ j δ α F T)
  (ca : Dj_core_d k ω A) (cover : Dj_values_d F A)
include hw ck chain ca cover

theoremₛ Dj_long_chain_d.relabel_l {r} (cb : Dj_core_d k ω β) (cr : Dj_core_d k ω r)
    (rank : Fn0_d A β r)
    (mono : ∀ x y p q, Rd_entry_d x p r → Rd_entry_d y q r → M.mem x y → M.mem p q) :
    ∃ G, Dj_long_chain_d k ω κ j δ β G T := by
  obtain_dep ⟨tn,⟨L,fn⟩,rows,less⟩ := chain
  have type i f (h : Rd_entry_d i f F) := (rows i f h).2.retarget_l (C := A) (fun _ _ => cover h)
  obtainₛ S, sp := ⟪κ ⟶ β⟫ using I
  obtainₛ G, gn, read := ⟪i ∈ ω ↦ g ∈ S | ∃ f, rd_entry0_sat_l(i,f,F) ∧ Cp0_d(κ,A,β,f,r,g)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨f,_,h⟩ := fn.2.1 i iw
    obtain_dep ⟨g,_,cmp⟩ := ck.comp_l Z hw ca cb (rows i f h).1 cr (type i f h) rank
    exact ⟨g,f,h,cmp⟩
  case unique =>
    rintro i _ g h ⟨f,hf,p⟩ ⟨u,hu,q⟩
    obtain rfl := (fn0_function_l k fn).1.2 i f u hf hu
    exact cp0_unique_l Z.1 (type i f hf) rank p q
  case bound =>
    rintro _ g _ ⟨_,_,cmp⟩
    exact (sp g).mpr (fn0_function_l k cmp.1)
  refine ⟨G,tn,⟨S,fn0_of_function_l k gn⟩,?_,?_⟩
  · intro i g ig
    obtain_dep ⟨_,f,h,p⟩ := (read i g).mp ig
    obtain_dep ⟨u,cu,q⟩ := ck.comp_l Z hw ca cb (rows i f h).1 cr (type i f h) rank
    exact ⟨cp0_unique_l Z.1 (type i f h) rank q p ▸ cu,p.1⟩
  intro i l u v x y li iu lv ix ly
  obtain_dep ⟨_,f,if',p⟩ := (read i u).mp iu
  obtain_dep ⟨_,g,lg,q⟩ := (read l v).mp lv
  obtain_dep ⟨R,P,rp,yx,edge⟩ := less i l f g x y li if' lg ix ly
  refine ⟨R,P,rp,yx,fun a ak b bk ab => ?_⟩
  obtain_dep ⟨h,w,ah,bw,hw'⟩ := edge a ak b bk ab
  obtain_dep ⟨s,_,hs⟩ := rank.2.1 h (cover lg ah)
  obtain_dep ⟨t,_,wt⟩ := rank.2.1 w (cover if' bw)
  exact ⟨s,t,(q.value_l (type l g lg) rank ah).mpr hs,
    (p.value_l (type i f if') rank bw).mpr wt,mono h w s t hs wt hw'⟩

local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)

theoremₛ Dj_long_chain_d.order_l (oa : M.IsOrdinal α) (sub : M.MemberSubset A α)
    (min : ∀ b, M.mem b α → ¬ Dj_long_desc_d k ω κ j δ b) :
    ∃ r, Dj_core_d k ω r ∧ Or_subset_rank_d I A α r := by
  let a : D.Domain := ⟨A,ca⟩
  let b : D.Domain := ⟨α,dj_core_ordinal_l Z α oa⟩
  have im := dj_core_inner_l Z ω
  have ob := (KP.kp_ord_image_l l k e im.inj im.full (a := b)).mpr oa
  have ab : D.MemberSubset a b := fun x => sub x.val
  obtain_dep ⟨c,r,rank⟩ := or_subset_rank_l J W ob ab
  have oc := rank.1
  have raw := KP.kp_bijection_image_l l k e im.inj im.full rank.2.1
  have read x i (xi : Rd_entry_d x i r.val) t :
      M.mem t i ↔ ∃ v, M.mem v A ∧ M.mem v x ∧ Rd_entry_d v t r.val := by
    let u : D.Domain := ⟨x,ca.transitive_l Z (raw.1.1.input_mem_of_pairMember xi)⟩
    obtain_dep ⟨m,_,um⟩ := rank.2.1.1.1.2.2 u (raw.1.1.input_mem_of_pairMember xi)
    have eq : m.val = i := raw.1.1.1.2 x _ _ (KP.kp_edge_image_l l k e im.inj im.full um) xi
    subst i
    constructor
    · intro tm
      obtain_dep ⟨v,va,vu,vt⟩ := (rank.2.2 u m um ⟨t,m.property.transitive_l Z tm⟩).mp tm
      exact ⟨v.val,va,vu,KP.kp_edge_image_l l k e im.inj im.full vt⟩
    · rintro ⟨v,va,vx,vt⟩
      let w : D.Domain := ⟨v,ca.transitive_l Z va⟩
      obtain_dep ⟨d,_,wd⟩ := rank.2.1.1.1.2.2 w va
      have td : d.val = t := raw.1.1.1.2 v _ _ (KP.kp_edge_image_l l k e im.inj im.full wd) vt
      exact td ▸ (show M.mem d.val m.val from (rank.2.2 u m um d).mpr ⟨w,va,vx,wd⟩)
  have mono x y p q (xp : Rd_entry_d x p r.val) (yq : Rd_entry_d y q r.val) (xy : M.mem x y) :=
    (read y q yq p).mpr ⟨x,raw.1.1.input_mem_of_pairMember xp,xy,xp⟩
  have eq : c = b := by
    rcases KP.ordinal_trichotomy_l l oc ob with eq | lt | gt
    · exact eq
    · obtain_dep ⟨G,h⟩ := chain.relabel_l Z hw ck ca cover c.property r.property
        (fn0_of_function_l k raw.1.1) mono
      exact (min c.val lt ⟨G,T,h⟩).elim
    · exact (KP.mem_irrefl_d l b ((or_subset_rank_below_l J W ob ab rank).2 b gt)).elim
  subst c
  exact ⟨r.val,r.property,oa,raw,read⟩

end YesMetaZFC.SetTheory.InnerModel
