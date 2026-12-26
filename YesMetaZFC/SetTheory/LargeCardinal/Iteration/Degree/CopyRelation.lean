import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor

/-! # 坍塌前的站间复制及其原关系值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g P i x y a b r A V z t h H : M.Domain}
variable {D q p u v w α β B L Q s T U W G G' K O C O' l : M.Domain}

/-- 一条复制记录的三个坐标是源站、目标站和站间映射。 -/
set_predicate Ilc_link_d / ilc_link_m (L i t j) in M :=
  ⟪∃ w ∈ L, rd_triple0_sat_l(w,i,t,j)⟫

/-- 尚未坍塌时的复制条件。各站只需正向保持原关系，不要求识别目标为前鼠，
也不要求站号相同或给定的复制记录在每站唯一。 -/
structure Ilc_raw_d (l : M.Models KP) (B O G D O' G' L : M.Domain) : Prop where
  total : ∀ i, M.mem i B → ∃ t j, Ilc_link_d L i t j
  index : ∀ ⦃i t j⦄, M.mem i B → Ilc_link_d L i t j → M.mem t D
  maps : ∀ ⦃i t j c X R e U S⦄, M.mem i B → Ilc_link_d L i t j →
    Rd_entry_d i c O → Smdl_d (kp_pair_l l) c X R →
    Rd_entry_d t e O' → Smdl_d (kp_pair_l l) e U S →
    Fn0_d X U j ∧ ∀ x y u v, Rd_entry_d x u j → Rd_entry_d y v j →
      Rd_entry_d x y R → Rd_entry_d u v S
  squares : ∀ ⦃i t j r s h f⦄, M.mem i B → M.mem r B →
    Ilc_link_d L i t j → Ilc_link_d L r s h → It_map_d G i r f →
    ∃ g, It_map_d G' t s g ∧ ∀ x y u v, Rd_entry_d x y f → Rd_entry_d x u j →
      Rd_entry_d y v h → Rd_entry_d u v g

/-- 在源站 i 先沿复制图走一条边，再用目标的相容映射到达同一个良基关系。 -/
set_predicate Ilc_raw_value_d / ilc_raw_value_m (L H i x y) in M :=
  ⟪∃ t j g u, Ilc_link_d(L,i,t,j) ∧ rd_entry0_sat_l(t,g,H) ∧
    rd_entry0_sat_l(x,u,j) ∧ rd_entry0_sat_l(u,y,g)⟫

set_predicate Ilc_row_d / ilc_row_m (L H i f) in M :=
  ⟪∀ w, w ∈ f ↔ ∃ x y, kpair0_sat_l(w,x,y) ∧ Ilc_raw_value_d(L,H,i,x,y)⟫

section
variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
include k

theoremₛ Ilc_row_d.read_l (row : Ilc_row_d L H i f) :
    Rd_entry_d x y f ↔ Ilc_raw_value_d L H i x y := by
  constructor
  · rintro ⟨w,pair,wf⟩
    haveₛ⟨_,_,tag,hit⟩ := (row _).mp wf
    obtain ⟨rfl,rfl⟩ := I.injective pair tag
    exact hit
  intro hit
  haveₛ⟨w,pair⟩ := I.total x y
  exact ⟨w,pair,(row _).mpr ⟨x,y,pair,hit⟩⟩

theoremₛ Ilc_row_d.unique_l (a : Ilc_row_d L H i f) (b : Ilc_row_d L H i g) :
    f = g := k.1.eq_of_same_members _ _ fun w => (a w).trans (b w).symm

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (one : It_diagram_d I ω α T O G) (two : It_diagram_d I ω β U O' G')
    (bs : M.MemberSubset B α) (ds : M.MemberSubset D β)
    (raw : Ilc_raw_d k B O G D O' G' L) (cone : It_realizer_d Z D O' G' Y V H)
include Z one two bs ds raw cone

/-- 在源站 i 指定任意一条复制记录，所有代表值都等于沿该记录计算的值。
对另外一条记录，用 i 上的恒等箭头和目标相容性比较。 -/
theoremₛ Ilc_raw_d.value_l (ib : M.mem i B) (link : Ilc_link_d L i t j) (tg : Rd_entry_d t g H) :
    Ilc_raw_value_d L H i x y ↔ ∃ u, Rd_entry_d x u j ∧ Rd_entry_d u y g := by
  refine ⟨?_,fun ⟨u,xu,uy⟩ => ⟨t,j,g,u,link,tg,xu,uy⟩⟩
  rintro ⟨s,h,v,w,other,sv,xw,wy⟩
  have ia := bs _ ib
  haveₛ⟨c,X,R,ic,mx⟩ := one.model_l Z ia
  haveₛ⟨e,A,S,te,ma⟩ := two.model_l Z (ds _ (raw.index ib link))
  haveₛ⟨b,C,Q,sb,mc⟩ := two.model_l Z (ds _ (raw.index ib other))
  have fj := (raw.maps ib link ic mx te ma).1
  have fh := (raw.maps ib other ic mx sb mc).1
  haveₛ⟨f,ii⟩ := one.map_l Z (one.order.refl _ ia)
  have id' := one.elementary _ _ _ _ _ _ _ _ _ ii ic ic mx mx
  haveₛ⟨a,ts,square⟩ := raw.squares ib ib link other ii
  have xx := (fh.bound_l xw).1
  chaseₛ [fj] at x as ⟨u,_,xu⟩
  chaseₛ [id'.1] at x as ⟨z,_,xz⟩
  obtain rfl := one.identity _ _ ii _ _ xz
  exact ⟨u,xu,cone.commute _ _ _ _ _ ts tg sv _ _ _ (square _ _ _ _ xz xu xw) wy⟩

/-- 对角复合的函数图存在于背景模型，不需在站号集合上选定一族代表。 -/
theoremₛ Ilc_raw_d.row_l (ib : M.mem i B) (ic : Rd_entry_d i c O) (mx : Smdl_d I c X R) :
    ∃ f, Ilc_row_d L H i f ∧ Fn0_d X Y f ∧ ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f →
      Rd_entry_d x y R → Rd_entry_d u v V := by
  haveₛ⟨t,j,link⟩ := raw.total _ ib
  have td := raw.index ib link
  haveₛ⟨g,tg⟩ := (cone.domain _).mp td
  haveₛ⟨_,_,_,te,ma⟩ := two.model_l Z (ds _ td)
  haveₛ⟨fj,preserve⟩ := raw.maps ib link ic mx te ma
  haveₛ⟨fg,send⟩ := cone.maps _ _ _ _ _ tg te ma
  haveₛ⟨f,comp⟩ := cp0_exists_l k fj fg
  have law x y : Rd_entry_d x y f ↔ Ilc_raw_value_d L H i x y :=
    (comp.entry_l fj fg).trans (raw.value_l Z one two bs ds cone ib link tg).symm
  refine ⟨f,fun p => ?_,comp.1,?_⟩
  case refine_2 =>
    intro x y u v xu yv rel
    haveₛ⟨s,xs,su⟩ := (comp.entry_l fj fg).mp xu
    haveₛ⟨t,yt,tv⟩ := (comp.entry_l fj fg).mp yv
    exact send _ _ _ _ su tv (preserve _ _ _ _ xs yt rel)
  constructor
  · intro pf
    haveₛ⟨x,_,y,_,tag⟩ := comp.1.1 p pf
    exact ⟨x,y,tag,(law x y).mp ⟨p,tag,pf⟩⟩
  rintro ⟨x,y,tag,hit⟩
  haveₛ⟨_,key,mem⟩ := (law x y).mpr hit
  exact I.unique key tag ▸ mem

/-- 站间复制与目标的任意相容映射族复合，得到原枝的相容映射族。 -/
theoremₛ Ilc_raw_d.pull_l :
    ∃ P, It_realizer_d Z B O G Y V P ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ Ilc_row_d L H i f := by
  have total i (ib : M.mem i B) : ∃ f, Ilc_row_d L H i f := by
    haveₛ⟨_,_,_,ic,mx⟩ := one.model_l Z (bs _ ib)
    haveₛ⟨f,row,_⟩ := raw.row_l Z one two bs ds cone ib ic mx
    exact ⟨f,row⟩
  have unique i (_ : M.mem i B) f g (a : Ilc_row_d L H i f) (b : Ilc_row_d L H i g) :=
    a.unique_l k b
  letₛ (via [total,unique]) W := ⟪i ∈ B ↦ f | Ilc_row_d(L,H,i,f)⟫ using I
  letₛ P := ⟪i ∈ B ↦ f ∈ W | Ilc_row_d(L,H,i,f)⟫ using I with fn,read
  case bound => balance via []
  refine ⟨P,⟨fn.1,fn.2.1,?_,?_⟩,read⟩
  · intro i f c X R if' ic mx
    haveₛ⟨ib,row⟩ := (read _ _).mp if'
    haveₛ⟨g,other,good⟩ := raw.row_l Z one two bs ds cone ib ic mx
    exact other.unique_l k row ▸ good
  intro i r j f g edge if' rg x y z xy yz
  haveₛ⟨ib,first⟩ := (read _ _).mp if'
  haveₛ⟨rb,last⟩ := (read _ _).mp rg
  haveₛ⟨s,h,v,w,back,sv,yw,wz⟩ := (last.read_l k).mp yz
  haveₛ⟨t,q,link⟩ := raw.total _ ib
  have td := raw.index ib link
  haveₛ⟨u,tu⟩ := (cone.domain _).mp td
  haveₛ⟨_,_,_,ic,mx⟩ := one.model_l Z (bs _ ib)
  haveₛ⟨_,_,_,rd,my⟩ := one.model_l Z (bs _ rb)
  haveₛ⟨_,_,_,te,mv⟩ := two.model_l Z (ds _ td)
  have fq := (raw.maps ib link ic mx te mv).1
  have arrow := one.elementary _ _ _ _ _ _ _ _ _ edge ic rd mx my
  chaseₛ [fq] at x as ⟨p,_,xp⟩
  haveₛ⟨a,ts,sq⟩ := raw.squares ib rb link back edge
  exact (first.read_l k).mpr ⟨t,q,u,p,link,tu,xp,cone.commute _ _ _ _ _ ts tu sv _ _ _
    (sq _ _ _ _ xy xp yw) wz⟩

omit bs ds cone in
/-- 仅目标枝良基就足够。在目标原关系码上用恒等图作锥，复合各站的复制图，
在源枝原关系码上反射良基性。两边都不必先取传递坍塌。 -/
theoremₛ Ilc_raw_d.well_founded_l (hw : M.IsOmega ω) (branch : It_branch_d α T B)
    (ne : ∃ i, M.mem i B) (wf : It_wf_branch_d Z ω β U O' G' D) :
    It_wf_branch_d Z ω α T O G B := by
  haveₛ⟨chosen,_,_,_,_,_,_,c,C,S,_,sys,elem,limit,model,well⟩ := wf
  haveₛ⟨j,map,read⟩ := smap_identity_l I Z (c := c) (X := C) hw
  haveₛ⟨_,_,proj,_⟩ := it_limit_cone_l Z hw two chosen.subset sys elem limit model model map
    (fun x xx => ⟨x,xx,(read _ _).mpr ⟨xx,rfl⟩⟩)
  have real := proj.toIt_embedding_d.realizer_l Z hw
  haveₛ⟨_,pull,_⟩ := raw.pull_l Z one two branch.subset chosen.subset real
  exact it_realized_branch_l Z hw one branch ne pull well

end YesMetaZFC.SetTheory.LargeCardinal
