import YesMetaZFC.SetTheory.Descriptive.Scale.RealQuery
import YesMetaZFC.SetTheory.Descriptive.Scale.ComparisonImage
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.SetTheory.LargeCardinal.Game.Tracked
open scoped YesMetaZFC.Tactic.Slim

/-! # 最左分支比较的实数查询在传递外模型中保持 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF) (e : M.Domain → N.Domain)
  (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include Z ZN ei ef in
theoremₛ mq_quad_pull_l {a x y z w} (code : Rd_quad_d (e a) x y z w) :
    ∃ b c d f, Rd_quad_d a b c d f ∧ e b = x ∧ e c = y ∧ e d = z ∧ e f = w := by
  obtain ⟨p,zw,q,yq,xq⟩ := code
  obtain ⟨b,q₀,eq,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 e ei ef xq
  obtain ⟨c,p₀,cp,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 e ei ef yq
  obtain ⟨d,f,df,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 e ei ef zw
  exact ⟨b,c,d,f,⟨p₀,df,q₀,cp,eq⟩,rfl,rfl,rfl,rfl⟩

variable {ω a L R z n x y : M.Domain}
include Z ZN ei ef in
theoremₛ mq_code_image_l (h : Mq_code_d ω L R z n x y) :
    Mq_code_d (e ω) (e L) (e R) (e z) (e n) (e x) (e y) := by
  obtain ⟨⟨o,ho,on⟩,cx,cy⟩ := h
  refine ⟨⟨e o,fun v hv => ?_,(image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp on⟩,
    ?_,?_⟩
  · obtain ⟨d,hd,_⟩ := (ef o v).mp hv
    exact ho d hd
  · transferₛ from cx via e using [Z.1,ZN.1,cp0_delta_l] reading cp0_sat_l
  · transferₛ from cy via e using [Z.1,ZN.1,cp0_delta_l] reading cp0_sat_l

include Z ZN ei ef in
theoremₛ mq_code_pull_l (hw : M.IsOmega ω)
    (fl : Fn0_d ω ω L) (fr : Fn0_d ω ω R) (fz : Fn0_d ω ω z)
    {x' y'} (h : Mq_code_d (e ω) (e L) (e R) (e z) (e n) x' y') :
    ∃ x y, Mq_code_d ω L R z n x y ∧ e x = x' ∧ e y = y' := by
  let k := ZF.modelsKP Z
  have lift := rq_fn_image_l Z ZN e ei ef
  obtain ⟨o,ho,_⟩ := hw.1.1
  obtain ⟨⟨v,hv,vn⟩,cx,cy⟩ := h
  obtain rfl := ZN.1.eq_of_same_members v (e o) fun b => iff_of_false (hv b) fun hb =>
    (ef _ _).mp hb |>.elim fun d hd => ho d hd.1
  obtain ⟨x,px⟩ := cp0_exists_l k fl fz
  obtain ⟨y,py⟩ := cp0_exists_l k fr fz
  have hz : Mq_code_d ω L R z n x y := ⟨⟨o,ho,(image_entry_iff_l e ei ef (KP.exists_pair k) ZN.1 _ _ _).mpr vn⟩,px,py⟩
  have h' := mq_code_image_l Z ZN e ei ef hz
  exact ⟨x,y,hz,cp0_unique_l ZN.1 ((lift _ _ _).mp fl) ((lift _ _ _).mp fz) h'.2.1 cx,
    cp0_unique_l ZN.1 ((lift _ _ _).mp fr) ((lift _ _ _).mp fz) h'.2.2 cy⟩

include ei ef in
theoremₛ mq_query_image_l (hw : M.IsOmega ω) (wn : N.IsOmega (e ω)) (dc : Dc_d I ω) :
    Mq_query_d Z ω a z ↔ Mq_query_d ZN (e ω) (e a) (e z) := by
  let k := ZF.modelsKP Z
  have lift := rq_fn_image_l Z ZN e ei ef
  have mem {x y} := @image_member_l M N e ei ef x y
  constructor
  · rintro ⟨θ,T,L,R,Y,F,quad,pair,space,tree,fl,fr,fz,n,hn,x,y,code,less⟩
    exact ⟨e θ,e T,e L,e R,e Y,e F,rd_quad_image_l e ef quad,
      image_product_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) e ei ef pair,image_fseq_l Z ZN e ei ef hw wn space,
      image_tree_l e ei ef tree,(lift _ _ _).mp fl,(lift _ _ _).mp fr,(lift _ _ _).mp fz,e n,mem.mpr hn,e x,e y,
      mq_code_image_l Z ZN e ei ef code,
      (sm_less_image_l Z ZN e ei ef hw wn dc pair space tree hn code.2.1.1 code.2.2.1).mp less⟩
  · rintro ⟨θ',T',L',R',Y',F',quad,pair',space',tree',fl,fr,fz,n',hn',x',y',code,less⟩
    obtain ⟨θ,T,L,R,qd,rfl,rfl,rfl,rfl⟩ := mq_quad_pull_l Z ZN e ei ef quad
    obtain ⟨n,hn,rfl⟩ := (ef _ _).mp hn'
    obtainₛ Y, pair := ⟪ω × θ⟫ using I
    obtain ⟨F,space⟩ := ZF.fseq_space_exists_l I Z hw Y
    have pe := image_product_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) e ei ef pair
    have fe := image_fseq_l Z ZN e ei ef hw wn space
    obtain rfl := ZN.1.eq_of_same_members Y' (e Y) fun p => (pair' p).trans (pe p).symm
    obtain rfl := ZN.1.eq_of_same_members F' (e F) fun s => (space' s).trans (fe s).symm
    have tree : Tree_d F T := ⟨(image_subset_iff_l e ei ef).mp tree'.1,fun s hs t ht ts =>
      mem.mp (tree'.2 _ (mem.mpr hs) _ (mem.mpr ht) ((image_subset_iff_l e ei ef).mpr ts))⟩
    obtain ⟨x,y,c,rfl,rfl⟩ := mq_code_pull_l Z ZN e ei ef hw ((lift _ _ _).mpr fl)
      ((lift _ _ _).mpr fr) ((lift _ _ _).mpr fz) code
    exact ⟨θ,T,L,R,Y,F,qd,pair,space,tree,(lift _ _ _).mpr fl,(lift _ _ _).mpr fr,(lift _ _ _).mpr fz,
      n,hn,x,y,c,(sm_less_image_l Z ZN e ei ef hw wn dc pair space tree hn c.2.1.1 c.2.2.1).mpr less⟩

end YesMetaZFC.SetTheory.Descriptive
