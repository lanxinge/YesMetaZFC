import YesMetaZFC.SetTheory.Descriptive.Scale.Semiscale
open scoped YesMetaZFC.Tactic.Slim

/-! # 半尺度沿成员满单射下传

下方模型只须拥有原比较表。把任一整行样本向上映射即可检验闭性，
无需对两个模型中各自计算的秩函数作比较。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include ei ef

include hM hN in
theoremₛ ss_lt_image_l {P n y t : M.Domain} :
    Ss_lt_d P n y t ↔ Ss_lt_d (e P) (e n) (e y) (e t) := by
  have entry := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  constructor
  · rintro ⟨a,b,ny,nt,ab⟩
    exact ⟨e a,e b,image_kpair_l e ef ny,image_kpair_l e ef nt,(entry a b P).mp ab⟩
  · rintro ⟨a,b,ny,nt,ab⟩
    obtain ⟨p,py⟩ := I.total n y
    obtain ⟨q,qt⟩ := I.total n t
    obtain rfl := J.unique ny (image_kpair_l e ef py)
    obtain rfl := J.unique nt (image_kpair_l e ef qt)
    exact ⟨p,q,py,qt,(entry p q P).mpr ab⟩

theoremₛ ss_side_image_l (b : Bool) {X x} : Ss_side_d b X x ↔ Ss_side_d b (e X) (e x) := by
  cases b
  · exact not_congr (image_member_l e ei ef).symm
  · exact (image_member_l e ei ef).symm

theoremₛ Ss_scale_d.pull_l {ω B X P} {b} (base : Baire_d I ω B)
    (scale : Ss_scale_d J b (e ω) (e B) (e X) (e P)) : Ss_scale_d I b ω B X P := by
  refine ⟨fun C prod => image_wf_reflect_l e ef (scale.wf (e C) (image_product_l e ei ef prod)),?_⟩
  intro x hx Q sample
  have entry := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  apply (ss_side_image_l e ei ef b).mpr
  apply scale.closed (e x) ((image_member_l e ei ef).mpr hx) (e Q)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨n,hn,rfl⟩ := (ef ω i).mp hi
    obtain ⟨y,hy,ny⟩ := sample.1 n hn
    exact ⟨e y,(image_member_l e ei ef).mpr hy,(entry n y Q).mp ny⟩
  · intro i hi y hy iy
    obtain ⟨n,hn,rfl⟩ := (ef ω i).mp hi
    obtain ⟨v,hv,rfl⟩ := (ef B y).mp hy
    obtain ⟨side,same⟩ := sample.2.1 n hn v hv ((entry n v Q).mpr iy)
    refine ⟨(ss_side_image_l e ei ef b).mp side,?_⟩
    intro j hj a ja
    obtain ⟨l,hl,rfl⟩ := (ef n j).mp hj
    obtain ⟨m,c,mc,eq,rfl⟩ := (image_entries_l e ef ((base.2 x).mp hx).1.1 _ _).mp ja
    obtain rfl := ei eq
    exact (entry m c v).mp (same m hl c mc)
  · intro i hi j hj y hy t ht iy jt n ni nj
    obtain ⟨a,ha,rfl⟩ := (ef ω i).mp hi
    obtain ⟨d,hd,rfl⟩ := (ef ω j).mp hj
    obtain ⟨u,hu,rfl⟩ := (ef B y).mp hy
    obtain ⟨v,hv,rfl⟩ := (ef B t).mp ht
    obtain ⟨m,ma,rfl⟩ := (ef a n).mp ni
    exact fun h => sample.2.2 a ha d hd u hu v hv ((entry a u Q).mpr iy) ((entry d v Q).mpr jt)
      m ma ((image_member_l e ei ef).mp nj) ((ss_lt_image_l hM hN e ei ef).mpr h)

end YesMetaZFC.SetTheory.Descriptive
