import YesMetaZFC.SetTheory.Stationary.FullTowerSeed

/-! # 真实种子对泛型成员的精确判别

条件 a 属于泛型当且仅当 J``⋃a 属于 J(a)。反向直接从商成员的共同
加强读出塔序，再使用泛型向上封闭；无需假设整个原始商良基。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
include order generic

theorem ft_seed_generic_l {a X : M.Domain} (ha : M.mem a P) (union : M.IsUnionOf X a)
    {s : Ft_rep_m I G} (seed : Ft_seed_d I X s) {p : Ft_raw_m hZF order generic}
    (image : Ft_image_d hZF order generic a p) :
    ft_member_d hZF order generic (ft_class_l hZF order generic s) p ↔ G a := by
  obtain ⟨c,constant,rfl⟩ := image
  constructor
  · rintro ⟨b,hb,bs,bc,values⟩
    obtain ⟨Y,hY⟩ := KP.exists_union (ZF.modelsKP hZF) b
    have sub := (ft_le_read_l hZF.1 hY s.union bs).1
    have ba : Ft_le_d (M := M) b a := by
      refine_pack ⟨Y,X,hY,union,fun x hx => sub x (seed.1 x hx),fun z hz => ?_⟩
      obtain_dep ⟨x,y,hx,hy,xy⟩ := values z hz
      have eq := c.eval_unique_l I hZF.1 hy (constant.eval_l hZF bc hz)
      exact ⟨x,eq ▸ xy,(seed.eval_l I hZF.1 bs hz x).mp hx⟩
    exact generic.upward b a hb ha ((order b a).mpr ⟨(generic.proper b hb).1,ha,ba⟩)
  · intro hG
    obtain_dep ⟨b,hb,ba,bs⟩ := ft_generic_common_l order generic hG s.generic
    obtain_dep ⟨d,hd,db,dc⟩ := ft_generic_common_l order generic hb c.generic
    have da := ft_le_trans_l hZF.1 db ba
    have ds := ft_le_trans_l hZF.1 db bs
    obtain ⟨Y,hY⟩ := KP.exists_union (ZF.modelsKP hZF) d
    refine ⟨d,hd,ds,dc,fun z hz => ?_⟩
    obtain_dep ⟨x,hx,cap⟩ := (ft_le_read_l hZF.1 hY union da).2 z hz
    exact ⟨x,a,(seed.eval_l I hZF.1 ds hz x).mpr cap,constant.eval_l hZF dc hz,hx⟩

end YesMetaZFC.SetTheory.Stationary
