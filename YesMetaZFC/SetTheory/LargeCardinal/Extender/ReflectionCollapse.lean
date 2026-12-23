import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionPicture

/-! # 由成员覆盖界逐点还原传递集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X e γ g P x y a b δ z h D u v w μ B W N : M.Domain}

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k

/-- 对角线的标记不妨碍读取普通成员关系。 -/
theoremₛ Ek_match_d.member_l (rel : Ek_match_d μ e P g B)
    (fe : M.IsSetFunction I e) (fg : M.IsSetFunction I g)
    (am : M.mem a μ) (bm : M.mem b μ) (ax : Rd_entry_d a x e) (by' : Rd_entry_d b y e)
    (au : Rd_entry_d a u g) (bv : Rd_entry_d b v g) : M.mem x y ↔ M.mem u v := by
  by_cases eq : a = b
  · subst b
    obtain rfl := fe.2 _ _ _ ax by'
    obtain rfl := fg.2 _ _ _ au bv
    exact iff_of_false (KP.mem_irrefl_d k _) (KP.mem_irrefl_d k _)
  simpa only [eq,false_and,or_false] using rel.pair am bm ax by' au bv

/-- W 是由 γ 以下的编号覆盖的任意传递集。对最小的还原失败点 x，
短列给出 x 的全部旧成员，长列保证右侧的每个新成员也有 γ 以下的编号。
因此两图在 W 上逐点相同。无需假定编号单射或初段的值域传递。 -/
theoremₛ Ek_match_d.collapse_l (rel : Ek_match_d μ e P g B) (om : M.IsOrdinal μ)
    (gm : M.mem γ μ) (fe : M.IsSetFunctionFromTo I e δ X) (sub : M.MemberSubset γ δ)
    (fg : M.IsSetFunction I g) (total : ∀ a, M.mem a μ → ∃ u, M.mem u N ∧ Rd_entry_d a u g)
    (tr : M.TransitiveSet W) (bounds : ∀ x, M.mem x W → ∃ a, M.mem a γ ∧ Rd_entry_d a x e) :
    M.MemberSubset W N ∧ ∀ x, M.mem x W → (M.mem x P ↔ M.mem x B) := by
  have low := om.transitive _ gm
  obtainₛ D,read := ⟪x ∈ W | ∃ a ∈ γ, rd_entry0_sat_l(a,x,e) ∧ ¬ rd_entry0_sat_l(a,x,g)⟫
  have empty (x) (xd : M.mem x D) : False := by
    haveₛ⟨y,yd,min⟩ := KP.mem_minimal_exists_d k ⟨x,xd⟩
    haveₛ⟨yw,a,ag,ay,fail⟩ := (read _).mp yd
    have am := low _ ag
    haveₛ⟨u,_,au⟩ := total _ am
    have small z (zy : M.mem z y) := bounds _ (tr _ yw _ zy)
    have ih z (zy : M.mem z y) b (bg : M.mem b γ) (bz : Rd_entry_d b z e) : Rd_entry_d b z g :=
      Classical.byContradiction fun no => min _ ((read z).mpr ⟨tr _ yw _ zy,b,bg,bz,no⟩) zy
    suffices y = u from fail (this.symm ▸ au)
    apply k.1.eq_of_same_members
    intro z
    constructor
    · intro zy
      haveₛ⟨b,bg,bz⟩ := small _ zy
      exact (rel.member_l k fe.1 fg (low _ bg) am bz ay (ih _ zy _ bg bz) au).mp zy
    intro zu
    haveₛ⟨b,bg,bz⟩ := rel.cover am gm ay au small _ zu
    haveₛ⟨w,_,bw⟩ := fe.2.2 _ (sub _ bg)
    have wy := (rel.member_l k fe.1 fg (low _ bg) am bw ay bz au).mpr zu
    exact fg.2 _ _ _ (ih _ wy _ bg bw) bz ▸ wy
  have recover x (xw : M.mem x W) : M.mem x N ∧ (M.mem x P ↔ M.mem x B) := by
    haveₛ⟨a,ag,ax⟩ := bounds _ xw
    have am := low _ ag
    have ax' : Rd_entry_d a x g := Classical.byContradiction fun miss =>
      empty _ ((read _).mpr ⟨xw,a,ag,ax,miss⟩)
    haveₛ⟨u,un,au⟩ := total _ am
    refine ⟨fg.2 _ _ _ au ax' ▸ un,?_⟩
    simpa only [KP.mem_irrefl_d k x,false_or,eq_self,true_and] using rel.pair am am ax ax ax' ax'
  exact ⟨fun _ h => (recover _ h).1,fun _ h => (recover _ h).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
