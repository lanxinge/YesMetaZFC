import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePromotion

/-! # 高次关系在固定参数上的全部解
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i y A t D p u v w α E B s W σ K t' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include Z hw oa lx hs

/-- 固定除首项外的任意有限列实参，可以在背景中分离全部成功值。
以 p 补齐空尾列，变动的首项只占一个有序对坐标。 -/
theoremₛ Rg_def_d.fiber_l (sx : M.MemberSubset σ X) {l : Nat}
    {Φ : (Fin (l+1) → M.Domain) → Prop} (test : Rg_def_d hs D σ Φ)
    {v : Fin l → M.Domain} (inside : ∀ i, M.mem (v i) X) :
    ∃ W, ∀ y, M.mem y W ↔ M.mem y X ∧ Φ (Fin.cases y v) := by
  haveₛ⟨p,px⟩ := hs.1.2.1
  have cl := (ja_value_closed_l K oa lx).1
  let skip : Fin (l+1) → Fin (l+2) := Fin.cases 0 (fun i => i.succ.succ)
  haveₛ⟨E,_,read⟩ := (test.reindex_l skip).pack_l Z hw oa lx hs sx px
  haveₛ⟨u,ux,tail⟩ := rt_tuple_closed_l k cl (Fin.cases p v) (Fin.cases px inside)
  obtainₛ W,sep := ⟪y ∈ X | ∃ s t, kpair0_sat_l(s,y,u) ∧ kpair0_sat_l(t,p,s) ∧ t ∈ E⟫
  refine ⟨W,fun y => (sep y).trans (and_congr_right fun yx => ?_)⟩
  haveₛ⟨s,sy,ys⟩ := cl.pair_l k yx ux
  haveₛ⟨t,tx,pt⟩ := cl.pair_l k px sy
  let w : Fin (l+2) → M.Domain := Fin.cases y (Fin.cases p v)
  have tag : Rt_tuple_d (Fin.cases p w) t := ⟨s,pt,u,ys,tail⟩
  have eq : (fun i => w (skip i)) = Fin.cases y v := funext (Fin.cases rfl fun _ => rfl)
  have law := read w (Fin.cases yx (Fin.cases px inside)) t tx tag
  rw [eq] at law
  refine Iff.trans ?_ law
  exact ⟨fun ⟨s',t',ys',pt',hit⟩ => by
    obtain rfl := I.unique ys ys'
    exact I.unique pt' pt ▸ hit, fun hit => ⟨s,t,ys,pt,hit⟩⟩

end YesMetaZFC.SetTheory.InnerModel
