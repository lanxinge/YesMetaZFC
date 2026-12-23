import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTuple

/-! # 一级存在式在任意有限实参上的选值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R g i x y A n z t h p u v w α m B K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

/-- 在任意有限元一级关系上取见证。先形成实参的元组，再在元组上
取第一份成功包，最后由元组的唯一性把结果还原到各个实参。 -/
theoremₛ Rs_def_d.select_l (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    {m : Nat} {Φ : (Fin (m+1) → M.Domain) → Prop} (test : Rs_def_d hs Φ) :
    ∃ Ψ, Rs_def_d hs Ψ ∧ Rdf_select_d X Φ Ψ := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨p,px⟩ := hs.1.2.1
  let rel := fun y t => ∃ w : Fin m → M.Domain, (∀ i, M.mem (w i) X) ∧
    Rt_tuple_d (Fin.cases p w) t ∧ Φ (Fin.cases y w)
  haveₛ⟨g,def',choose⟩ := Rs_def_d.single_l Z hw oa lx hs cl old (Φ := rel)
    (test.pack_l Z hs tr px)
  let Ψ := fun v : Fin (m+1) → M.Domain => ∃ t, M.mem t X ∧
    Rt_tuple_d (Fin.cases p (fun i => v i.succ)) t ∧ g (v 0) t
  have defΨ : Rs_def_d hs Ψ := by
    let skip : Fin (m+1) → Fin (m+2) := Fin.cases 0 fun i => i.succ.succ
    have tag := (rs_tuple_l Z hs tr px).reindex_l skip
    have pick := def'.reindex_l (Fin.cases (1 : Fin (m+2)) (fun _ => 0))
    exact (tag.and_l pick).exists_l
  refine ⟨Ψ,defΨ,?_⟩
  rintro v inside ⟨z,zx,hit⟩
  haveₛ⟨t,tx,tuple⟩ := rt_tuple_closed_l k cl.1 (Fin.cases p v) (Fin.cases px inside)
  haveₛ⟨y,yx,⟨w,_,tag,yes⟩,single⟩ := choose t tx ⟨z,zx,v,inside,tuple,hit⟩
  have eq : w = v := funext fun i => congrFun (rt_tuple_inj_l tag tuple) i.succ
  subst w
  refine ⟨y,yx,yes,fun x xx => ?_⟩
  change (∃ u, M.mem u X ∧ Rt_tuple_d (Fin.cases p v) u ∧ g x u) ↔ _
  exact ⟨fun ⟨u,_,key,val⟩ => (single x xx).mp (rt_tuple_unique_l Z.1 key tuple ▸ val),
    fun h => ⟨t,tx,tuple,(single x xx).mpr h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
