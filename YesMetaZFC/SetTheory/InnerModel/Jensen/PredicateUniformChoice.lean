import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformSoundness

/-! # 在原次数选择正确理论见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x a b A n z t h D q u v w α β B U : M.Domain}
variable {b' σ θ K : M.Domain}

/-- 每个合法的理论输入有一个低名字，且此名在 X 中只指定它。
其他名字可以没有值，也可以有多个值。 -/
def Rk_cover_d (X D σ U : M.Domain) (Φ : M.Domain → M.Domain → Prop) : Prop :=
  ∀ w, Rg_input_d X D σ w → ∃ u, M.mem u U ∧ ∀ v, M.mem v X → (Φ u v ↔ v = w)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include prior
variable {Φ Ψ : M.Domain → M.Domain → Prop}
    (name : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d hs (n := 2) (fun v => Ψ (v 0) (v 1)))
include name

theoremₛ Rk_prev_d.value_l :
    Ru_def_d hs g (n := 2) (fun v => Rk_value_d X Φ (v 0) (v 1)) := by
  have rules := prior.ready.rules_l Z hw oa lx hs cl
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have tag : Rs_def_d hs (n := 4) (fun v => KPair_d M (v 2) (v 1) (v 0)) :=
    rs_delta_l Z hs (ja_value_trans_l K lx) envₛ[x] (by rowₛ)
      (set! (u i a _ _) ⟪⌜kpair0_m⌝ₚ(a,i,u)⟫) (kpair0_delta_l ..) (by closedₛ)
      (fun _ => kpair0_sat_l Z.1 ..)
  exact rules.ex (rules.ex (rules.conj (prior.ready.first_l Z hw oa lx hs tag)
    (rules.rename name (Fin.cases (0 : Fin 4) (fun _ => 3)))))

variable (ht : Ra_height_d θ X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (layer : Rg_level_d k ω c X θ n D σ)
    (lim : M.IsLimitOrdinal β) (lu : Ja_value_d A β U)
    (hu : Ra_height_d σ U) (ux : M.MemberSubset U X) (cover : Rk_cover_d X D σ U Φ)
include ht old layer lim lu hu ux cover matrix

/-- 保持次数，为每个有解的参数唯一选出一份正确的理论输入。
选择由有序低码决定，读出实际值时再调用一次名字关系。 -/
theoremₛ Rk_prev_d.input_choice_l :
    ∃ Γ : M.Domain → M.Domain → Prop,
      Rg_def_d hs D σ (n := 2) (fun v => Γ (v 0) (v 1)) ∧
      ∀ x, M.mem x X → (∃ w, Rg_input_d X D σ w ∧ Ψ w x) →
        ∃ w, Rg_input_d X D σ w ∧ Ψ w x ∧ ∀ z, M.mem z X → (Γ z x ↔ z = w) := by
  let Γ := fun z x => ∃ a, M.mem a X ∧ Rk_pick_d k ω c X A σ g Φ Ψ a x ∧ Rk_value_d X Φ a z
  have pick := prior.pick_l Z hw oa lx hs cl name matrix ht layer old
  have value := prior.raise_l Z hw oa lx hs cl layer (prior.value_l Z hw oa lx hs cl name)
  have test : Rg_def_d hs D σ (n := 2) (fun v => Γ (v 0) (v 1)) := by
    have left := pick.reindex_l (Fin.cases (0 : Fin 3) (fun _ => 2))
    exact (left.and_l Z hw oa lx ht hs cl layer (value.reindex_l Fin.castSucc)).exists_l
  have sx : M.MemberSubset σ X := fun _ h => ux _ ((hu _).mp h).1
  refine ⟨Γ,test,?_⟩
  rintro x xx ⟨w,input,yes⟩
  have wx := input.mem_l Z cl.1 sx
  haveₛ⟨u,uu,single⟩ := cover w input
  haveₛ⟨i,is',q,qx,t,tx,hit,key⟩ := input
  haveₛ⟨a,au,iu⟩ := (ja_value_closed_l K lim.1 lu).1.pair_l k ((hu _).mp is').1 uu
  have good : Rk_success_d X D σ Φ Ψ x a w :=
    ⟨wx,yes,i,is',u,ux _ uu,iu,(single _ wx).mpr rfl,fun _ h => (single _ h).mp,q,qx,t,tx,hit,key⟩
  haveₛ⟨b,bx,first⟩ := prior.pick_exists_l Z hw oa lx hs cl name matrix ht layer lim lu hu ux xx au good
  haveₛ⟨_,_,ob,ord⟩ := ja_order_rep_l Z oa lx
  haveₛ⟨v,win⟩ := (first.least_l Z hw oa lx ht layer.theory prior xx ob ord).1
  refine ⟨v,win.input_l,win.2.1,fun z zx => ⟨?_,fun eq => ⟨b,bx,first,(win.value_l sx zx).mpr eq⟩⟩⟩
  rintro ⟨b',bx',selected,ok⟩
  obtain rfl := first.unique_l Z hw oa lx ht layer.theory prior xx bx bx' selected
  exact (win.value_l sx zx).mp ok

end YesMetaZFC.SetTheory.InnerModel
