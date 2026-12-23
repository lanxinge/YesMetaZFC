import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformNames
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaParameters

/-! # 任意元数的同级偏选值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f g i y r A n z t h D q p u v w α χ m : M.Domain}
variable {B σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (ht : Ra_height_d θ X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (layer : Rg_level_d k ω c X θ n D σ) (basis : Rk_basis_d k ω A θ D σ hs)
include ht old layer basis

/-- 先把实参封成一个集合，再选择完整理论三元组。
每个有解的实参列都有唯一选中的三元组。 -/
theoremₛ Rk_basis_d.query_l {m : Nat} {Ψ : (Fin (m+1) → M.Domain) → Prop}
    (ask : Rs_def_d hs Ψ) :
    ∃ Γ, Rg_def_d hs D σ Γ ∧ Rdf_select_d X
      (fun v : Fin (m+1) → M.Domain => Rg_input_d X D σ (v 0) ∧ Ψ v) Γ := by
  obtain ⟨_,_,lim,lu,hu,ux,g,prior,Φ,name,cover⟩ := basis
  have sx : M.MemberSubset σ X := fun _ h => ux _ ((hu _).mp h).1
  have tr := ja_value_trans_l K lx
  haveₛ⟨p,px⟩ := hs.1.2.1
  let rel := fun w t => ∃ v : Fin m → M.Domain, (∀ i, M.mem (v i) X) ∧
    Rt_tuple_d (Fin.cases p v) t ∧ Ψ (Fin.cases w v)
  haveₛ⟨f,def',pick⟩ := prior.input_choice_l Z hw oa lx hs cl (Φ := Φ) (Ψ := rel)
    name (ask.pack_l Z hs tr px) ht old layer lim lu hu ux cover
  let Γ := fun v : Fin (m+1) → M.Domain => ∃ t, M.mem t X ∧
    Rt_tuple_d (Fin.cases p (fun i => v i.succ)) t ∧ f (v 0) t
  have code : Rg_def_d hs D σ Γ := by
    let skip : Fin (m+1) → Fin (m+2) := Fin.cases 0 fun i => i.succ.succ
    have tag := (rs_tuple_l Z hs tr px).reindex_l skip
    have read := def'.reindex_l (Fin.cases (1 : Fin (m+2)) (fun _ => 0))
    exact (tag.guard_l read).exists_l
  refine ⟨Γ,code,?_⟩
  rintro v inside ⟨w,_,hit,yes⟩
  haveₛ⟨t,tx,tuple⟩ := rt_tuple_closed_l k cl.1 (Fin.cases p v) (Fin.cases px inside)
  haveₛ⟨y,ok,⟨u,_,tag,good⟩,single⟩ := pick t tx ⟨w,hit,v,inside,tuple,yes⟩
  have eq : u = v := funext fun i => congrFun (rt_tuple_inj_l tag tuple) i.succ
  subst u
  refine ⟨y,ok.mem_l Z cl.1 sx,⟨ok,good⟩,fun z zx => ?_⟩
  change (∃ r, M.mem r X ∧ Rt_tuple_d (Fin.cases p v) r ∧ f z r) ↔ _
  exact ⟨fun ⟨r,_,key,val⟩ => (single _ zx).mp (rt_tuple_unique_l Z.1 key tuple ▸ val),
    fun h => ⟨t,tx,tuple,(single _ zx).mpr h⟩⟩

/-- 任意有限元单表关系在原次数内有偏选值。先选正确的低表，
再用该表和原实参为一级矩阵选择输出。 -/
theoremₛ Rk_basis_d.select_l {m : Nat} {Φ : (Fin (m+1) → M.Domain) → Prop}
    (test : Rg_def_d hs D σ Φ) :
    ∃ Ψ, Rg_def_d hs D σ Ψ ∧ Rdf_select_d X Φ Ψ := by
  haveₛ⟨χ,def',read⟩ := test
  let swap : Fin (m+2) → Fin (m+2) := Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ)
  let trial := fun v : Fin (m+2) → M.Domain => χ (fun i => v (swap i))
  have check : Rs_def_d hs trial := def'.reindex_l swap
  have turn (w y) (v : Fin m → M.Domain) : trial (Fin.cases y (Fin.cases w v)) ↔
      χ (Fin.cases w (Fin.cases y v)) :=
    iff_of_eq (congrArg χ (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
  haveₛ⟨Γ,g,pick⟩ := basis.query_l Z hw oa lx hs cl ht old layer check.exists_l
  haveₛ⟨Δ,h,eval⟩ := Rs_def_d.select_l Z hw oa lx hs cl old check
  let skip : Fin (m+1) → Fin (m+2) := Fin.cases 0 fun i => i.succ.succ
  have code := ((h.reindex_l swap).guard_l (g.reindex_l skip)).exists_l
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  refine ⟨_,code,?_⟩
  rintro v inside ⟨y,yx,yes⟩
  haveₛ⟨w,input,ok⟩ := (read _ (Fin.cases yx inside)).mp yes
  haveₛ⟨p,px,⟨hit,good⟩,one⟩ := pick v inside
    ⟨w,input.mem_l Z cl.1 sx,input,y,yx,(turn w y v).mpr ok⟩
  haveₛ⟨z,zx,val,single⟩ := eval (Fin.cases p v) (Fin.cases px inside) good
  refine ⟨z,zx,(read _ (Fin.cases zx inside)).mpr ⟨p,hit,(turn p z v).mp val⟩,fun t tx => ?_⟩
  have law q :
      (fun i => (Fin.cases q (Fin.cases t v) : Fin (m+2) → M.Domain) (swap i)) = Fin.cases t (Fin.cases q v) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  have arg q : (fun i => (Fin.cases q (Fin.cases t v) : Fin (m+2) → M.Domain) (skip i)) = Fin.cases q v :=
    funext (Fin.cases rfl fun _ => rfl)
  constructor
  · rintro ⟨q,qx,test',key⟩
    rw [arg] at key
    obtain rfl := (one q qx).mp key
    rw [law] at test'
    exact (single t tx).mp test'
  intro eq
  refine ⟨p,px,?_,?_⟩
  · rw [law]
    exact (single t tx).mpr eq
  rw [arg]
  exact (one p px).mpr rfl

end YesMetaZFC.SetTheory.InnerModel
