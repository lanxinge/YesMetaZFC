import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateSync

/-! # 同步首只遗漏鼠及其早期预留

只向第一条链提供三个目标对象。完整基族在第二条链中选取，
用它识别第一条链预留时已由初段唯一确定的缺失鼠。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ η τ S T s n ν B p : M.Domain} {Ψ : List Lr_formula}

/-- σ 是第二次逆坍塌，j 是早期壳的逆坍塌，p 是最终壳的逆坍塌。 -/
structure Dj_mouse_sync_m (k : M.Models KP) (ω η τ S T s n ν B p : M.Domain)
    (Φ : List Lr_formula) (E : List M.Domain) where
  A : M.Domain
  σ : M.Domain
  u : M.Domain
  j : M.Domain
  P : M.Domain
  θ : M.Domain
  R : M.Domain
  t : M.Domain
  l : M.Domain
  O : M.Domain
  map : Lr_map_d k ω A σ Φ
  inverse : Lr_inverse_d k P u j
  hit : ∀ x ∈ E, ∃ y, Rd_entry_d y x σ
  hull : Rd_entry_d u B σ
  height : Rd_entry_d θ η σ
  base : Rd_entry_d R S σ
  seed : Rd_entry_d t s σ
  step : Rd_entry_d l n σ
  first : Dj_first_d k ω θ R t
  index : Rd_entry_d θ τ j
  pool : Rd_entry_d R T j
  pos : Rd_entry_d l ν j
  commute : ∀ ⦃x z⦄, Rd_entry_d x z j → ∃ y, Rd_entry_d x y σ ∧ Rd_entry_d y z p
  reserve : Dj_mouse_reserve_d k ω τ T ν u j O
  reach : ∀ y, M.mem y O → ∃ x, Rd_entry_d x y p
  projected : ∀ f, Dj_projected_line_d k ω τ T ν j f → ∃ x, Rd_entry_d x f p
  line : ∀ f, Dj_critical_line_d k ω τ T j f → ∃ x, Rd_entry_d x f p

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_prepared_d.mouse_sync_l (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (top : Lr_map_d k ω B p Ψ) (prep : Dj_prepared_d k ω μ B p)
    (lim : M.IsLimitOrdinal η) (front : Dj_front_d k ω η S) (first : Dj_first_d k ω η S s)
    (et : Rd_entry_d η τ p) (st : Rd_entry_d S T p) (nv : Rd_entry_d n ν p)
    (Φ : List Lr_formula) (E : List M.Domain) :
    Nonempty (Dj_mouse_sync_m k ω η τ S T s n ν B p Φ E) := by
  let a : Lr_formula := ⟨3,dj_basis_layers_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩
  let b : Lr_formula := ⟨4,dj_first_m .newest (.bound 1) (.bound 2) (.bound 3),by simp -implicitDefEqProofs⟩
  obtain_dep ⟨Q,basis⟩ := dj_basis_exists_l C hw lim.1
  let F := [η,S,s,n,Q]
  obtain_dep ⟨A,σ,u,j,P,m,_,ub,inv,all,comp,task⟩ :=
    prep.sync_l C hw wm reg top (a :: b :: Φ) (F ++ E)
  have key x (hx : x ∈ F) := all x (List.mem_append_left _ hx)
  obtain_dep ⟨θ,te⟩ := key η (by simp [F])
  obtain_dep ⟨R,rs⟩ := key S (by simp [F])
  obtain_dep ⟨t,ts⟩ := key s (by simp [F])
  obtain_dep ⟨l,ln⟩ := key n (by simp [F])
  obtain_dep ⟨D,dq⟩ := key Q (by simp [F])
  have early := first.pull_l C hw m (show a ∈ a :: b :: Φ from List.mem_cons_self ..)
    (show b ∈ a :: b :: Φ from List.mem_cons_of_mem _ (List.mem_cons_self ..))
    lim basis (fun x hx => (basis x).mpr (front x hx).1) te dq rs ts
  have join {x y z} (xy : Rd_entry_d x y σ) (yz : Rd_entry_d y z p) :=
    (comp x z).mpr ⟨(m.mem_l Z hw xy ub).mpr (top.src_l yz),y,xy,yz⟩
  have atP {x y} (xy : Rd_entry_d x y j) := inv.2.1.1.output_mem_of_pairMember xy
  obtain_dep ⟨_,⟨_,O,_,res,_,sub,seq,proj⟩,got⟩ := task τ (atP (join te et)) T (atP (join rs st)) ν (atP (join ln nv))
  have thin := m.small_l (Ψ := Φ) (fun _ h => List.mem_cons_of_mem a (List.mem_cons_of_mem b h))
  exact ⟨⟨A,σ,u,j,P,θ,R,t,l,O,thin,inv,fun x hx => all x (List.mem_append_right _ hx),ub,te,rs,ts,ln,
    early,join te et,join rs st,join ln nv,fun x z xz => ((comp x z).mp xz).2,res,
    fun y hy => got y (sub y hy),fun f hf => got f (proj f hf),fun f hf => got f (seq f hf)⟩⟩

end YesMetaZFC.SetTheory.InnerModel
