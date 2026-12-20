import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseSync
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 同步前 ω 个临界点的整条序列

先在第二壳中认出每个有限站。早期预留把复合图上的整条临界列送入最终壳，
再以自然数固定性和函数单值性读回原列。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ η τ S T s B p c f : M.Domain} {Ψ : List Lr_formula}

variable (k : M.Models KP) in
set_predicate Dj_critical_seq_d / dj_critical_seq_m (ω s c) in M using k,k.1 :=
  ⟪∃ D X U, Rd_triple_d(s,D,X,U) ∧
    ∀ i ∈ ω, ∃ a Y V, Dj_iterate_d(D,X,U,i,a,Y,V) ∧ rd_entry0_sat_l(i,a,c)⟫

local_alias "roll" => (⟨3,dj_critical_seq_m .newest (.bound 1) (.bound 2),
  by simp -implicitDefEqProofs⟩ : Lr_formula)

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (top : Lr_map_d k ω B p Ψ)
include hw top

theoremₛ lr_natural_l : ∀ i, M.mem i ω → Rd_entry_d i i p := by
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := top.graph
  exact map.natural_l Z hw top.trans tr src dst top.omega

/-- 把各值送到 τ。若所得图被 p 命中，则原图本身属于 B。 -/
theoremₛ lr_line_l (et : Rd_entry_d η τ p) (fn : Fn0_d ω η c) :
    ∃ f, Fn0_d ω τ f ∧ (∀ ⦃i a b⦄, Rd_entry_d i a c → Rd_entry_d a b p → Rd_entry_d i b f) ∧
      ((∃ u, Rd_entry_d u f p) → M.mem c B) := by
  obtainₛ (point) f,ff,read := ⟪i ∈ ω ↦ b ∈ τ | ∃ a, rd_entry0_sat_l(i,a,c) ∧ rd_entry0_sat_l(a,b,p)⟫ using I
  case value =>
    intro i iw
    obtain_dep ⟨a,ae,ia⟩ := fn.2.1 i iw
    obtain_dep ⟨b,ab⟩ := top.value_l (top.trans η (top.src_l et) a ae)
    refine ⟨b,(top.mem_l Z hw ab et).mp ae,⟨a,ia,ab⟩,?_⟩
    rintro d ⟨a',ia',ad⟩
    obtain rfl := (fn0_function_l k fn).1.2 i a' a ia' ia
    exact top.unique_l ab ad
  refine ⟨f,fn0_of_function_l k ff,fun i a b ia ab => (read i b).mpr ⟨(fn.bound_l ia).1,a,ia,ab⟩,?_⟩
  rintro ⟨u,uf⟩
  have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (cl : φ.FreeClosed) := top.delta_l Z hw φ cl d
  have ug : Fn0_d ω η u := by
    transferₛ from (fn0_of_function_l k ff) via delta using [top.omega_l Z hw,et,uf] reading fn0_sat_l
  have eq : c = u := by
    apply fn.ext_l Z.1 ug
    intro i iw
    obtain_dep ⟨a,ae,ia⟩ := fn.2.1 i iw
    obtain_dep ⟨b,ab⟩ := top.value_l (top.trans η (top.src_l et) a ae)
    exact ⟨a,ia,(top.entry_l Z hw (lr_natural_l Z hw top i iw) ab uf).mpr ((read i b).mpr ⟨iw,a,ia,ab⟩)⟩
  exact eq.symm ▸ top.src_l uf

omit top in
private theoremₛ Dj_mouse_sync_m.line_image_l {F : List M.Domain} {c₀}
    (q : Dj_mouse_sync_m k ω η τ S T s η τ B p [roll] F)
    (cc : Rd_entry_d c₀ c q.σ) (seq : Dj_critical_seq_d k ω s c) (fn : Fn0_d ω η c)
    (ff : Fn0_d ω τ f) (read : ∀ ⦃i a b⦄, Rd_entry_d i a c → Rd_entry_d a b p → Rd_entry_d i b f) :
    Dj_critical_line_d k ω τ T q.j f := by
  have m := q.map
  let N := rt_model_l q.A m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let o : N.Domain := ⟨ω,m.omega⟩
  let t : N.Domain := ⟨q.t,m.src_l q.seed⟩
  let u : N.Domain := ⟨c₀,m.src_l cc⟩
  let ρ : Env N 3 := ⟨Fin.cases o (Fin.cases t (fun _ => u)),fun _ => o⟩
  let ξ : Env M 3 := ⟨Fin.cases ω (Fin.cases s (fun _ => c)),fun _ => ω⟩
  have eq := m.sat_l Z hw (show roll ∈ [roll] from List.mem_singleton.mpr rfl) ρ ξ
    (Fin.cases (m.omega_l Z hw) (Fin.cases q.seed (fun _ => cc)))
  have back : Dj_critical_seq_d l o t u := (dj_critical_seq_sat_l l ρ .newest (.bound 1) (.bound 2)).mp
    (eq.mpr ((dj_critical_seq_sat_l k ξ .newest (.bound 1) (.bound 2)).mpr seq))
  obtain_dep ⟨D,X,U,code,all⟩ := back
  refine ⟨ff,q.θ,q.R,q.t,D.val,X.val,U.val,q.index,q.pool,q.first,rt_triple_image_l m.trans m.ne_l code,?_⟩
  intro i iw
  let v : N.Domain := ⟨i,m.trans ω m.omega i iw⟩
  obtain_dep ⟨a,Y,V,run,ia⟩ := all v iw
  let e : N.Domain → M.Domain := Subtype.val
  have outer := run.image_l l k e (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l)
  obtain_dep ⟨α,L,Q,G,K,H,_,_,step,h,at',_⟩ := outer
  have ic := (rt_entry_l m.trans m.ne_l Z.1 v a u).mp ia
  obtain_dep ⟨b,ab⟩ := m.value_l a.property
  have ib := (m.entry_l Z hw (lr_natural_l Z hw m i iw) ab cc).mp ic
  have low := (m.mem_l Z hw ab q.height).mpr (fn.bound_l ib).2
  obtain_dep ⟨r,_,ar⟩ := q.inverse.2.1.1.2.2 a.val
    (q.inverse.1 q.θ (q.inverse.2.1.1.input_mem_of_pairMember q.index) a.val low)
  obtain_dep ⟨b',ab',br⟩ := q.commute ar
  obtain rfl := m.unique_l ab' ab
  have ir := read ib br
  exact ⟨a.val,low,r,(ff.bound_l ir).2,⟨α,L,Q,G,K,H,step,h,at'⟩,ar,ir⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_prepared_d.critical_sequence_l (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal I μ) (top : Lr_map_d k ω B p Ψ) (prep : Dj_prepared_d k ω μ B p)
    (lim : M.IsLimitOrdinal η) (front : Dj_front_d k ω η S) (first : Dj_first_d k ω η S s)
    (et : Rd_entry_d η τ p) (st : Rd_entry_d S T p)
    (seq : Dj_critical_seq_d k ω s c) (fn : Fn0_d ω η c) : M.mem c B := by
  obtain_dep ⟨f,ff,read,back⟩ := lr_line_l Z hw top et fn
  obtain ⟨q⟩ := prep.mouse_sync_l C hw wm reg top lim front first et st et [roll] [c]
  obtain_dep ⟨c₀,cc⟩ := q.hit c (List.mem_singleton.mpr rfl)
  exact back (q.line f (q.line_image_l Z hw cc seq fn ff read))

end YesMetaZFC.SetTheory.InnerModel
