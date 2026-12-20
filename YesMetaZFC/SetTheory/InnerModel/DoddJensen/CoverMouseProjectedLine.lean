import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseLine
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseCatalogImage

/-! # 从早期预留读回整条坍塌临界列

第二条反射链只需携带序列本身。两个内部有限推导证书压下去后仍能在
背景核验，故第一条链已把逐点像作为单个对象放进最终壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ η τ S T s n B p c f : M.Domain} {Ψ : List Lr_formula}

local_alias "projected" => (⟨4,dj_projected_seq_m .newest (.bound 1) (.bound 2) (.bound 3),
  by simp -implicitDefEqProofs⟩ : Lr_formula)

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

private theoremₛ Dj_mouse_sync_m.projected_image_l {E : List M.Domain} {c₀}
    (hw : M.IsOmega ω) (nw : M.mem n ω) (q : Dj_mouse_sync_m k ω η τ S T s n n B p [projected] E)
    (cc : Rd_entry_d c₀ c q.σ) (seq : Dj_projected_seq_d k ω s n c) (fn : Fn0_d ω η c)
    (ff : Fn0_d ω τ f) (read : ∀ ⦃i a b⦄, Rd_entry_d i a c → Rd_entry_d a b p → Rd_entry_d i b f) :
    Dj_projected_line_d k ω τ T n q.j f := by
  have m := q.map
  let N := rt_model_l q.A m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let o : N.Domain := ⟨ω,m.omega⟩
  let t : N.Domain := ⟨q.t,m.src_l q.seed⟩
  let u : N.Domain := ⟨q.l,m.src_l q.step⟩
  let v : N.Domain := ⟨c₀,m.src_l cc⟩
  let ρ : Env N 4 := ⟨fun i => [o,t,u,v].get i,fun _ => o⟩
  let ξ : Env M 4 := ⟨fun i => [ω,s,n,c].get i,fun _ => ω⟩
  have eq := m.sat_l Z hw (show projected ∈ [projected] from List.mem_singleton.mpr rfl) ρ ξ
    (Fin.cases (m.omega_l Z hw) (Fin.cases q.seed (Fin.cases q.step (Fin.cases cc fun i => i.elim0))))
  have back : Dj_projected_seq_d l o t u v := (dj_projected_seq_sat_l l l.1 ρ .newest (.bound 1) (.bound 2)
    (.bound 3)).mp (eq.mpr ((dj_projected_seq_sat_l k Z.1 ξ .newest (.bound 1) (.bound 2) (.bound 3)).mpr seq))
  obtain_dep ⟨d,X,U,b,A,J,D,a,C,move,col,aa,cat,enum⟩ := back.image_l Z m.trans m.ne_l l hw
  have lw := (m.mem_l Z hw q.step (m.omega_l Z hw)).mpr nw
  refine ⟨a,ff,q.θ,b,A,J,D,⟨q.R,q.t,q.l,lw,d,X,U,q.index,q.pool,q.pos,q.first,move,col⟩,
    aa,C,cat,?_⟩
  intro i iw
  obtain_dep ⟨z,x,g,iz,ix,order⟩ := enum i iw
  have xa := (rd_entry_transitive_l m.trans (m.src_l cc) ix).2
  obtain_dep ⟨y,xy⟩ := m.value_l xa
  have iy := (m.entry_l Z hw (lr_natural_l Z hw m i iw) xy cc).mp ix
  have low := (m.mem_l Z hw xy q.height).mpr (fn.bound_l iy).2
  obtain_dep ⟨w,_,xw⟩ := q.inverse.2.1.1.2.2 x
    (q.inverse.1 q.θ (q.inverse.2.1.1.input_mem_of_pairMember q.index) x low)
  obtain_dep ⟨y',xy',yw⟩ := q.commute xw
  obtain rfl := m.unique_l xy' xy
  have hit := read iy yw
  exact ⟨z,x,low,w,(ff.bound_l hit).2,g,iz,order,xw,hit⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_prepared_d.projected_sequence_l (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal I μ) (top : Lr_map_d k ω B p Ψ) (prep : Dj_prepared_d k ω μ B p)
    (lim : M.IsLimitOrdinal η) (front : Dj_front_d k ω η S) (first : Dj_first_d k ω η S s)
    (et : Rd_entry_d η τ p) (st : Rd_entry_d S T p) (nw : M.mem n ω)
    (seq : Dj_projected_seq_d k ω s n c) (fn : Fn0_d ω η c) : M.mem c B := by
  obtain_dep ⟨f,ff,read,back⟩ := lr_line_l Z hw top et fn
  obtain ⟨q⟩ := prep.mouse_sync_l C hw wm reg top lim front first et st
    (lr_natural_l Z hw top n nw) [projected] [c]
  obtain_dep ⟨c₀,cc⟩ := q.hit c (List.mem_singleton.mpr rfl)
  exact back (q.projected f (q.projected_image_l Z hw nw cc seq fn ff read))

end YesMetaZFC.SetTheory.InnerModel
