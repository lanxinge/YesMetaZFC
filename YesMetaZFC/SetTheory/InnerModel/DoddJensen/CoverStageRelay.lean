import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageSheet
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryClosed

/-! # 同一反射公式中，任一真实小列可由一步共同迭代读出

不假设原逆坍塌是迭代嵌入。只在每个有界编号段上找一张真正的
迭代历史，保留该段每个像的一个更早投影时刻。反射后这些时刻
以及更早的所有临界点都严格小于 κ。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ X Y B j R e f G H γ : M.Domain}
  {Φ : List Lr_formula}

variable (p : Extensional M) in
set_predicate Dj_arrival_d / dj_arrival_m (δ G i y) in M using p :=
  ⟪∃ q x, It_map_d(G,i,δ,q) ∧ rd_entry0_sat_l(x,y,q)⟫

variable (p : M.Models KP) in
set_predicate Dj_relay_d / dj_relay_m (δ Y e γ G H) in M using p, p.1 :=
  ⟪(∃ D T U α L Q V, Dj_history0_d(D,T,U,α,L,Q,G,H,V) ∧ rd_entry0_sat_l(δ,δ,H)) ∧
    (∀ i ∈ δ, ∃ a ∈ δ, rd_entry0_sat_l(i,a,H) ∧ i ⊆ a) ∧
    ∀ y ∈ Y, ∀ t ∈ γ, rd_entry0_sat_l(y,t,e) → ∃ i ∈ δ, Dj_arrival_d(δ,G,i,y)⟫

variable (p : M.Models KP) in
set_predicate Dj_relays_d / dj_relays_m (δ Y e) in M using p :=
  ⟪∀ γ ∈ δ, ∃ G H, Dj_relay_d(δ,Y,e,γ,G,H)⟫

noncomputable def dj_relay_tests : List Lr_formula :=
  [⟨3,dj_relays_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩,
   ⟨6,dj_relay_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5),
     by simp -implicitDefEqProofs⟩,
   ⟨4,dj_arrival_m .newest (.bound 1) (.bound 2) (.bound 3),by simp -implicitDefEqProofs⟩]

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_history_d.relay_l {D T U α L Q V W c S A}
    (h : Dj_history_d k D T U α L Q G H V)
    (it : Dj_iterable_d k D T U) (lim : M.IsLimitOrdinal δ)
    (at' : Dj_at_d Q H V δ δ A W c S)
    (cap : ∀ y, M.mem y Y → ∀ t, M.mem t γ → Rd_entry_d y t e → M.mem y A) :
    Dj_relay_d k δ Y e γ G H := by
  refine ⟨⟨D,T,U,α,L,Q,V,(dj_history0_iff_l k).mpr h,at'.1⟩,?_,?_⟩
  · intro i id'
    have da := (h.index_domain δ).mpr ⟨δ,at'.1⟩
    obtain_dep ⟨a,ia⟩ := (h.index_domain i).mp (h.diagram.order.ordinal.transitive _ da _ id')
    exact ⟨a,h.index_lt_l Z id' ia at'.1,ia,h.index_bound_l Z it ia⟩
  · intro y yy t tg yt
    obtain_dep ⟨i,q,x,id',iq,xy⟩ := h.lift_l Z lim at' (cap y yy t tg yt)
    exact ⟨i,id',q,x,iq,xy⟩

variable (hw : M.IsOmega ω) (g : Dj_hull_map_d k ω μ δ κ B j Φ)
include hw g

/-- 原像编号段中的全部对象同时来自 κ 以前。这里只读到达时刻，不将
源壳中的任意迭代性断言外推。 -/
theoremₛ Dj_hull_map_d.relay_l
    (read : ∀ p, p ∈ dj_relay_tests → p ∈ Φ)
    (xy : Rd_entry_d X Y j) (fe : Rd_entry_d f e j)
    (relays : Dj_relays_d k δ Y e) (gk : M.mem γ κ) :
    ∃ D T U α L Q G H V, Dj_history_d k D T U α L Q G H V ∧
      Rd_entry_d δ δ H ∧ Rd_entry_d κ κ H ∧
      ∀ x, M.mem x X → ∀ t, M.mem t γ → Rd_entry_d x t f →
        ∀ y, Rd_entry_d x y j → ∃ i, M.mem i κ ∧ Dj_arrival_d δ G i y := by
  let m := g.toLr_map_d
  let N := rt_model_l B m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let a : N.Domain := ⟨κ,m.src_l g.move⟩
  let b : N.Domain := ⟨X,m.src_l xy⟩
  let c : N.Domain := ⟨f,m.src_l fe⟩
  let d : N.Domain := ⟨γ,m.src_l (g.fixed γ gk)⟩
  let ρ : Env N 3 := ⟨fun i => [a,b,c].get i,fun _ => a⟩
  let σ : Env M 3 := ⟨fun i => [δ,Y,e].get i,fun _ => δ⟩
  have eq := m.sat_l Z hw (read _ (.head _)) ρ σ
    (Fin.cases g.move (Fin.cases xy (Fin.cases fe (fun i => i.elim0))))
  have lo : Dj_relays_d l a b c :=
    (dj_relays_sat_l l ρ .newest (.bound 1) (.bound 2)).mp
      (eq.mpr ((dj_relays_sat_l k σ .newest (.bound 1) (.bound 2)).mpr relays))
  obtain_dep ⟨u,v,step⟩ := lo d gk
  obtain_dep ⟨G,ug⟩ := m.value_l u.property
  obtain_dep ⟨H,vh⟩ := m.value_l v.property
  let τ : Env N 6 := ⟨fun i => [a,b,c,d,u,v].get i,fun _ => a⟩
  let υ : Env M 6 := ⟨fun i => [δ,Y,e,γ,G,H].get i,fun _ => δ⟩
  have eq' := m.sat_l Z hw (read _ (.tail _ (.head _))) τ υ
    (Fin.cases g.move (Fin.cases xy (Fin.cases fe (Fin.cases (g.fixed γ gk)
      (Fin.cases ug (Fin.cases vh (fun i => i.elim0)))))))
  have high : Dj_relay_d k δ Y e γ G H :=
    (dj_relay_sat_l k υ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
      (eq'.mp ((dj_relay_sat_l l τ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr step))
  obtain_dep ⟨D,T,U,α,L,Q,V,h,dd⟩ := high.1
  have hist := (dj_history0_iff_l k).mp h
  have entry {s t r : N.Domain} : Rd_entry_d s t r ↔ Rd_entry_d s.val t.val r.val :=
    image_entry_iff_l (M := N) (N := M) (Subtype.val : N.Domain → M.Domain) (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l)
      (KP.exists_pair l) k.1 s t r
  have prior i (ik : M.mem i κ) : ∃ z, M.mem z κ ∧ Rd_entry_d i z H ∧ M.MemberSubset i z := by
    let s : N.Domain := ⟨i,m.src_l (g.fixed i ik)⟩
    obtain_dep ⟨z,zk,iz,sub⟩ := step.2.1 s ik
    have fix := g.fixed z.val zk
    exact ⟨z.val,zk,(m.entry_l Z hw (g.fixed i ik) fix vh).mp (entry.mp iz),
      KP.kp_sub_image_l Subtype.val (rt_model_full_l m.trans m.ne_l) sub⟩
  have da := (hist.index_domain δ).mpr ⟨δ,dd⟩
  obtain_dep ⟨w,kw⟩ := (hist.index_domain κ).mp (hist.diagram.order.ordinal.transitive _ da _ g.upper)
  have same : w = κ := by
    apply Z.1.eq_of_same_members
    intro t
    rw [hist.index_limit_l Z g.limit kw t]
    constructor
    · rintro ⟨i,z,ik,iz,tz⟩
      obtain_dep ⟨p,pk,ip,_⟩ := prior i ik
      obtain rfl := hist.index_function.2 _ _ _ iz ip
      exact g.limit.1.transitive _ pk _ tz
    · intro tk
      obtain_dep ⟨i,ik,ti⟩ := g.limit.2.2 t tk
      obtain_dep ⟨z,_,iz,sub⟩ := prior i ik
      exact ⟨i,z,ik,iz,sub t ti⟩
  refine ⟨D,T,U,α,L,Q,G,H,V,hist,dd,same ▸ kw,?_⟩
  intro x xx t tg xt y xj
  let r : N.Domain := ⟨x,m.src_l xj⟩
  let n : N.Domain := ⟨t,m.src_l (g.fixed t (g.limit.1.transitive _ gk _ tg))⟩
  obtain_dep ⟨i,ik,from_i⟩ := step.2.2 r xx n tg (entry.mpr xt)
  let ρ' : Env N 4 := ⟨fun m => [a,u,i,r].get m,fun _ => a⟩
  let σ' : Env M 4 := ⟨fun m => [δ,G,i.val,y].get m,fun _ => δ⟩
  have law := m.sat_l Z hw (read _ (.tail _ (.tail _ (.head _)))) ρ' σ'
    (Fin.cases g.move (Fin.cases ug (Fin.cases (g.fixed i.val ik) (Fin.cases xj (fun i => i.elim0)))))
  exact ⟨i.val,ik,(dj_arrival_sat_l Z.1 σ' .newest (.bound 1) (.bound 2) (.bound 3)).mp
    (law.mp ((dj_arrival_sat_l l.1 ρ' .newest (.bound 1) (.bound 2) (.bound 3)).mpr from_i))⟩

end YesMetaZFC.SetTheory.InnerModel
