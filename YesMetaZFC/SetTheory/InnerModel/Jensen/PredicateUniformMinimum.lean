import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformWindow

/-! # 首个成功码的选取
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S f i x y a b A V n z h D p v w α : M.Domain}
variable {β E B T U W N σ κ θ K O : M.Domain}

variable {g : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}

variable (e : Extensional M) in
set_predicate Rk_win_d / rk_win_m (O N E T V S a) in M using e :=
  ⟪a ∈ V ∧ Rk_pass_d(O,N,E,T,V,a) ∧
    ∀ y ∈ V, rd_entry0_sat_l(y,a,S) → ¬ Rk_pass_d(O,N,E,T,V,y)⟫

theoremₛ rk_win_delta_l {n} (O N E T V S a : Term n) : (rk_win_m O N E T V S a).IsDelta0 :=
  .conj (.mem ..) (.conj (rk_pass_delta_l ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (rk_pass_delta_l ..)))))

/-- 在一个有序初段中，按四张判定表取第一个成功码。 -/
def Rk_pick_d (l : M.Models KP) (ω c X A σ : M.Domain) (g : Ru_kind M)
    (Φ Ψ : M.Domain → M.Domain → Prop) (a x : M.Domain) : Prop :=
  ∃ κ, M.mem κ X ∧ ∃ f, M.mem f X ∧ ∃ S, M.mem S X ∧ ∃ V, M.mem V X ∧ ∃ p, M.mem p X ∧
  ∃ T, M.mem T X ∧ ∃ E, M.mem E X ∧ ∃ N, M.mem N X ∧ ∃ O, M.mem O X ∧
    (Rs_segment_d A V S ∧ Rk_domain_d ω V κ) ∧
    (KPair_d M p V x ∧ Rk_win_d O N E T V S a) ∧ Rk_data_d l ω c X σ g Φ Ψ O N E T V p f κ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (prior : Rk_prev_d k ω c X θ D g)
include prior
variable (name : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d hs (n := 2) (fun v => Ψ (v 0) (v 1)))
include name
variable (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D σ)
include ht layer matrix

theoremₛ Rk_prev_d.pick_l (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1))) :
    Rg_def_d hs D σ (n := 2) (fun v => Rk_pick_d k ω c X A σ g Φ Ψ (v 0) (v 1)) := by
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have wx := sub _ ((height _).mp layer.wide).1
  have guard' : Rs_def_d hs (n := 11) (fun v => KPair_d M (v 4) (v 5) (v 10) ∧
      Rk_win_d (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 9)) :=
    rs_delta_l Z hs (ja_value_trans_l K lx) envₛ[ω] (by rowₛ)
      (set! (O N E T p V S _ _ a x _) ⟪⌜kpair0_m⌝ₚ(p,V,x) ∧ ⌜rk_win_m⌝ₚ(O,N,E,T,V,S,a)⟫)
      (.conj (kpair0_delta_l ..) (rk_win_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l Z.1 ..) (rk_win_sat_l Z.1 ..)))
  let cols : Fin 8 → Fin 11 := fun i => [0,1,2,3,5,4,7,8].get i
  let args : Fin 3 → Fin 11 := fun i => [5,6,8].get i
  have data := (prior.data_l Z hw oa lx hs cl name matrix ht layer).reindex_l cols
  have order := (rk_window_l Z oa lx hs old wx).reindex_l args
  have cert := order.guard_l (guard'.guard_l data)
  exact cert.exists_l.exists_l.exists_l.exists_l.exists_l.exists_l.exists_l.exists_l.exists_l

/-- 一个初段含有成功码，就能在其中选出首个成功码，并将全部核验资料收回载体。 -/
theoremₛ Rk_prev_d.pick_exists_l (lim : M.IsLimitOrdinal β) (lu : Ja_value_d A β U)
    (hu : Ra_height_d σ U) (ux : M.MemberSubset U X) (xx : M.mem x X) (au : M.mem a U)
    (good : Rk_success_d X D σ Φ Ψ x a w) :
    ∃ b, M.mem b X ∧ Rk_pick_d k ω c X A σ g Φ Ψ b x := by
  have tr := ja_value_trans_l K lx
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  haveₛ⟨V,S,κ,f,vx,sx,ks,fx,av,seg,dom,inj⟩ := rk_domain_l Z hw oa lx lim lu hu ux au
  have kx := ux _ ((hu _).mp ks).1
  haveₛ⟨p,px,pair⟩ := cl.1.pair_l k vx xx
  haveₛ⟨O,N,E,T,ox,nx,ex,tx,data⟩ := prior.data_exists_l Z hw oa lx hs cl name matrix ht layer px fx ks inj
  haveₛ⟨b,ob,ord⟩ := id seg
  have coh := ra_order_coherence_l K ob ord
  have pass := data.pass_l Z hw ot layer.theory prior coh.1 dom.1 dom.2.1 vx tr xx pair dom.2.2 av
  obtainₛ W,read := ⟪y ∈ V | Rk_pass_d(O,N,E,T,V,y)⟫
  have wo := coh.2.1
  haveₛ⟨y,yw,least⟩ := wo.least W (fun _ h => ((read _).mp h).1) ⟨a,(read _).mpr ⟨av,pass.mpr ⟨w,good⟩⟩⟩
  haveₛ⟨yv,yes⟩ := (read y).mp yw
  refine ⟨y,tr _ vx _ yv,κ,kx,f,fx,S,sx,V,vx,p,px,T,tx,E,ex,N,nx,O,ox,
    ⟨seg,dom⟩,⟨pair,yv,yes,?_⟩,data⟩
  intro z zv zy ok
  rcases (least z ((read z).mpr ⟨zv,ok⟩)).imp_left (Z.1.eq_of_same_members y z) with eq | lt
  · exact wo.linear.2.1.1 z zv (eq ▸ zy)
  exact wo.linear.2.1.1 z zv (wo.linear.2.1.2 z zv y yv z zv zy lt)

end YesMetaZFC.SetTheory.InnerModel
