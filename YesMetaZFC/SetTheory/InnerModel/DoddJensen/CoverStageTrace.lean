import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWideClub

/-! # 派生测度在共同层的原像上正好是可数完备的 club 迹

用与逆坍塌相同的一张图反射“每一成员包含一条 club”。存在见证先在
源模型中取得，得到的是真正的内部集合，因而可逐项再取像。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A X U V W : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw g

theoremₛ Dj_lift_d.club_trace_l
    (read : (⟨2,dj_club_positive_m .newest (.bound 1),by simp -implicitDefEqProofs⟩ :
      Lr_formula) ∈ Φ)
    (pos : Dj_club_positive_d δ V) (wv : Rd_entry_d W V j)
    (sf : Ed_filter_d I j κ κ U) (st : Dj_stage_d κ X W) (sub : M.MemberSubset W X) :
    Dj_club_positive_d κ W ∧ Ra_cut_d U X W := by
  have m := g.toLr_map_d
  let N := rt_model_l B m.ne_l
  let d : N.Domain := ⟨κ,m.src_l g.move⟩
  let w : N.Domain := ⟨W,m.src_l wv⟩
  let ρ : Env N 2 := ⟨Fin.cases d (fun _ => w),fun _ => d⟩
  let σ : Env M 2 := ⟨Fin.cases δ (fun _ => V),fun _ => δ⟩
  have eq := m.sat_l Z hw read ρ σ (Fin.cases g.move (fun _ => wv))
  have old : Dj_club_positive_d d w := (dj_club_positive_sat_l ρ .newest (.bound 1)).mp
    (eq.mpr ((dj_club_positive_sat_l σ .newest (.bound 1)).mpr pos))
  have pull {x} (xw : M.mem x W) :
      (∃ H, Oc_club_d κ H ∧ M.MemberSubset H x) ∧ M.mem x U := by
    let a : N.Domain := ⟨x,m.trans W (m.src_l wv) x xw⟩
    obtain_dep ⟨c,hc,ca⟩ := old a xw
    let θ : Env N 2 := ⟨Fin.cases d (fun _ => c),fun _ => d⟩
    let env (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
    have club : Oc_club_d κ c.val := (oc_club_sat_l (env κ c.val) .newest (.bound 1)).mp
      ((delta0_image_l (Subtype.val : N.Domain → M.Domain) (fun _ _ h => Subtype.ext h)
        (rt_model_full_l m.trans m.ne_l) (oc_club_delta_l (.newest : Term 2) (.bound 1)) θ).mp
        ((oc_club_sat_l θ .newest (.bound 1)).mpr hc))
    have cx : M.MemberSubset c.val x := fun z zc => ca ⟨z,m.trans c.val c.property z zc⟩ zc
    obtain_dep ⟨y,xy⟩ := m.value_l a.property
    obtain_dep ⟨H,ch⟩ := m.value_l c.property
    have up := m.delta_l Z hw (oc_club_m (.newest : Term 2) (.bound 1))
      (by simp -implicitDefEqProofs) (oc_club_delta_l ..) (env κ c.val) (env δ H)
      (Fin.cases g.move (fun _ => ch))
    have hH := (oc_club_sat_l (env δ H) .newest (.bound 1)).mp
      (up.mp ((oc_club_sat_l (env κ c.val) .newest (.bound 1)).mpr club))
    have val := m.delta_l Z hw (Formula.subset (.newest : Term 2) (.bound 1))
      (by simp -implicitDefEqProofs) (.atom ..) (env c.val x) (env H y) (Fin.cases ch (fun _ => xy))
    simp only [Formula.satisfies_subset_iff] at val
    exact ⟨⟨c.val,club,cx⟩,(sf x).mpr
      ⟨st.ultra.base.1 x xw,y,xy,val.mp cx κ (g.club_mem_l Z hw hH ch)⟩⟩
  refine ⟨fun _ xw => (pull xw).1, fun x xw => ⟨sub x xw,(pull xw).2⟩,?_⟩
  intro x xx xu
  obtain_dep ⟨xk,y,xy,ky⟩ := (sf x).mp xu
  obtain_dep ⟨i,oi,lev⟩ := st.level
  obtain_dep ⟨s,sx,diff⟩ := (ja_value_closed_l (ZF.models_kpi_l Z) oi lev).1.exists_l
    k .diff st.index xx st.index
  rcases st.ultra.decides x s xx xk sx diff with xw | sw
  · exact xw
  obtain_dep ⟨_,t,zt,kt⟩ := (sf s).mp (pull sw).2
  let φ : Formula 1 2 := .forallMem .newest (.neg (.mem .newest (.bound 2)))
  let pairEnv (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  have dis a b : Formula.satisfies (pairEnv a b) φ ↔ ∀ z, M.mem z a → ¬ M.mem z b := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    rfl
  have tr := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.forallMem _ (.neg (.mem ..)))
    (pairEnv s x) (pairEnv t y) (Fin.cases zt (fun _ => xy))
  exact ((dis t y).mp (tr.mp ((dis s x).mpr fun z zs => ((diff z).mp zs).2)) κ kt ky).elim

end YesMetaZFC.SetTheory.InnerModel
