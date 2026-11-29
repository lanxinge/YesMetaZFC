import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadProjection

/-! # 坏壳投影命中原全阵列的准确行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原全泛型中用同一行的预稠密性，取得真实加强和该行的原名字。
    结论使用第二类预算中同一个平稳交力迫句。 -/
theorem co_lcoll_bad_projection_hit_l {ω κ η V b B R A n F p σ : M.Domain}
    (ord : Cond_order_d M B R B) {G : M.Domain → Prop} (g : Generic_d M B R B G)
    (bg : G b) (pg : G p)
    (e : M.Domain → (extension_l M Z B R B G).Domain)
    (ev : ∀ a s, Check_d M b a s → Qval_d M B R B G s (e a))
    (array : Ns_nice_array_d I ω κ η V b B R A) (row : Rd_entry_d n F A)
    {H D f T : (extension_l M Z B R B G).Domain}
    (proj : Co_bad_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l ord Z g))) (e κ) H D f T)
    (value : Qval_d M B R B G σ T) :
    ∃ c τ β q, Check_d M b κ c ∧ M.mem β η ∧ Rd_entry_d β τ F ∧ Lcoll_nice_sub_d M b κ B τ ∧
      M.mem τ V ∧ G q ∧ Below_d M B R B q p ∧
      Forces_d M B R B (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
        ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => B⟩ q := by
  let E := extension_l M Z B R B G
  obtain ⟨_,_,nice,c,t,ck,nt,force⟩ := array.2.2.2.2 n F row
  have bB := (g.proper b bg).1
  have tn := ns_nice_fam_name_name_l Z bB (fun β τ _ h => (nice β τ h).1) nt
  obtain ⟨X,vX⟩ := name_value_l (U := G) (R := R) (z := B) tn
  let ξ : Env E 2 := ⟨Fin.cases (e κ) (fun _ => X),fun _ => X⟩
  have st := (forcing_closed_truth_l Z ord g _ (ns_predense_fam_m_freeClosed _ _ rfl rfl)
    _ ξ (Fin.cases (ev _ _ ck) (fun _ => vX))).mp ⟨b,bg,force⟩
  have pred := (ns_predense_fam_sat_l ξ (.bound 0) (.bound 1)).mp st
  obtain ⟨Y,S,YS,s,subT,subY⟩ := pred.2 T proj.2.1.1 proj.2.1
  obtain ⟨β,τ,βη,βτ,vY⟩ := (ns_nice_fam_name_val_l ord Z g bg nt vX Y).mp YS
  let φ : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := ns_inter_stat_closed_l _ _ _ rfl rfl rfl
  let ρ : Env M 3 := ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => B⟩
  let ζ : Env E 3 := ⟨Fin.cases (e κ) (Fin.cases T (fun _ => Y)),fun _ => T⟩
  obtain ⟨q,qg,qf⟩ := (forcing_closed_truth_l Z ord g φ closed ρ ζ
    (Fin.cases (ev _ _ ck) (Fin.cases value (fun _ => vY)))).mpr
    ((ns_inter_stat_sat_l ζ (.bound 0) (.bound 1) (.bound 2)).mpr ⟨S,s,subT,subY⟩)
  obtain ⟨r,rg,rq,rp⟩ := g.directed q p qg pg
  have rB := g.proper r rg
  let ρ' : Env M 3 := ⟨ρ.bound,fun _ => c⟩
  have names : ∀ s : Term 3, Name_d M B (s.eval ρ') := by
    have cn := qval_name_l (ev _ _ ck)
    intro a
    cases a with
    | free _ => exact cn
    | bound i => exact Fin.cases cn (Fin.cases (qval_name_l value) (fun _ => qval_name_l vY)) i
  have move x := forces_env_l (B := B) (R := R) (z := B) Z.1 φ closed ρ ρ' (fun _ => rfl) x
  have rf := (forces_regular_l ord Z φ ρ' names).1 q r (g.proper q qg).1 ⟨rB.1,rB.2,rq⟩ ((move q).mp qf)
  exact ⟨c,τ,β,r,ck,βη,βτ,(nice β τ βτ).1,(nice β τ βτ).2,rg,⟨rB.1,rB.2,rp⟩,(move r).mpr rf⟩

end YesMetaZFC.SetTheory.Pmax
