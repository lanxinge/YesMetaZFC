import YesMetaZFC.Model.Forcing.Ground.RankNames
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget

/-! # 扩张谓词的地面编码与同一临界点 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 一个真实扩张谓词给出地面的实际武丁输入。
    同一个超过偏序秩界的临界点适用于任意后续窗口。
    在每个窗口内，目标谓词的系数截面已能读出原扩张谓词。 -/
theorem cr_woodin_predicate_l {ω δ X θ V₀ Q T z b : M.Domain}
    (hw : M.IsOmega ω) (wd : Woodin_d I δ) (rank : V_d I δ X)
    (θδ : M.mem θ δ) (r₀ : V_d I θ V₀)
    (q₀ : M.mem Q V₀) (O : Cond_order_d M Q T z)
    {G : M.Domain → Prop} (g : Generic_d M Q T z G) (gb : G b)
    (e : M.Domain → (extension_l M Z Q T z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z Q T z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M Q T z G t (e a))
    (A : (extension_l M Z Q T z G).Domain) :
    let E := extension_l M Z Q T z G
    let ZE := preserves_zf_l O Z g
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ D κ, M.MemberSubset D X ∧ M.mem θ κ ∧ M.mem κ δ ∧
      (∃ σ, Qval_d M Q T z G σ A ∧ ∀ t p, M.mem t X → M.mem p X →
        (Wd_budget_d D ω t p ↔ M.mem p Q ∧ Name_d M Q t ∧ Mem_force_d M Q T z p t σ)) ∧
      ∀ ν, M.mem ν δ →
        ∃ L R V N S B j k, M.mem L δ ∧ M.mem κ L ∧ M.mem ν L ∧
          M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧ V_d I L V ∧
          Wd_closed_strength_d Z ω κ L X R D V N S B j k ∧
          (∀ Y, V_d J (e L) Y → ∀ x, E.mem x Y → ∃ t, M.mem t V ∧ Qval_d M Q T z G t x) ∧
          ∀ t, M.mem t V → ∀ x, Qval_d M Q T z G t x →
            (E.mem x A ↔ ∃ p, G p ∧ Wd_budget_d B ω t p) := by
  let E := extension_l M Z Q T z G
  let ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  have tw := wd
  obtain_dep ⟨w,_,hw',wδ,rδ,_,_,_⟩ := tw
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  obtain_dep ⟨σ,_,σA⟩ := value_name_l A
  let ρ : Env M 5 := ⟨fun i => [ω,Q,T,z,σ].get i,fun _ => ω⟩
  let φ : UnarySchema 5 := { code := closedₛ set[6] ⟪∃ u t p,
    ⌜kpair0_m⌝ₚ(⌜(.bound 0 : Term 6)⌝ₛ,⌜(.bound 1 : Term 6)⌝ₛ,u) ∧
    ⌜kpair0_m⌝ₚ(u,t,p) ∧ p ∈ ⌜(.bound 2 : Term 6)⌝ₛ ∧
    ⌜name_m⌝ₚ(⌜(.bound 2 : Term 6)⌝ₛ,t) ∧
    ⌜mem_force_m⌝ₚ(⌜(.bound 2 : Term 6)⌝ₛ,⌜(.bound 3 : Term 6)⌝ₛ,⌜(.bound 4 : Term 6)⌝ₛ,p,t,⌜(.bound 5 : Term 6)⌝ₛ)⟫ }
  obtain_dep ⟨C,cs⟩ := ZF.separation_exists_d Z φ ρ X
  have read a : M.mem a C ↔ M.mem a X ∧ ∃ u t p, KPair_d M a ω u ∧ KPair_d M u t p ∧
      M.mem p Q ∧ Name_d M Q t ∧ Mem_force_d M Q T z p t σ := by
    rw [cs a]
    simp only [schema_read, φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      kpair0_sat_l Z.1,name_sat_l M Z.1,mem_force_sat_l M Z.1]
    rfl
  have code {t p : M.Domain} (tX : M.mem t X) (pX : M.mem p X) :
      Wd_budget_d C ω t p ↔ M.mem p Q ∧ Name_d M Q t ∧ Mem_force_d M Q T z p t σ := by
    constructor
    · rintro ⟨a,u,aC,au,utp⟩
      obtain_dep ⟨_,v,s,q,av,vsq,qQ,ns,mem⟩ := (read a).mp aC
      have uv := (kpair_injective_l M au av).2
      subst v
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M utp vsq
      exact ⟨qQ,ns,mem⟩
    · rintro ⟨pQ,nt,mem⟩
      obtain_dep ⟨u,utp⟩ := (I).total t p
      obtain_dep ⟨a,au⟩ := (I).total ω u
      have uX := wd_pair_mem_l Z rank rδ.isLimitOrdinal tX pX utp
      have aX := wd_pair_mem_l Z rank rδ.isLimitOrdinal (ZF.v_ordinal_mem_l I Z rank wδ) uX au
      exact ⟨a,u,(read a).mpr ⟨aX,u,t,p,au,utp,pQ,nt,mem⟩,au,utp⟩
  obtain_dep ⟨f,fn,fc⟩ := ZF.exists_constantFunction Z I (source := δ) θδ
  obtain_dep ⟨w,X',a,D,κ,β,hw',rX',ha,sub,_,tags,κδ,κβ,closed,family⟩ := woodin_budget_l CM wd fn C
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  have eq := ZF.v_unique_l I Z rX' rank
  subst X'
  have hβ : β = θ := ((fc κ β).mp κβ).2
  subst β
  have θκ : M.mem θ κ := by
    obtain_dep ⟨L,R,V,N,S,B,j,k,_,_,_,_,_,_,_,strong,_⟩ := family κ κδ
    have ωκ := ed_critical_omega_l I Z hw strong.embedding (v_transitive_l I rank) strong.transitive strong.critical
    obtain_dep ⟨n,_,nω⟩ := hw.1.1
    have nκ := strong.critical.ordinal.transitive ω ωκ n nω
    have nδ := rδ.isCardinal.1.transitive κ κδ n nκ
    exact closed n θ nκ ((fc n θ).mpr ⟨nδ,rfl⟩)
  have ne : ω ≠ a := by
    obtain_dep ⟨n,_,hn⟩ := hw.1.1
    exact fun h => ha n (h ▸ hn)
  have direct (t p : M.Domain) (tX : M.mem t X) (pX : M.mem p X) :
      Wd_budget_d D ω t p ↔ Wd_budget_d C ω t p := by
    obtain_dep ⟨v,tvp⟩ := (I).total t p
    obtain ⟨u,uωv⟩ := (I).total ω v
    have uX := wd_pair_mem_l Z rank rδ.isLimitOrdinal (ZF.v_ordinal_mem_l I Z rank wδ)
      (wd_pair_mem_l Z rank rδ.isLimitOrdinal tX pX tvp) uωv
    have other : ¬ ∃ q, KPair_d M u a q := fun ⟨q,hq⟩ => ne (kpair_injective_l M uωv hq).1
    have tr := (tags u other).trans (and_iff_right uX)
    exact (wd_budget_code_l Z.1 uωv tvp D).trans (tr.trans (wd_budget_code_l Z.1 uωv tvp C).symm)
  refine_pack ⟨D,κ,sub,θκ,κδ,⟨σ,σA,fun t p tX pX => (direct t p tX pX).trans (code tX pX)⟩,fun ν νδ => ?_⟩
  obtain_dep ⟨L,R,V,N,S,B,j,k,Lδ,κL,νL,θL,rL,sL,rV,strong,_⟩ := family ν νδ
  have ωL := rL.isCardinal.1.transitive κ κL ω
    (ed_critical_omega_l I Z hw strong.embedding (v_transitive_l I rank) strong.transitive strong.critical)
  have vsub := ZF.v_mono_l I Z rV rank (rδ.isCardinal.1.transitive.memberSubset Lδ)
  have qV := ZF.v_mono_l I Z r₀ rV (rL.isCardinal.1.transitive.memberSubset θL) Q q₀
  refine_pack ⟨L,R,V,N,S,B,j,k,Lδ,κL,νL,rL,sL,rV,strong,
    fun Y rY => rank_name_cover_l CM hw ωL rL sL rV qV O g gb e ei ef ec rY,?_⟩
  intro t tV x tx
  have nt := qval_name_l tx
  have hit p (gp : G p) : Wd_budget_d B ω t p ↔ Mem_force_d M Q T z p t σ := by
    have pQ := (g.proper p gp).1
    have pV := v_transitive_l I rV Q qV p pQ
    exact (wd_budget_other_entry_l Z rank Lδ rV rL.isLimitOrdinal strong tags ne
      (ZF.v_ordinal_mem_l I Z rV ωL) tV pV).trans
      ((code (vsub t tV) (vsub p pV)).trans ⟨fun h => h.2.2,fun h => ⟨pQ,nt,h⟩⟩)
  refine (qval_mem_forcing_l O Z g tx σA).symm.trans (exists_congr fun p => ?_)
  exact and_congr_right fun gp => (hit p gp).symm

end YesMetaZFC.SetTheory.Stationary
