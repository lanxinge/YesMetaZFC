import YesMetaZFC.SetTheory.Stationary.FullCompatibility
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinRows
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinImageCover

/-! # Woodin 高度下全塔预稠密族的同时反射

用同一个带谓词的临界点编码整列预稠密集。临界点以下的行号固定，
而每行的相容条件与共同加强可以按需放进强嵌入的覆盖窗口。
在目标内读出相容见证，再将同一存在断言沿初等图传回。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一个临界点控制初始段的每一行，并允许事后提高覆盖窗口。 -/
theorem ft_woodin_rows_l {ω δ V F J a : M.Domain} (hw : M.IsOmega ω)
    (wd : Woodin_d I δ) (rank : V_d I δ V) (ha : M.mem a V)
    (rows : M.IsSetFunctionFromTo I F δ J) :
    ∃ κ K A, M.mem κ δ ∧ Measurable_d I κ ∧ V_d I κ K ∧ M.mem a K ∧
      ∀ ν, M.mem ν δ → ∃ L R W N S B i k,
        M.mem L δ ∧ M.mem κ L ∧ M.mem ν L ∧ M.IsRegularCardinal I L ∧ V_d I L W ∧
        Wd_closed_strength_d Z ω κ L V R A W N S B i k ∧
        ∀ n D E K' E', M.mem n κ → Rd_entry_d n D F → Sp_inter_d D K E →
          Rd_entry_d K K' i → Rd_entry_d E E' i →
          ∀ b, M.mem b W → (M.mem b D ↔ M.mem b E') := by
  have original := wd
  obtain_dep ⟨w,_,hw',wδ,reg,_,_,_⟩ := wd
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  have lim := reg.isLimitOrdinal
  have wV := ZF.v_ordinal_mem_l I Z rank wδ
  obtain_dep ⟨β,U,hβ,rU,haU⟩ := (ZF.v_limit_mem_l I Z rank lim.2.2 a).mp ha
  obtain_dep ⟨f,hf,constant⟩ := ZF.exists_constantFunction Z I (source := δ) hβ
  obtain_dep ⟨t,ht,tω⟩ := hw.exists_ordinalOne_mem
  have tV := (v_transitive_l I rank) ω wV t tω
  obtain_dep ⟨P,ps,tag⟩ := wd_rows_exists_l Z (F := F) rank lim tV
  obtain_dep ⟨w,V',z,A,κ,γ,ho,rV',hz,_,_,other,κδ,_,closed,family⟩ := woodin_budget_l C original hf P
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨ho.2 ω hw.1 x,hw.2 w ho.1 x⟩)
  have eV := ZF.v_unique_l I Z rV' rank
  subst w V'
  obtain_dep ⟨L,R,W,N,S,B,i,k,_,κL,_,_,_,_,_,h,_⟩ := family ω wδ
  have tx := v_transitive_l I rank
  have wκ := ed_critical_omega_l I Z hw h.embedding tx h.transitive h.critical
  obtain_dep ⟨o,_,oω⟩ := hw.1.1
  have oκ := h.critical.ordinal.transitive ω wκ o oω
  have βκ := closed o β oκ ((constant o β).mpr ⟨lim.1.transitive κ κδ o oκ,rfl⟩)
  have measurable := h.measurable_l Z hw rank lim κL
  obtain_dep ⟨K,rK⟩ := ZF.v_exists_l I Z h.critical.ordinal
  have haK := ZF.v_mono_l I Z rU rK (h.critical.ordinal.transitive β βκ) a haU
  refine_pack ⟨κ,K,A,κδ,measurable,rK,haK,?_⟩
  intro ν hν
  obtain_dep ⟨L,R,W,N,S,B,i,k,Lδ,κL,νL,_,regL,_,rW,h,_⟩ := family ν hν
  refine_pack ⟨L,R,W,N,S,B,i,k,Lδ,κL,νL,regL,rW,h,?_⟩
  intro n D E K' E' nκ nd cut ik ie b bW
  have ol := regL.isLimitOrdinal
  have nV := ZF.v_ordinal_mem_l I Z rank (lim.1.transitive κ κδ n nκ)
  have tκ := h.critical.ordinal.transitive ω wκ t tω
  have tW := ZF.v_ordinal_mem_l I Z rW (ol.1.transitive κ κL t tκ)
  have nW := ZF.v_ordinal_mem_l I Z rW (ol.1.transitive κ κL n nκ)
  have tz : t ≠ z := fun eq => by
    obtain_dep ⟨q,_,hq⟩ := ht
    exact hz q (eq ▸ (hq q).mpr (Or.inr fun _ => Iff.rfl))
  have read x : Wd_budget_d A t n x ↔ M.mem x V ∧ M.mem x D := by
    refine ((wd_row_read_l Z other ps tz).trans (tag n x nV)).trans (and_congr_right fun _ => ?_)
    exact ⟨fun ⟨E,hE,hx⟩ => (rows.1.2 n E D hE nd) ▸ hx,fun hx => ⟨D,nd,hx⟩⟩
  have trace x : M.mem x E ↔ M.mem x K ∧ Wd_budget_d A t n x :=
    (cut x).trans (and_congr_right fun hx => ((read x).trans (and_iff_right_of_imp (fun _ =>
      tx K (ZF.v_mem_l I Z rK rank κδ) x hx))).symm)
  have image := wd_row_image_l Z hw tx h.transitive h.embedding (h.critical.fixed t tκ)
    (h.critical.fixed n nκ) ik ie trace
  have cover := h.image_cover_l Z hw rank lim rW rK ik
  have bV := ZF.v_mono_l I Z rW rank (lim.1.transitive L Lδ) b bW
  have row := (wd_budget_other_entry_l Z rank Lδ rW ol h other tz tW nW bW).trans
    ((wd_row_read_l Z other ps tz).symm.trans (read b))
  exact (row.trans (and_iff_right_of_imp (fun _ => bV))).symm.trans
    ((image b).trans (and_iff_right_of_imp (fun _ => cover b bW))).symm

/-- 任意指定低秩参数以上，可以同时反射所有临界点以下的全塔预稠密任务。 -/
theorem ft_woodin_predense_l {ω δ V F J a : M.Domain} (hw : M.IsOmega ω)
    (wd : Woodin_d I δ) (rank : V_d I δ V) (ha : M.mem a V)
    (rows : M.IsSetFunctionFromTo I F δ J)
    (tasks : ∀ n D, Rd_entry_d n D F → Ft_predense_d I ω V D) :
    ∃ κ K, M.mem κ δ ∧ Measurable_d I κ ∧ V_d I κ K ∧ M.mem a K ∧
      ∀ n D, M.mem n κ → Rd_entry_d n D F → ∃ E, Sp_inter_d D K E ∧ Ft_predense_d I ω K E := by
  obtain_dep ⟨κ,K,A,κδ,meas,rK,haK,family⟩ := ft_woodin_rows_l C hw wd rank ha rows
  obtain_dep ⟨w,_,ho,wδ,reg,_,_,_⟩ := wd
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨ho.2 ω hw.1 x,hw.2 w ho.1 x⟩)
  subst w
  have lim := reg.isLimitOrdinal
  have wV := ZF.v_ordinal_mem_l I Z rank wδ
  have vt := v_transitive_l I rank
  have kV := ZF.v_mem_l I Z rK rank κδ
  refine_pack ⟨κ,K,κδ,meas,rK,haK,fun n D nκ nd => ?_⟩
  obtain_dep ⟨E,cut⟩ := sp_inter_exists_l (ZF.modelsKP Z) D K
  have eV := v_subset_mem_l I rank kV (fun b hb => ((cut b).mp hb).1)
  refine ⟨E,cut,fun p hp => ?_⟩
  have pV := vt K kV p hp.1
  obtain_dep ⟨b,bd,hb,c,hc,cp,cb⟩ := tasks n D nd p ⟨pV,hp.2⟩
  obtain_dep ⟨ν,T,hν,rT,bound⟩ := ZF.v_list_bound_l I Z rank lim [b,c] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact hb.1
    · exact hc.1)
  obtain_dep ⟨L,R,W,N,S,B,i,k,Lδ,κL,νL,regL,rW,h,read⟩ := family ν hν
  have ll := regL.isLimitOrdinal
  have wκ := ed_critical_omega_l I Z hw h.embedding vt h.transitive h.critical
  have wW := ZF.v_ordinal_mem_l I Z rW (ll.1.transitive κ κL ω wκ)
  have into := ZF.v_mono_l I Z rT rW (ll.1.transitive ν νL)
  have bW := into b (bound b (by simp))
  have cW := into c (bound c (by simp))
  obtain_dep ⟨_,_,mx,mn,map,Zx,Zn⟩ := h.models
  obtain_dep ⟨K',kn,ik⟩ := map.1.1.2.2 K kV
  obtain_dep ⟨E',en,ie⟩ := map.1.1.2.2 E eV
  have coverK := h.image_cover_l Z hw rank lim rW rK ik
  have be := (read n D E K' E' nκ nd cut ik ie b bW).mp bd
  have pp := h.low_fixed_l Z hw rank lim rW ll κL rK p hp.1
  let nz : Nonempty {x // M.mem x V} := ⟨⟨ω,wV⟩⟩
  let nn : Nonempty {x // M.mem x N} := ⟨⟨ω,h.omega_mem⟩⟩
  let U := rt_model_l V nz
  let U' := rt_model_l N nn
  have zU := ZFC.models_zf_l (Zx.membership_l I Z hw mx nz)
  have zU' := ZFC.models_zf_l (Zn.membership_l I Z hw mn nn)
  let p' : U'.Domain := ⟨p,map.1.1.output_mem_of_pairMember pp⟩
  let b' : U'.Domain := ⟨b,h.cover b bW⟩
  let c' : U'.Domain := ⟨c,h.cover c cW⟩
  let K'' : U'.Domain := ⟨K',kn⟩
  let w' : U'.Domain := ⟨ω,h.omega_mem⟩
  let ρ : Env U 4 := ⟨Fin.cases ⟨p,pV⟩ (Fin.cases ⟨K,kV⟩ (Fin.cases ⟨E,eV⟩ (fun _ => ⟨ω,wV⟩))),fun _ => ⟨p,pV⟩⟩
  let η : Env U' 4 := ⟨Fin.cases p' (Fin.cases K'' (Fin.cases ⟨E',en⟩ (fun _ => w'))),fun _ => p'⟩
  let φ : Formula 1 4 := Formula.existsMem (.bound 2)
    (.conj (ft_cond_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 2) .newest)
      (ft_compatible_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 2) (.bound 1) .newest))
  have fc : φ.FreeClosed := by
    simp -implicitDefEqProofs [φ]
    exact ⟨by apply ft_cond_m_freeClosed <;> rfl,by apply ft_compatible_m_freeClosed <;> rfl⟩
  have sat {Y : Structure.{u}} (z : Y.Models ZF) (ε : Env Y 4) :
      Formula.satisfies ε φ ↔ ∃ b, Y.mem b (ε.bound 2) ∧
        Ft_cond_d (kp_pair_l (ZF.modelsKP z)) (ε.bound 3) (ε.bound 1) b ∧
        Ft_compatible_d (kp_pair_l (ZF.modelsKP z)) (ε.bound 3) (ε.bound 1) (ε.bound 0) b := by
    simp only [φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      ft_cond_sat_l (kp_pair_l (ZF.modelsKP z)) z.1,ft_compatible_sat_l (kp_pair_l (ZF.modelsKP z)) z.1]
    rfl
  have condition (x : U'.Domain) (xW : M.mem x.val W) (q : Ft_cond_d I ω V x.val) :=
    (ft_cond_native_l Z h.transitive nn zU' ll rW h.cover w' K'' x hw wW xW).mpr ⟨coverK _ xW,q.2⟩
  have target : Formula.satisfies η φ := (sat zU' η).mpr
    ⟨b',be,condition b' bW hb,c',condition c' cW hc,
      (ft_le_native_l Z h.transitive nn zU' c' p').mpr cp,(ft_le_native_l Z h.transitive nn zU' c' b').mpr cb⟩
  have move := (smem_formula_l I mx nz φ ρ).trans
    ((smap_source_l I Z hw mx.1 mn.1 map φ fc ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩
      (Fin.cases pp (Fin.cases ik (Fin.cases ie (fun _ => h.critical.fixed ω wκ))))).trans
      (smem_formula_l I mn nn φ η).symm)
  obtain_dep ⟨q,hq,hq',r,hr,rp,rq⟩ := (sat zU ρ).mp (move.mpr target)
  let w₀ : U.Domain := ⟨ω,wV⟩
  let K₀ : U.Domain := ⟨K,kV⟩
  have old (x : U.Domain) := ft_cond_native_l Z vt nz zU lim rank (fun _ hx => hx) w₀ K₀ x hw wV x.property
  exact_pack ⟨q.val,hq,(old q).mp hq',r.val,(old r).mp hr,
    (ft_le_native_l Z vt nz zU r ⟨p,pV⟩).mp rp,(ft_le_native_l Z vt nz zU r q).mp rq⟩

end YesMetaZFC.SetTheory.Stationary
