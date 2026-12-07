import YesMetaZFC.SetTheory.Pmax.Hull.RegularCover
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Correspondence
import YesMetaZFC.Model.SetTheory.Source.UniformFormula
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationSliceForce
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationCheckedCollapse

section _merged_0_PreparationLargeSlice
/-! # 大遗传片段在实际小泛型下的全部名称值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 固定小偏序保持大遗传片段的指标与共尾度。逆向名称通过真实正则截面取得，
    因而大指标可为奇异基数。 -/
theorem co_large_slice_generic_l {ω μ σ θ H c S Q R z b : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ)
    (layer : H_d I θ H) (src : Smem_d I c H S) (qH : M.mem Q H)
    (size : M.CardinalLessOrEqual I Q μ)
    {G : M.Domain → Prop} (O : Cond_order_d M Q R z) (g : Generic_d M Q R z G) (bg : G b)
    (e : M.Domain → (extension_l M Z Q R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z Q R z G).mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)
    (ev : ∀ a s, Check_d M b a s → Qval_d M Q R z G s (e a))
    {Y : (extension_l M Z Q R z G).Domain}
    (get : ∀ x, (extension_l M Z Q R z G).mem x Y ↔ Ng_mem_d M Q R z G H x) :
    let E := extension_l M Z Q R z G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    E.IsStrongLimitCardinal J (e θ) ∧ E.IsCofinality J (e σ) (e θ) ∧ H_d J (e θ) Y := by
  obtain_dep ⟨f,hf⟩ := cf.hasCofinalSequence
  have lim := hf.isLimitOrdinal
  have below {a} (aσ : M.mem a σ) : M.mem a θ :=
    (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ aσ)
      (fun lt => lim.1.transitive σ lt a aσ)
  refine ⟨small_strong_limit_l O CM g hw (below wσ) (below μσ) size bg e ei ef ev strong,
    small_cofinality_l O CM g hw wσ μσ size bg e ei ef ev cf,fun x => (get x).trans ⟨?_,?_⟩⟩
  · rintro ⟨t,tH,tx⟩
    exact hmem_value_l O Z g bg lim.1 ((layer t).mp tH) tx e ei ef ev
  · rintro ⟨A,τ,tA,τθ,F,hF⟩
    obtain ⟨a,aθ,rfl⟩ := (ef θ τ).mp τθ
    have aH := ZF.h_ordinal_l I Z lim layer aθ
    let v : Fin 2 → M.Domain := Fin.cases Q (fun _ => a)
    obtain_dep ⟨χ,C,χθ,reg,wχ,_,cut,entry,ord⟩ := mh_regular_cover_l CM hw lim (below wσ) strong layer src
      v (Fin.cases qH (fun _ => aH))
    have ax : M.mem a χ := ord 1 (lim.1.mem aθ)
    obtain_dep ⟨t,tc,tx⟩ := hmem_name_l O CM g hw reg wχ cut (entry 0) bg e ef ev
      ⟨A,e a,tA,(image_member_l e ei ef).mpr ax,F,hF⟩
    obtain_dep ⟨B,ν,tB,νχ,J,hJ⟩ := (cut t).mp tc
    exact ⟨t,(layer t).mpr ⟨B,ν,tB,lim.1.transitive χ χθ ν νχ,J,hJ⟩,tx⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationLargeSlice

section _merged_1_PreparationLargePower
/-! # 同一个准备泛型下的大壳句子与实际幂集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (I₀ : kpair_convention_l.Interpretation M) in
private set_predicate Co_large_slice_data_d / co_large_slice_data_m (v:10) in M using I₀, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(v[0]) ∧ v[0] ∈ v[2] ∧ v[1] ∈ v[2] ∧
    Formula.satisfies_isCofinality_iff(v[2],v[3]) ∧ Formula.satisfies_isStrongLimitCardinal_iff(v[3]) ∧
    H_d(v[3],v[4]) ∧ v[5] ∈ v[4] ∧ Formula.satisfies_cardinalLessOrEqual_iff(v[5],v[1]) ∧
    ng_name_sat_l(v[5],v[4],v[9])⟫

private set_predicate Co_large_arg_d / co_large_arg_m (a s σ H b) in M using (Extensional M) :=
  ⟪a ∈ σ ∧ Check_d(b,a,s) ∧ s ∈ H⟫

private noncomputable def co_large_args_m {d : Nat} : {n : Nat} → (Fin n → Formula 1 d) → Formula 1 d
  | 0, _ => .neg .falsum
  | _ + 1, f => .conj (f 0) (co_large_args_m (fun i => f i.succ))

private theorem co_large_args_closed_l {d n : Nat} (f : Fin n → Formula 1 d)
    (h : ∀ i, (f i).FreeClosed) : (co_large_args_m f).FreeClosed := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h 0,ih _ (fun i => h i.succ)⟩

private theorem co_large_args_sat_l {d n : Nat} (ρ : Env M d) (f : Fin n → Formula 1 d) :
    Formula.satisfies ρ (co_large_args_m f) ↔ ∀ i, Formula.satisfies ρ (f i) := by
  induction n with
  | zero => simp [co_large_args_m,Formula.satisfies_neg_iff,Formula.satisfies_falsum_iff,Fin.forall_fin_zero]
  | succ n ih => rw [co_large_args_m,Formula.satisfies_conj_iff,ih,Fin.forall_fin_succ]

/-- 检查参数取自保留下来的共尾度以下，迫后属于实际遗传片段。 -/
noncomputable def Co_large_formula_d {n : Nat} (φ : Formula 1 n) : Prop :=
  ∀ (E : Structure.{u}) (CE : E.Models ZFC) {w σ θ Y : E.Domain},
    E.IsOmega w → E.mem w θ → E.IsLimitOrdinal θ →
    E.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) σ θ →
    E.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) θ →
    H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) θ Y →
    ∀ (ny : Nonempty {x : E.Domain // E.mem x Y}) (ρ : Env (rt_model_l Y ny) n),
    (∀ i, E.mem (ρ.bound i).val σ) → Formula.satisfies ρ φ

/-- 在实际迫后遗传片段中证明一个原句子所需的模型条件。 -/
noncomputable def Co_large_sentence_d (s : Sentence) : Prop :=
  ∀ (E : Structure.{u}) (CE : E.Models ZFC) {w θ Y : E.Domain},
    E.IsOmega w → E.mem w θ → E.IsLimitOrdinal θ →
    E.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) θ →
    H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) θ Y →
    ∀ ny : Nonempty {x : E.Domain // E.mem x Y}, (rt_model_l Y ny).SatisfiesSentence s

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在地面片段内反射任意有限个旧序数检查参数的力迫，保留实际名称。 -/
theorem co_large_slice_formula_force_l {ω μ σ θ H c S : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ)
    (layer : H_d I θ H) (src : Smem_d I c H S)
    {Q R z b : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (O : Cond_order_d M Q.val R.val z.val) (bQ : M.mem b.val Q.val) (bz : b.val ≠ z.val)
    (size : M.CardinalLessOrEqual I Q.val μ) {n : Nat}
    (v : Fin n → (smdl_structure_l I (R := S) src.1.2.1).Domain) (small : ∀ i, M.mem (v i).val σ)
    (ψ : Formula 1 n) (ψc : ψ.FreeClosed) (valid_s : Co_large_formula_d.{u} ψ) :
    ∃ s, (∀ i, Check_d _ b (v i) (s i)) ∧ Forces_d _ Q R z ψ ⟨s,fun _ => Q⟩ b := by
  obtain_dep ⟨_,cofinal⟩ := cf.hasCofinalSequence
  have lim := cofinal.isLimitOrdinal
  have wθ := (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ wσ)
    (fun lt => lim.1.transitive σ lt ω wσ)
  obtain_dep ⟨t,ht⟩ := ng_name_exists_l M Z Q.val H
  obtain_dep ⟨s,hs⟩ := Classical.axiomOfChoice (fun i => co_slice_check_l CM hw lim wθ layer src bQ (v i))
  let head : Fin 10 → M.Domain := fun i => [ω,μ,σ,θ,H,Q.val,R.val,z.val,b.val,t].get i
  let ρ : Env M (10+(n+n)) := ⟨Fin.addCases head (Fin.addCases (fun i => (v i).val) (fun i => (s i).val)),fun _ => t⟩
  let u (i : Fin 10) : Term (10+(n+n)) := .bound (i.castAdd (n+n))
  let a (i : Fin n) : Term (10+(n+n)) := .bound ((i.castAdd n).natAdd 10)
  let c (i : Fin n) : Term (10+(n+n)) := .bound ((i.natAdd n).natAdd 10)
  let f : Fin (n+1) → Term (10+(n+n)) := Fin.cases (u 9) c
  let r (i : Fin n) := co_large_arg_m (a i) (c i) (u 2) (u 4) (u 8)
  let α : Formula 1 (10+(n+n)) := .conj (co_large_slice_data_m u) (co_large_args_m r)
  let φ : Formula 1 (n+1) := lr_rel_m ψ (.bound 0) (fun i => .bound i.succ)
  have closed : φ.FreeClosed := lr_rel_closed_l _ ψc _ _ rfl (fun _ => rfl)
  have pre i : (u i).eval ρ = head i := by simp only [u,ρ,Term.eval_bound,Fin.addCases_left]
  have h₂ : (u 2).eval ρ = σ := pre 2
  have h₄ : (u 4).eval ρ = H := pre 4
  have h₅ : (u 5).eval ρ = Q.val := pre 5
  have h₆ : (u 6).eval ρ = R.val := pre 6
  have h₇ : (u 7).eval ρ = z.val := pre 7
  have h₈ : (u 8).eval ρ = b.val := pre 8
  have h₉ : (u 9).eval ρ = t := pre 9
  have arg i : (a i).eval ρ = (v i).val := by simp only [a,ρ,Term.eval_bound,Fin.addCases_right,Fin.addCases_left]
  have name i : (c i).eval ρ = (s i).val := by simp only [c,ρ,Term.eval_bound,Fin.addCases_right]
  have valid (N : Structure.{u}) (CN : N.Models ZFC) (ZN : N.Models ZF) (η : Env N (10+(n+n)))
      (O' : Cond_order_d N ((u 5).eval η) ((u 6).eval η) ((u 7).eval η)) (premise : Formula.satisfies η α)
      {G : N.Domain → Prop} (g : Generic_d N ((u 5).eval η) ((u 6).eval η) ((u 7).eval η) G) (bg : G ((u 8).eval η))
      (ξ : Env (extension_l N ZN ((u 5).eval η) ((u 6).eval η) ((u 7).eval η) G) (n+1))
      (qv : ∀ i, Qval_d N ((u 5).eval η) ((u 6).eval η) ((u 7).eval η) G ((f i).eval η) (ξ.bound i)) :
      Formula.satisfies ξ φ := by
    let I' := kp_pair_l (ZF.modelsKP ZN)
    let w := (u 0).eval η
    let σ₀ := (u 2).eval η
    let θ₀ := (u 3).eval η
    let H₀ := (u 4).eval η
    let E := extension_l N ZN ((u 5).eval η) ((u 6).eval η) ((u 7).eval η) G
    let Y := ξ.bound 0
    let ZE := preserves_zf_l O' ZN g
    let J := kp_pair_l (ZF.modelsKP ZE)
    have parts := (Formula.satisfies_conj_iff η _ _).mp premise
    obtain_dep ⟨hw,wσ,μσ,cf,strong,layer,qH,size,ht⟩ := (co_large_slice_data_sat_l I' CN.1 η u).mp parts.1
    have rows i := (co_large_arg_sat_l CN.1 η (a i) (c i) (u 2) (u 4) (u 8)).mp
      ((co_large_args_sat_l η r).mp parts.2 i)
    obtain_dep ⟨d,T,model⟩ := smdl_membership_l I' ZN (X := H₀) ⟨(u 5).eval η,qH⟩
    obtain_dep ⟨e,ev,ef,ei⟩ := check_map_l O' ZN g bg
    have get := ng_value_l O' ZN g ht (qv 0)
    obtain_dep ⟨strong',cf',layer'⟩ := co_large_slice_generic_l CN hw wσ μσ strong cf layer model qH size O' g bg e ei ef ev get
    obtain_dep ⟨_,cof⟩ := cf'.hasCofinalSequence
    have lim := cof.isLimitOrdinal
    have wσ' := (image_member_l e ei ef).mpr wσ
    have wθ : E.mem (e w) (e θ₀) := (cf'.minimal (lim.hasCofinalOrdinalSequence_self ZE J)).elim
      (fun eq => eq ▸ wσ') (fun lt => lim.1.transitive (e σ₀) lt (e w) wσ')
    have ow := image_omega_l (hEN := ZE.1) e ei ef ZN (internal_foundation_l O' ZN g) hw
      (fun A => KP.difference_exists_d (ZF.modelsKP ZE) A (e w))
    have wY := ZF.h_ordinal_l J ZE lim layer' wθ
    let ny : Nonempty {x : E.Domain // E.mem x Y} := ⟨⟨e w,wY⟩⟩
    let L := rt_model_l (M := E) Y ny
    let ζ : Env L n := ⟨fun i => ⟨ξ.bound i.succ,(get _).mpr ⟨(c i).eval η,(rows i).2.2,qv i.succ⟩⟩,
      fun _ => ⟨e w,wY⟩⟩
    have zz (i) : ξ.bound i.succ = e ((a i).eval η) := qval_unique_l (qv i.succ) (ev _ _ (rows i).2.1)
    have bound (i) : E.mem (ζ.bound i).val (e σ₀) := by
      change E.mem (ξ.bound i.succ) (e σ₀)
      exact (zz i).symm ▸ (image_member_l e ei ef).mpr (rows i).1
    have tr := ZF.h_transitive_l J ZE layer'
    have sat := valid_s E (preserves_zfc_l O' CN g) ow wθ lim cf' strong' layer' ny ζ bound
    exact (sc_relative_sat_l tr ny ψ ψc ζ ξ (.bound 0) (fun i => .bound i.succ) rfl (fun _ => rfl)).mpr sat
  have input : Formula.satisfies ρ α := (Formula.satisfies_conj_iff ρ _ _).mpr ⟨
    (co_large_slice_data_sat_l I Z.1 ρ u).mpr (by simpa only [pre] using
      (show Co_large_slice_data_d I head from ⟨hw,wσ,μσ,cf,strong,layer,Q.property,size,ht⟩)),
    (co_large_args_sat_l ρ r).mpr fun i => (co_large_arg_sat_l Z.1 ρ (a i) (c i) (u 2) (u 4) (u 8)).mpr
      (by simpa only [arg,name,h₂,h₄,h₈] using (show Co_large_arg_d (v i).val (s i).val σ H b.val from
        ⟨small i,(hs i).2.1,(s i).property⟩))⟩
  have αc : α.FreeClosed := ⟨co_large_slice_data_m_freeClosed u (fun _ => rfl),
    co_large_args_closed_l r (fun i => co_large_arg_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)⟩
  have names : ∀ i, Name_d M Q.val ((f i).eval ρ) := Fin.cases (by simpa only [f,Fin.cases_zero,h₉] using ht.1)
    (fun i => by simpa only [f,Fin.cases_succ,name] using (hs i).2.2)
  have force := forces_of_countable_generics_l (Γ := ZFC) φ closed α αc f (u 5) (u 6) (u 7) (u 8)
    (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl
    (fun N ZN CN _ η O' _ _ _ a G g bg ξ val => valid N CN ZN η O' a g bg ξ val)
    Z CM ρ (by simpa only [h₅,h₆,h₇] using O) (by simpa only [h₅] using names)
    (by simpa only [h₅,h₈] using bQ) (by simpa only [h₇,h₈] using bz) input
  let ρ₀ : Env (smdl_structure_l I (R := S) src.1.2.1) n := ⟨s,fun _ => Q⟩
  let ρ₁ : Env M (n+1) := ⟨Fin.cases t (fun i => (ρ₀.bound i).val),fun _ => t⟩
  have args : ∀ i, (f i).eval ρ = ρ₁.bound i := Fin.cases (by simp only [f,ρ₁,Fin.cases_zero,h₉])
    (fun i => by simp only [f,ρ₁,ρ₀,Fin.cases_succ,name])
  have f₁ : Forces_d M Q.val R.val z.val φ ρ₁ b.val := by
    simpa only [h₅,h₆,h₇,h₈] using (forces_env_l Z.1 φ closed _ ρ₁ args ((u 8).eval ρ)).mp force
  exact ⟨s,fun i => (hs i).1,co_slice_force_l CM hw lim wθ layer src O bQ bz ht ψ ψc ρ₀ (fun i => (hs i).2.2) f₁⟩

/-- 无检查参数时直接反射原句子。 -/
theorem co_large_slice_sentence_force_l {ω μ σ θ H c S : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ)
    (layer : H_d I θ H) (src : Smem_d I c H S)
    {Q R z b : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (O : Cond_order_d M Q.val R.val z.val) (bQ : M.mem b.val Q.val) (bz : b.val ≠ z.val)
    (size : M.CardinalLessOrEqual I Q.val μ) (s : Sentence) (valid_s : Co_large_sentence_d.{u} s) :
    Forces_d _ Q R z s.formula ⟨Fin.elim0,fun _ => Q⟩ b := by
  have ok : Co_large_formula_d.{u} s.formula := by
    intro E CE w σ θ Y hw wθ lim cf strong layer ny ρ _
    have sat := (Structure.satisfiesSentence_iff (rt_model_l Y ny) s).mp (valid_s E CE hw wθ lim strong layer ny) ρ.free
    exact (Formula.closed_env_l s.formula s.freeClosed (funext (fun i => Fin.elim0 i))).mp sat
  obtain_dep ⟨_,_,forced⟩ := co_large_slice_formula_force_l CM hw wσ μσ strong cf layer src O bQ bz size
    Fin.elim0 (fun i => Fin.elim0 i) s.formula s.freeClosed ok
  obtain_dep ⟨_,cof⟩ := cf.hasCofinalSequence
  have lim := cof.isLimitOrdinal
  have wθ := (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ wσ)
    (fun lt => lim.1.transitive σ lt ω wσ)
  have kp := mh_h_kp_l CM hw lim wθ layer src
  exact (forces_env_l kp.1 s.formula s.freeClosed _ _ (fun i => Fin.elim0 i) b).mp forced

/-- 沿实际大壳回嵌反射原句子，再在档案所用的泛型下求值。 -/
theorem co_large_slice_sentence_collapse_l {ω μ σ θ H c S N d T j : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ) (layer : H_d I θ H)
    (src : Smem_d I d N T) (dst : Smem_d I c H S) (map : Smap_d I ω d c N H j)
    {Q R z b : (smdl_structure_l I (R := T) src.1.2.1).Domain}
    {Q' R' z' b' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (qj : Rd_entry_d Q.val Q'.val j) (rj : Rd_entry_d R.val R'.val j)
    (zj : Rd_entry_d z.val z'.val j) (bj : Rd_entry_d b.val b'.val j)
    (O' : Cond_order_d M Q'.val R'.val z'.val) (bQ : M.mem b'.val Q'.val) (bz : b'.val ≠ z'.val)
    (size : M.CardinalLessOrEqual I Q'.val μ)
    (kp : (smdl_structure_l I (R := T) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := T) src.1.2.1))
    (wf : _root_.WellFounded (smdl_structure_l I (R := T) src.1.2.1).mem)
    (O : Cond_order_d (smdl_structure_l I (R := T) src.1.2.1) Q R z)
    {G : (smdl_structure_l I (R := T) src.1.2.1).Domain → Prop}
    (g : Generic_d (smdl_structure_l I (R := T) src.1.2.1) Q R z G) (bg : G b)
    (s : Sentence) (valid_s : Co_large_sentence_d.{u} s) :
    (ext_structure_l (il_weak_names_l kp wf Q) G).SatisfiesSentence s := by
  obtain_dep ⟨_,cof⟩ := cf.hasCofinalSequence
  have lim := cof.isLimitOrdinal
  have wθ := (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ wσ)
    (fun lt => lim.1.transitive σ lt ω wσ)
  have kV := mh_h_kp_l CM hw lim wθ layer dst
  have forced := co_large_slice_sentence_force_l CM hw wσ μσ strong cf layer dst O' bQ bz size s valid_s
  have read := co_checked_force_collapse_l Z hw src dst map kp.1 kV.1 qj rj zj bj
    s.formula s.freeClosed Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
    ⟨Fin.elim0,fun i => Fin.elim0 i,forced⟩
  obtain_dep ⟨e,ev,_,_⟩ := il_weak_ground_image_l kp sep wf (g.proper b bg).1 bg
  have sat := co_checked_force_eval_l kp sep wf O g bg s.formula s.freeClosed
    Fin.elim0 read b e ev
  refine (Structure.satisfiesSentence_iff _ s).mpr fun f => ?_
  exact (Formula.closed_env_l s.formula s.freeClosed (funext (fun i => Fin.elim0 i))).mp sat

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationLargePower
