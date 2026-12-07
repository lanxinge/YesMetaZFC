import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionSyntax
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 传递模型内部的投影与地面投影的精确迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 分支存在量词求值于实际传递模型。 -/
noncomputable def Mh_internal_projection_d {c K R : M.Domain} (src : Smem_d I c K R)
    (ω Q T x : (smdl_structure_l I (R := R) src.1.2.1).Domain) : Prop :=
  Formula.satisfies (⟨fun i => [ω,Q,T,x].get i,fun _ => ω⟩ : Env (smdl_structure_l I (R := R) src.1.2.1) 4)
    (mh_projection_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))

/-- 传递背景只限制分支见证所在的位置，前缀和坐标一律按实际成员关系读取。 -/
theorem mh_projection_model_l {c K R : M.Domain} (src : Smem_d I c K R) (trK : M.TransitiveSet K)
    {n} (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (ω Q T x : Term n) :
    Formula.satisfies ρ (mh_projection_m ω Q T x) ↔ ∃ q, M.mem q K ∧
      Mh_branch_d (ω.eval ρ).val (Q.eval ρ).val (T.eval ρ).val (x.eval ρ).val q := by
  let K₀ := smdl_structure_l I (R := R) src.1.2.1
  have sat (q : K₀.Domain) : Formula.satisfies (ρ.push q)
      (mh_branch_m ω.weaken Q.weaken T.weaken x.weaken .newest) ↔
      Mh_branch_d (ω.eval ρ).val (Q.eval ρ).val (T.eval ρ).val (x.eval ρ).val q.val := by
    have dec := mh_branch_sat_l Z.1 (image_env_l Subtype.val (ρ.push q)) ω.weaken Q.weaken T.weaken x.weaken .newest
    have c := (smem_delta_image_l I src trK (mh_branch_delta_l ..) (ρ.push q)).trans dec
    simpa only [@eval_image_env_l K₀ M Subtype.val, Definitional.Term.eval_weaken, Definitional.Term.eval_newest] using c
  change Formula.satisfies ρ (.existsE _) ↔ _
  rw [Formula.satisfies_exists_iff]
  exact ⟨fun ⟨q,h⟩ => ⟨q.val,q.property,(sat q).mp h⟩,fun ⟨q,qK,h⟩ => ⟨⟨q,qK⟩,(sat ⟨q,qK⟩).mpr h⟩⟩

/-- 源只是极限指标的遗传片段时，原树的整枝已由节点的传递闭包界住。
    同一个逆初等图把这一判定送进坍塌模型，并逐点固定参与判定的实数。 -/
theorem mh_projection_transfer_l {ω θ K c R N d S j Q T F Q' T' x : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (hK : H_d I θ K)
    (dst : Smem_d I c K R) (src : Smem_d I d N S) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) (wj : Rd_entry_d ω ω j) (qj : Rd_entry_d Q' Q j) (tj : Rd_entry_d T' T j)
    (space : Fseq_space_d I ω Q F) (xN : M.mem x N) :
    Mh_internal_projection_d Z src ⟨ω,map.1.1.input_mem_of_pairMember wj⟩
      ⟨Q',map.1.1.input_mem_of_pairMember qj⟩ ⟨T',map.1.1.input_mem_of_pairMember tj⟩ ⟨x,xN⟩ ↔
      Tp_projection_d I ω ω Q F T x := by
  let K₀ := smdl_structure_l I (R := R) dst.1.2.1
  let N₀ := smdl_structure_l I (R := S) src.1.2.1
  let trK := ZF.h_transitive_l I Z hK
  let w : N₀.Domain := ⟨ω,map.1.1.input_mem_of_pairMember wj⟩
  let a : N₀.Domain := ⟨Q',map.1.1.input_mem_of_pairMember qj⟩
  let b : N₀.Domain := ⟨T',map.1.1.input_mem_of_pairMember tj⟩
  let w' : K₀.Domain := ⟨ω,map.1.1.output_mem_of_pairMember wj⟩
  let a' : K₀.Domain := ⟨Q,map.1.1.output_mem_of_pairMember qj⟩
  let b' : K₀.Domain := ⟨T,map.1.1.output_mem_of_pairMember tj⟩
  obtain_dep ⟨y,yK,xy⟩ := map.1.1.2.2 x xN
  let u : N₀.Domain := ⟨x,xN⟩
  let v : K₀.Domain := ⟨y,yK⟩
  let ρ : Env N₀ 4 := ⟨fun i => [w,a,b,u].get i,fun _ => w⟩
  let η : Env K₀ 4 := ⟨fun i => [w',a',b',v].get i,fun _ => w'⟩
  let φ := mh_projection_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have trans := smap_source_l I Z hw src.1 dst.1 map φ (mh_projection_closed_l _ _ _ _ rfl rfl rfl rfl) ρ η
    (Fin.cases wj (Fin.cases qj (Fin.cases tj (Fin.cases xy (fun i => Fin.elim0 i)))))
  have ambient : Formula.satisfies η φ ↔ Tp_projection_d I ω ω Q F T y := by
    refine (mh_projection_model_l Z dst trK η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).trans ?_
    exact mh_projection_hmem_l Z hw lim hK b'.property space
  have same (fx : Fn0_d ω ω x) : x = y := by
    have wN := map.1.1.input_mem_of_pairMember wj
    have nat := map.natural_l Z hw trN trK src dst wN
    have e := map.fixed_function_l Z hw trN trK src dst wj nat wN xN fx (fun _ _ h => nat _ (fx.bound_l h).2)
    exact map.1.1.1.2 x x y e xy
  change Mh_internal_projection_d Z src w a b u ↔ _
  have eval := trans.trans ambient
  constructor
  · intro h
    have p := eval.mp h
    have fy : Fn0_d ω ω y := p.elim fun _ h => fn0_of_function_l (ZF.modelsKP Z) h.2.2.1
    have fx := (map.function_l Z hw trN trK src dst wj wj xy).mpr fy
    exact (same fx).symm ▸ p
  · intro p
    have fx : Fn0_d ω ω x := p.elim fun _ h => fn0_of_function_l (ZF.modelsKP Z) h.2.2.1
    exact eval.mpr (same fx ▸ p)

end YesMetaZFC.SetTheory.Pmax
