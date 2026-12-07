import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRecursionSyntax

/-! # 提升史的实际大滤子表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Il_lift_filter_d / il_lift_filter_m (V F i L) in M :=
  ⟪∃ k H f, Formula.satisfies_isSuccessor_iff(i,k) ∧ esp_entry(i,H,V) ∧ esp_entry(k,f,F) ∧
    ∀ y, y ∈ L ↔ ∃ x ∈ H, esp_entry(x,y,f)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 收集原提升证书已指定的大泛型。新表在每个后继精确记录同一个滤子。 -/
theorem il_lifted_filters_l {ω z κ J V c m D : M.Domain} {v : Fin 8 → M.Domain}
    (lift : Il_lifted_d Z ω z κ J V c m D v) (source : M.IsSetFunction I V) :
    ∃ H, Il_input_successors_d Z ω (v 0) (v 4) (v 5) z κ J H := by
  have diag := lift.1
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => z⟩
  let suc : UnarySchema 0 := {code := closedₛ .existsE (Formula.isSuccessor (.bound 1) .newest)}
  have test i : suc.denote ρ i ↔ ∃ k, M.SuccessorOf i k := by
    simp only [suc,schema_eval,Formula.satisfies_exists_iff]
    exact exists_congr fun k => Formula.satisfies_isSuccessor_iff _ _ _
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z suc ρ (v 0)
  have a i : M.mem i A ↔ M.mem i (v 0) ∧ ∃ k, M.SuccessorOf i k :=
    (sep i).trans (and_congr_right fun _ => test i)
  let η : Env M 2 := ⟨Fin.cases V (fun _ => v 7),fun _ => z⟩
  let φ : BinarySchema 2 := {code := closedₛ il_lift_filter_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat i L : φ.denote η i L ↔ Il_lift_filter_d V (v 7) i L := readₛ il_lift_filter_sat_l (hE := Z.1) ..
  have total i (hi : M.mem i A) : ∃ L, φ.denote η i L := by
    obtain_dep ⟨iV,k,ik⟩ := (a i).mp hi
    obtain_dep ⟨u,n,B,R,q,ζ,J',f,L,b,C,S,l,iu,kn,pre,zq,kζ,jJ,kf,vals,ib,kl,archive⟩ := lift.2.2.2.1 i k iV ik
    exact ⟨L,(sat i L).mpr ⟨k,u,f,ik,iu,kf,vals⟩⟩
  obtain_dep ⟨B,collect⟩ := ZF.collection_exists_d Z φ η A total
  obtain_dep ⟨H,fn,read⟩ := ZFC.uniformize_formula_l I CM φ η (X := A) (Y := B) collect
  refine ⟨H,fn.1,fun i k hi ik => ?_⟩
  obtain_dep ⟨L,iL⟩ := (fn.2.1 i).mp ((a i).mpr ⟨hi,k,ik⟩)
  obtain_dep ⟨k',u',f',ik',iu',kf',vals'⟩ := (sat i L).mp (read i L iL)
  have ek := ik.predecessor_eq Z.1 ((diag.order.ordinal.mem hi).mem ik.predecessor_mem) ik'
  subst k'
  obtain_dep ⟨u,n,B,R,q,ζ,J',f,L',b,C,S,l,iu,kn,pre,zq,kζ,jJ,kf,vals,ib,kl,old⟩ := lift.2.2.2.1 i k hi ik
  have eu := source.2 i u' u iu' iu
  have ef := lift.2.1.factor.2 k f' f kf' kf
  subst u' f'
  have eL := Z.1.eq_of_same_members L' L (fun y => (vals y).trans (vals' y).symm)
  refine ⟨L,iL,?_⟩
  intro p τ J₀ a X W e Y T g zp kτ jJ₀ ka mx ie my kg
  have ep := diag.map_unique_l Z zq zp
  have en := diag.model_function.2 k n a kn ka
  have eb := diag.model_function.2 i b e ib ie
  have eg := diag.map_unique_l Z kl kg
  subst q n b l L'
  obtain_dep ⟨eX,eW⟩ := smdl_unique_l I pre mx
  obtain_dep ⟨eY,eT⟩ := smdl_unique_l I (old.arrow_l Z).1 my
  subst B R C S
  obtain_dep ⟨r,N,U,zr,src⟩ := diag.model_l Z (diag.order.bound z k (diag.map_bound_l Z zp)).1
  have em := diag.elementary z k p r N U a X W zp zr ka src mx
  have eκ := em.1.1.1.2 κ ζ τ kζ kτ
  have eJ := em.1.1.1.2 J J' J₀ jJ jJ₀
  subst ζ J'
  exact old

end YesMetaZFC.SetTheory.Pmax
