import YesMetaZFC.Model.SetTheory.Internal.BoundedSourceCertificate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

/-! # 层内收集三实参有界源码的全部编译记录

程序、根行和三个实参槽均可变。后面在同一张表中为每个输入坐标
读取一次译码公式，新增的记录只需引用这张表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable (e : Extensional M) in
set_predicate Sbc_hit_d / sbc_hit_m (D F r i j b) in M using e :=
  ⟪∃ z ∈ D, rt_tuple0_sat_l(rowₛ[F,r,i,j,b],z)⟫

theoremₛ sbc_hit_delta_l {d} (D F r i j b : Term d) : (sbc_hit_m D F r i j b).IsDelta0 :=
  .existsMem _ (rt_tuple0_delta_l ..)

def Sbc_sheet_d (l : M.Models KP) (U D : M.Domain) (p : Sb_src 3) : Prop :=
  ∀ ⦃F r i j b⦄, M.mem F U → M.mem r U → M.mem i U → M.mem j U → M.mem b U →
    (Sbc_hit_d D F r i j b ↔ Sb_code_d (kp_pair_l l) F p (fun a => [i,j,b].get a) r)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ ja_src_table_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ux : M.mem U X) (tr : M.TransitiveSet U) (cl : Rd_closed_d U) (p : Sb_src 3) :
    ∃ D, M.mem D X ∧ Sbc_sheet_d k U D p := by
  let slots (j : Fin 5) : Term 7 := .bound ⟨j.val,by omega⟩
  let arg (i : Fin 3) := slots ([2,3,4].get i)
  obtain_dep ⟨φ,cφ,dφ,read⟩ := sb_code_check_l k (.bound 6 : Term 7) (slots 0) (slots 1) arg
    rfl rfl rfl (fun _ => rfl) p
  let ψ : Delta0UnarySchema 1 := {
    code := Definitional.ClosedFormula.of_open (rt_bexists_m 5 (.bound 1) (.conj (rt_tuple0_m slots (.bound 5)) φ))
      (rt_bexists_closed_l _ _ rfl ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) rfl,cφ⟩)
    delta0 := deltaₛ rt_bexists_delta_l _ (.conj (rt_tuple0_delta_l ..) dφ) }
  let η : Env M 1 := ⟨fun _ => U,fun _ => U⟩
  have val z : ψ.toUnarySchema.denote η z ↔
      ∃ v : Fin 5 → M.Domain, (∀ j, M.mem (v j) U) ∧ Rt_tuple_d v z ∧
        Sb_code_d I (v 0) p (fun j => [v 2,v 3,v 4].get j) (v 1) := by
    simp only [ψ,schema_read]
    rw [rt_bexists_sat_l]
    refine exists_congr fun v => and_congr_right fun inside => ?_
    let σ := rt_push_d (η.push z) 5 v
    have eq j : (slots j).eval σ = v j := rt_push_new_l _ v j
    have aeq : (fun j => (arg j).eval σ) = fun j => [v 2,v 3,v 4].get j := by
      funext j
      exact Fin.cases (eq 2) (Fin.cases (eq 3) (Fin.cases (eq 4) (fun i => i.elim0))) j
    have fu : M.mem ((slots 0).eval σ) U := (eq 0).symm ▸ inside 0
    change Formula.satisfies σ _ ↔ _
    rw [Formula.satisfies_conj_iff,rt_tuple0_sat_l Z.1,read σ tr fu]
    dsimp only
    rw [aeq,eq 0,eq 1,show (fun j => (slots j).eval σ) = v from funext eq]
    rfl
  obtain_dep ⟨D,dx,cut⟩ := ja_separation_l Z oa lx ux ψ η (fun _ => ux)
  refine ⟨D,dx,?_⟩
  intro F r i j b fu ru iu ju bu
  let v : Fin 5 → M.Domain := fun h => [F,r,i,j,b].get h
  constructor
  · rintro ⟨z,zd,tag⟩
    obtain_dep ⟨w,_,code,ok⟩ := (val z).mp ((cut z).mp zd).2
    obtain rfl := rt_tuple_inj_l tag code
    exact ok
  · intro ok
    have inside : ∀ i, M.mem (v i) U :=
      Fin.cases fu (Fin.cases ru (Fin.cases iu (Fin.cases ju (Fin.cases bu (fun i => i.elim0)))))
    obtain_dep ⟨z,tag⟩ := rt_tuple_exists_l k v
    exact ⟨z,(cut z).mpr ⟨rd_tuple_mem_l k cl tag inside,(val z).mpr ⟨v,inside,tag,ok⟩⟩,tag⟩

end YesMetaZFC.SetTheory.InnerModel
