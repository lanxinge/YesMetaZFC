import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterDefault

/-! # 指定公式在两个纯理论行上的解释
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c R S j P i x y b r h q p v η B Q U ξ : M.Domain}

variable {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (ht : Spred_d I b Y U S)

/-- 指定三元纯公式读到的本级关系。集合参数只有 p，序数支持是 P。 -/
def Rp_instance_d (g : Ru_kind M) (φ : Formula 1 3) (x P p : M.Domain) : Prop :=
  ∃ v, M.mem v X ∧ Rp_default_d X g p v ∧ Rs_sat_d hs φ (fun i => [x,P,v].get i)

/-- 在源和目标上解释同一纯公式时，默认值分别由各自的低级理论提供。 -/
def Rp_map_d (g r : Ru_kind M) (j : M.Domain) : Prop :=
  ∀ φ : Formula 1 3, Pr_sigma1_d φ → φ.FreeClosed → ∀ x y P Q p q,
    M.PairMember I x y j → M.PairMember I P Q j → M.PairMember I p q j →
      (Rp_instance_d hs g φ x P p ↔ Rp_instance_d ht r φ y Q q)

variable {hs ht} {φ : Formula 1 3} {g : Ru_kind M}

theoremₛ rp_one_l (px : M.mem p X) :
    Rp_instance_d hs .one φ x P p ↔ Rs_sat_d hs φ (fun i => [x,P,p].get i) := by
  refine ⟨?_,fun h => ⟨p,px,rfl,h⟩⟩
  rintro ⟨v,_,eq,ok⟩
  change v = p at eq
  exact eq ▸ ok

theoremₛ Spred_s1map_d.pure_l (map : Spred_s1map_d I c R b S j hs.1 ht.1) :
    Rp_map_d hs ht .one .one j := by
  intro φ pr cl x y P Q p q xy PQ pq
  have fn := map.inject.1
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 3 :=
    envₛ[⟨x,fn.input_mem_of_pairMember xy⟩,⟨P,fn.input_mem_of_pairMember PQ⟩,⟨p,fn.input_mem_of_pairMember pq⟩]
  let ξ : Env (smdl_structure_l I (R := S) ht.1.2.1) 3 :=
    envₛ[⟨y,fn.output_mem_of_pairMember xy⟩,⟨Q,fn.output_mem_of_pairMember PQ⟩,⟨q,fn.output_mem_of_pairMember pq⟩]
  rw [rp_one_l (fn.input_mem_of_pairMember pq),rp_one_l (fn.output_mem_of_pairMember pq)]
  have left : (fun i : Fin 3 => [x,P,p].get i) = (fun i => (η.bound i).val) := by rowₛ
  have right : (fun i : Fin 3 => [y,Q,q].get i) = (fun i => (ξ.bound i).val) := by rowₛ
  rw [left,right,rs_sat_iff_l hs cl,rs_sat_iff_l ht cl]
  exact map.source _ cl pr η ξ (by rowₛ)

theoremₛ rp_instance_iff_l {Φ : M.Domain → M.Domain → M.Domain → Prop} (cl : φ.FreeClosed)
    (test : ∀ η : Env (smdl_structure_l I (R := R) hs.1.2.1) 3,
      Formula.satisfies η φ ↔ Φ (η.bound 0).val (η.bound 1).val (η.bound 2).val)
    (xx : M.mem x X) (Px : M.mem P X) :
    Rp_instance_d hs g φ x P p ↔ ∃ v, M.mem v X ∧ Rp_default_d X g p v ∧ Φ x P v := by
  refine exists_congr fun v => and_congr_right fun vx => and_congr_right fun _ => ?_
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 3 := envₛ[⟨x,xx⟩,⟨P,Px⟩,⟨v,vx⟩]
  have eq : (fun i : Fin 3 => [x,P,v].get i) = (fun i => (η.bound i).val) := by rowₛ
  rw [eq,rs_sat_iff_l hs cl]
  exact test η

end YesMetaZFC.SetTheory.InnerModel
