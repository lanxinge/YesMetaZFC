import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryLiftSuccessor

/-! # 全长提升的一阶递归规则 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 当前记录包含其两张完整局部图。小图和序均按固定输入逐项读取。 -/
set_predicate Il_lift_row_d / il_lift_row_m (ω T Q G i r v:8) in M using Z, I, Z.1 :=
  ⟪rt_tuple_sat_l(v,r) ∧ Formula.satisfies_isSuccessor_iff(v[0] ,i) ∧
    il_paired_diagram_read_l(ω,v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7]) ∧
    (∀ k j, esp_entry(k,j,v[1]) ↔ j ∈ v[0] ∧ esp_entry(k,j,T)) ∧
    (∀ j a, esp_entry(j,a,v[2]) ↔ j ∈ v[0] ∧ esp_entry(j,a,Q)) ∧
    ∀ k j f, It_map_d(v[3] ,k,j,f) ↔ j ∈ v[0] ∧ It_map_d(G,k,j,f)⟫

/-- 后继项记录大滤子是原小滤子的实际像，并给大箭头同一泛型超幂证书。 -/
set_predicate Il_lift_succ_d / il_lift_succ_m (ω z κ J V i k v:8) in M using I, Z.1 :=
  ⟪∃ H n N W q ζ J' f L b C S l,
    esp_entry(i,H,V) ∧ esp_entry(k,n,v[4]) ∧ Smdl_d(n,N,W) ∧
    It_map_d(v[5] ,z,k,q) ∧ esp_entry(κ,ζ,q) ∧ esp_entry(J,J',q) ∧ esp_entry(k,f,v[7]) ∧
    (∀ y, y ∈ L ↔ ∃ x ∈ H, esp_entry(x,y,f)) ∧
    esp_entry(i,b,v[4]) ∧ It_map_d(v[5] ,k,i,l) ∧ Il_succ_d(ω,n,N,W,ζ,J',L,b,C,S,l)⟫

/-- 极限项保留新大行的全覆盖，覆盖沿实际写入的极限腿发生。 -/
set_predicate Il_lift_lim_d / il_lift_lim_m (i v:8) in M using I, Z.1 :=
  ⟪∃ d Y W, esp_entry(i,d,v[4]) ∧ Smdl_d(d,Y,W) ∧
    ∀ y ∈ Y, ∃ k ∈ i, ∃ g x, It_map_d(v[5] ,k,i,g) ∧ esp_entry(x,y,g)⟫

/-- 根项固定原大模型、内部小模型对象及起始成员截面的恒等比较。 -/
set_predicate Il_lift_root_d / il_lift_root_m (z c m D v:8) in M using Z.1 :=
  ⟪esp_entry(z,c,v[4]) ∧ esp_entry(z,m,v[6]) ∧
    ∃ f, esp_entry(z,f,v[7]) ∧ ∀ x y, esp_entry(x,y,f) ↔ x ∈ D ∧ esp_eq(x,y)⟫

/-- 原递归图的每个值是一个实际双行前缀，包括新边的数学证书及全部旧列的包含。 -/
set_predicate Il_lift_next_d / il_lift_next_m (ω γ T Q G V z κ J c m D H r) in M using Z, I, Z.1 :=
  ⟪∃ i, i ∈ γ ∧ Formula.satisfies_isOrdinal_iff(i) ∧ esp_function(H) ∧ esp_domain(i,H) ∧
    ∃ v : 8, Il_lift_row_d(ω,T,Q,G,i,r,v) ∧
      (∀ j s, esp_entry(j,s,H) → ∀ u : 8, rt_tuple_sat_l(u,s) →
        (⋀ᶠ a : 6, u[⌜Fin.natAdd 2 a⌝ₛ] ⊆ v[⌜Fin.natAdd 2 a⌝ₛ])) ∧
      (esp_eq(i,z) → Il_lift_root_d(z,c,m,D,v)) ∧
      (∀ k, Formula.satisfies_isSuccessor_iff(i,k) → Il_lift_succ_d(ω,z,κ,J,V,i,k,v)) ∧
      (KP.limit0_sat_l(i) → Il_lift_lim_d(i,v))⟫

/-- 完整提升的对象语言规格。坏迭代检查可以直接读取大行及全部实际过渡。 -/
set_predicate Il_lifted_d / il_lifted_m (ω z κ J V c m D v:8) in M using Z, I, Z.1 :=
  ⟪it_diagram_sat_l(ω,v[0] ,v[1] ,v[4] ,v[5]) ∧
    il_pair_rows_sat_l(v[0] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7]) ∧
    Il_lift_root_d(z,c,m,D,v) ∧
    (∀ i k, i ∈ v[0] → Formula.satisfies_isSuccessor_iff(i,k) → Il_lift_succ_d(ω,z,κ,J,V,i,k,v)) ∧
    Il_input_limits_d(v[0] ,v[4] ,v[5])⟫

end YesMetaZFC.SetTheory.Pmax
