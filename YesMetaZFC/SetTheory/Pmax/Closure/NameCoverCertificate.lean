import YesMetaZFC.SetTheory.Pmax.Closure.AbsorptionArchive
import YesMetaZFC.SetTheory.Pmax.Closure.NameMarkerCheck

/-! # 原偏序中可分离的名称覆盖条件 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Cl_name_saved0_d / cl_name_saved0_m (D ω z κ a J p) in M using K, K.1 :=
  ⟪∃ v : 19, (⋀ᶠ i : 19, v[i] ∈ D) ∧ Cl_limit_record_d(ω,z,κ,a,p,v) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[18] ,J)⟫

variable (K : M.Models KP) in
private set_predicate Cl_name_mark_archive0_d / cl_name_mark_archive0_m (D ω z c κ J a s v:19) in M using K, K.1 :=
  ⟪rt_tuple_sat_l(consₛ(D,consₛ(v[18] ,constₛ(1,v[17] ))),s) ∧ (⋀ᶠ i : 19, v[i] ∈ D) ∧
    Co_strength_check0_d(v) ∧ Cl_archive_shape_d(D,ω,z,c,κ,J,a,v)⟫

variable (K : M.Models KP) in
/-- 给定原根坐标和两张原决定图，检查整族保存档案及每个真实加强档案上的两项读取。 -/
set_predicate Cl_name_cover0_d / cl_name_cover0_m (ω z D c κ J a B V U X b) in M using K, K.1 :=
  ⟪X ∈ D ∧ b ∈ D ∧ b ⊆ κ ∧
    (∀ r ∈ X, r ∈ B ∧ Cl_name_count_inside0_d(D,ω,r) ∧ Cl_name_saved0_d(D,ω,z,κ,a,J,r)) ∧
    (∀ s ∈ B, ∀ C, ∀ v : 19, Cl_name_mark_archive0_d(C,ω,z,c,κ,J,a,s,v) →
      ∃ Y e, rd_entry0_sat_l(X,Y,v[14] ) ∧ rd_entry0_sat_l(b,e,v[14] ) ∧
        Y ⊆ B ∧ Cl_name_marker_bits0_d(ω,v[10] ,v[12] ,Y,e,V,U))⟫

theorem cl_name_cover0_iff_l {ω z D c κ J a B V U X b : M.Domain} :
    Cl_name_cover0_d ω z D c κ J a B V U X b ↔
      M.mem X D ∧ M.mem b D ∧ M.MemberSubset b κ ∧
      (∀ r, M.mem r X → M.mem r B ∧ Kh_counted_in_d D ω r ∧ Cl_saved_archive_d D ω z κ a J r) ∧
      ∀ s, M.mem s B → ∀ v, Cl_chain_archive_d ω z c κ J a s v →
        ∃ Y e, Rd_entry_d X Y (v 14) ∧ Rd_entry_d b e (v 14) ∧
          M.MemberSubset Y B ∧ Cl_name_marker_bits0_d ω (v 10) (v 12) Y e V U := by
  constructor
  · rintro ⟨xD,bD,sub,fam,read⟩
    refine ⟨xD,bD,sub,fam,?_⟩
    intro s sB v h
    obtain_dep ⟨C,h⟩ := h
    exact read s sB C v h
  · rintro ⟨xD,bD,sub,fam,read⟩
    exact ⟨xD,bD,sub,fam,fun s sB C v h => read s sB v ⟨C,h⟩⟩

variable (K : M.Models KP) in
/-- 根坐标由原条件码读出，存在一对实际集合即可在原偏序中分离此条件。 -/
set_predicate Cl_name_pick0_d / cl_name_pick0_m (ω z B V U p) in M using K, K.1 :=
  ⟪∃ D c S κ J a X b, rt_tuple_sat_l(consₛ(D,consₛ(J,constₛ(1,a))),p) ∧ Co_member0_d(c,D,S) ∧
    Cl_upper_height_d(D,ω,κ) ∧ Cl_name_cover0_d(ω,z,D,c,κ,J,a,B,V,U,X,b)⟫

theorem cl_name_pick0_iff_l (Z : M.Models ZF) {ω Ω z B V U p : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) :
    Cl_name_pick0_d ω z B V U p ↔
      ∃ X b, Cl_name_cover0_d ω z P.D P.c P.k.val P.J.val P.a.val B V U X b := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  constructor
  · rintro ⟨D,c,S,κ,J,a,X,b,tag,chart,height,cert⟩
    have eq := rt_tuple_inj_l tag P.code
    have eD := congrFun eq 0
    have eJ := congrFun eq 1
    have ea := congrFun eq 2
    change D = P.D at eD
    change J = P.J.val at eJ
    change a = P.a.val at ea
    subst D J a
    have ec := (smem_unique_l I Z.1 ((co_member0_iff_l K).mp chart).2 P.src).1
    have eκ := cl_upper_height_unique_l Z height (cl_condition_height_l Z P)
    exact ⟨X,b,ec ▸ eκ ▸ cert⟩
  · rintro ⟨X,b,cert⟩
    exact_pack ⟨P.D,P.c,P.R,P.k.val,P.J.val,P.a.val,X,b,P.code,
      (co_member0_iff_l K).mpr ⟨P.transitive,P.src⟩,cl_condition_height_l Z P,cert⟩

end YesMetaZFC.SetTheory.Pmax
