import YesMetaZFC.SetTheory.Ideal.ClubSquareDirect

/-! # Shelah 引理 4.4 的有限尾与例外闭集 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_omega_floor_d / oc_omega_floor_m (ω α b) in M using I :=
  ⟪∃ n ∈ ω, ∃ j, Formula.satisfies_isOrdinal_iff(j) ∧
    Formula.satisfies_isOrdinalMultiplication_iff(b,ω,j) ∧ Formula.satisfies_isOrdinalAddition_iff(α,b,n)⟫

/-- 去掉有限尾的结果唯一。其非零时必为极限序数。 -/
theorem oc_omega_floor_l (Z : M.Models ZF) {ω α} (hw : M.IsOmega ω) (ao : M.IsOrdinal α) :
    ∃ b, Oc_omega_floor_d I ω α b ∧ (b = α ∨ M.mem b α) ∧
      ((∀ x, ¬ M.mem x b) ∨ M.IsLimitOrdinal b) ∧ ∀ c, Oc_omega_floor_d I ω α c → c = b := by
  classical
  let kp := ZF.modelsKP Z
  let wo := hw.isOrdinal kp
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨j,n,⟨jo,nw,b,bj,ab⟩,un⟩ := ZF.ordinalDivision_existsUnique_pair Z I ao wo ⟨z,zw⟩
  refine ⟨b,⟨n,nw,j,jo,bj,ab⟩,ZF.ordinalAddition_left_eq_or_mem Z I (wo.mem nw) ab,?_,?_⟩
  · by_cases ne : ∃ x, M.mem x b
    · refine Or.inr ⟨ZF.ordinalMultiplication_isOrdinal Z I wo jo bj,ne,fun x xb => ?_⟩
      obtain ⟨i,ij,p,pi,r,rw,xp⟩ := (ZF.ordinalMultiplication_mem_iff Z I wo jo bj).mp xb
      obtain ⟨s,ss,sw⟩ := hw.1.2 r rw
      obtain ⟨y,ys,_⟩ := ZF.ordinalAddition_existsUnique Z I p (wo.mem sw)
      have po := ZF.ordinalMultiplication_isOrdinal Z I wo (jo.mem ij) pi
      exact ⟨y,(ZF.ordinalMultiplication_mem_iff Z I wo jo bj).mpr ⟨i,ij,p,pi,s,sw,ys⟩,
        ZF.ordinalAddition_isIncreasingOnOrdinals Z I po r s (wo.mem rw) (wo.mem sw) ss.predecessor_mem x y xp ys⟩
    · exact Or.inl (fun x hx => ne ⟨x,hx⟩)
  · rintro c ⟨m,mw,k,ko,ck,ac⟩
    obtain ⟨rfl,rfl⟩ := un k m ⟨ko,mw,c,ck,ac⟩
    obtain ⟨_,_,eq⟩ := ZF.ordinalMultiplication_existsUnique Z I ω jo
    exact (eq c ck).trans (eq b bj).symm

set_predicate Oc_shelah_exception_d / oc_shelah_exception_m (ω χ α) in M using I :=
  ⟪∃ b, Oc_omega_floor_d(ω,α,b) ∧ Formula.satisfies_isCofinality_iff(χ,b)⟫

set_predicate Oc_shelah_blend_at_d / oc_shelah_blend_at_m (ω χ b T F x) in M using I :=
  ⟪x ∉ b ∨ ∀ W, Oc_club_d(b,W) → ∃ β ∈ W, β ∈ T ∧ ¬ Oc_shelah_exception_d(ω,χ,β) ∧
    ∃ C, Formula.satisfies_orderedPairMem_iff(β,C,F) ∧ x ∈ C⟫

set_predicate Oc_shelah_blend_d / oc_shelah_blend_m (ω χ α b T F C) in M using I :=
  ⟪∀ x, x ∈ C ↔ x ∈ α ∧ Oc_shelah_blend_at_d(ω,χ,b,T,F,x)⟫

/-- 例外情形取沿所有闭无界集的并之交，再补原序数的有限尾。 -/
theorem oc_shelah_blend_l (Z : M.Models ZF) (ω χ α b T F : M.Domain) :
    ∃ C, Oc_shelah_blend_d I ω χ α b T F C := by
  let φ : UnarySchema 5 := {code := closedₛ (oc_shelah_blend_at_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push χ |>.push b |>.push T |>.push F
  have sat x : φ.denote ρ x ↔ Oc_shelah_blend_at_d I ω χ b T F x := readₛ oc_shelah_blend_at_sat_l I Z.1 ..
  obtain ⟨C,cc⟩ := ZF.separation_exists_d Z φ ρ α
  exact ⟨C,fun x => (cc x).trans (and_congr_right fun _ => sat x)⟩

/-- 例外情形只读取有限尾起点以下的闭集，因此可从递归前缀换成全图。 -/
theorem oc_shelah_blend_prefix_l {ω χ α b T F F' C}
    (ao : M.IsOrdinal α) (bα : b = α ∨ M.mem b α) (sub : M.IsRestrictionOf I F' F α)
    (row : Oc_shelah_blend_d I ω χ α b T F' C) : Oc_shelah_blend_d I ω χ α b T F C := by
  intro x
  refine (row x).trans (and_congr_right fun _ => or_congr Iff.rfl ?_)
  refine forall_congr' fun W => imp_congr_right fun club => exists_congr fun β => and_congr_right fun βW => ?_
  refine and_congr_right fun h => and_congr_right fun exc => exists_congr fun D => and_congr ?_ Iff.rfl
  have βb := club.1.1 β βW
  have βα := bα.elim (fun e => e ▸ βb) (ao.transitive b · β βb)
  exact (sub.2 β D).trans (and_iff_right βα)


/-- 极限序数就是自己的有限尾起点。 -/
theorem oc_omega_floor_limit_eq_l (Z : M.Models ZF) {ω α b}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (bf : Oc_omega_floor_d I ω α b) : b = α := by
  classical
  let kp := ZF.modelsKP Z
  let wo := hw.isOrdinal kp
  obtain ⟨n,nw,j,jo,bj,add⟩ := bf
  by_cases ne : ∃ x, M.mem x n
  · obtain ⟨m,mw,nm⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ne
    obtain ⟨x,_,ax⟩ := (ZF.ordinalAddition_successor_iff Z I (wo.mem mw) nm).mp add
    exact (Oc_acc_d.not_successor_l kp lim.1 ax
      ⟨lim.2.1.imp fun _ hx => ⟨hx,hx⟩,fun y hy => (lim.2.2 y hy).imp fun _ h => ⟨h.1,h.2,h.1⟩⟩).elim
  · exact ((ZF.ordinalAddition_zero_iff Z I (fun x hx => ne ⟨x,hx⟩)).mp add).symm

/-- 极限点的例外条件就是该点与层号共尾度相等。 -/
theorem oc_shelah_exception_limit_l (Z : M.Models ZF) {ω χ α}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) :
    Oc_shelah_exception_d I ω χ α ↔ M.IsCofinality I χ α := by
  obtain ⟨b,bf,_,_,_⟩ := oc_omega_floor_l I Z hw lim.1
  exact ⟨fun ⟨c,fl,h⟩ => oc_omega_floor_limit_eq_l I Z hw lim fl ▸ h,
    fun cf => ⟨b,bf,(oc_omega_floor_limit_eq_l I Z hw lim bf).symm ▸ cf⟩⟩

end YesMetaZFC.SetTheory.Ideal
