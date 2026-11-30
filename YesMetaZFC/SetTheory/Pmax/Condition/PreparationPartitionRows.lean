import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperPull
import YesMetaZFC.SetTheory.Ideal.Precipitous
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # 将任意分割列交给坍缩的实际名字数组 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep
universe u
variable {M : Structure.{u}}

private set_predicate Co_part_row_d / co_part_row_m (n F C A) in M using (Extensional M) :=
  ⟪∃ W, rd_entry0_sat_l(n,W,F) ∧ ∀ B, B ∈ A ↔ B ∈ W ∨ Formula.satisfies_extensionalEq_iff_eq(B,C)⟫

section
variable (I₀ : kpair_convention_l.Interpretation M)

private set_predicate Co_part_enum_d / co_part_enum_m (n A η f) in M using I₀, (Extensional M) :=
  ⟪∃ U, rd_entry0_sat_l(n,U,A) ∧ Formula.satisfies_isFunctionFromTo_iff(f,η,U) ∧
    Formula.satisfies_isSurjectiveOnto_iff(f,η,U)⟫

end

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 每行只额外加入起始集的补集，得到整个真实 NS 上的预稠密族。
    对幂集的一份 η 大小编号，补集条目同时提供每行满射的默认值。 -/
theorem co_partition_predense_rows_l {ω κ η S J F P : M.Domain}
    (ideal : Id_ideal_d κ J) (ns : Ns_ideal_d κ J) (seq : Id_part_seq_d ω κ J S F)
    (power : M.IsPowerSetOf P κ) (size : M.CardinalLessOrEqual I P η) :
    ∃ A L : M.Domain,
      Formula.satisfies (⟨fun i => [ω,κ,η,A,L].get i,fun _ => A⟩ : Env M 5)
        (arr_ext_spec_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ∧
      ∀ n U B, Rd_entry_d n U A → M.mem B U →
        (∃ W, Rd_entry_d n W F ∧ M.mem B W) ∨ (∀ x, M.mem x B → ¬ M.mem x S) := by
  obtain ⟨C,hC⟩ := KP.difference_exists_d K S κ
  let ρ : Env M 2 := (⟨fun _ => F,fun _ => F⟩ : Env M 1).push C
  let φ : BinarySchema 2 := {code := closedₛ co_part_row_m (.bound 1) (.bound 3) (.bound 2) .newest}
  have read n A : φ.denote ρ n A ↔ Co_part_row_d n F C A := readₛ co_part_row_sat_l Z.1 ((ρ.push n).push A) ..
  have Cκ : M.MemberSubset C κ := fun x hx => ((hC x).mp hx).1
  have fields {n A} (hn : M.mem n ω) (ha : Co_part_row_d n F C A) :
      M.mem C A ∧ (∀ B, M.mem B A → M.MemberSubset B κ) ∧ Ns_predense_fam_d κ A := by
    obtain ⟨W,nW,spec⟩ := ha
    have part := seq.2.2.2.2.1 n W hn nW
    have sub B (hB : M.mem B A) : M.MemberSubset B κ :=
      ((spec B).mp hB).elim (fun h => (part.2.1 B h).1.1) (fun e => e.symm ▸ Cκ)
    refine ⟨(spec C).mpr (.inr rfl),sub,sub,?_⟩
    intro T Tκ t
    obtain ⟨D,hD⟩ := KP.intersection_exists_d K T S
    have dκ : M.MemberSubset D κ := fun x hx => Tκ x ((hD x).mp hx).1
    by_cases dn : M.mem D J
    · obtain ⟨V,hV⟩ := KP.intersection_exists_d K T C
      have vp : Id_pos_d κ J V := ⟨fun x hx => Tκ x ((hV x).mp hx).1,fun vj => by
        obtain ⟨U,uj,hu⟩ := ideal.1.2.2.2 D V dn vj
        apply ((ns_pos_iff_stationary_l ns T).mpr t).2 (ideal.1.2.2.1 U T uj ?_)
        intro x hx
        apply (hu x).mpr
        by_cases xs : M.mem x S
        · exact .inl ((hD x).mpr ⟨hx,xs⟩)
        · exact .inr ((hV x).mpr ⟨hx,(hC x).mpr ⟨Tκ x hx,xs⟩⟩)⟩
      exact ⟨C,V,(spec C).mpr (.inr rfl),(ns_pos_iff_stationary_l ns V).mp vp,
        fun x hx => ((hV x).mp hx).1,fun x hx => ((hV x).mp hx).2⟩
    · obtain ⟨B,V,bW,vp,vb,vd⟩ := part.2.2.2 D ⟨dκ,dn⟩ (fun x hx => ((hD x).mp hx).2)
      exact ⟨B,V,(spec B).mpr (.inl bW),(ns_pos_iff_stationary_l ns V).mp vp,fun x hx => ((hD x).mp (vd x hx)).1,vb⟩
  obtain ⟨U,pU⟩ := ZF.exists_powerSet Z P
  obtain ⟨A,af,ac⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := U)
    (fun n hn => by
      obtain ⟨W,nW⟩ := seq.2.2.1 n hn
      obtain ⟨A,hA⟩ := KP.exists_insert K W C
      exact ⟨A,(read n A).mpr ⟨W,nW,hA⟩⟩)
    (fun n _ A B a b => by
      obtain ⟨W,nW,aW⟩ := (read n A).mp a
      obtain ⟨V,nV,bV⟩ := (read n B).mp b
      obtain rfl := seq.2.2.2.1 n W V nW nV
      exact Z.1.eq_of_same_members A B (fun x => (aW x).trans (bV x).symm))
    (fun n A hn ha => (pU A).mpr fun B hB => (power B).mpr ((fields hn ((read n A).mp ha)).2.1 B hB))
  have arow {n U} (e : Rd_entry_d n U A) := (read n U).mp ((ac n U).mp e).2
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I η P
  obtain ⟨Q,pQ⟩ := ZF.exists_powerSet Z D
  let σ : Env M 2 := (⟨fun _ => η,fun _ => η⟩ : Env M 1).push A
  let ψ : BinarySchema 2 := {code := closedₛ co_part_enum_m (.bound 1) (.bound 2) (.bound 3) .newest}
  have re n f : ψ.denote σ n f ↔ Co_part_enum_d I n A η f := readₛ co_part_enum_sat_l I Z.1 ((σ.push n).push f) ..
  obtain ⟨L,lf,lc⟩ := ZFC.uniformize_formula_l I CM ψ σ (X := ω) (Y := Q) (fun n hn => by
    obtain ⟨U,_,nu⟩ := af.2.2 n hn
    obtain ⟨cU,uκ,_⟩ := fields hn (arow nu)
    obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I (fun B hB => (power B).mpr (uκ B hB))
    obtain ⟨h,hi⟩ := size
    obtain ⟨j,ji⟩ := ZF.exists_compositionInjection Z I gi hi
    obtain ⟨f,ff,fe⟩ := ZF.injection_retract_l I Z ji (fun _ h => h) cU
    have onto : M.IsSetSurjectiveOnto I f η U := fun B hB => by
      obtain ⟨i,hi,bi⟩ := ji.1.2.2 B hB
      exact ⟨i,hi,fe B i bi⟩
    have fQ := (pQ f).mpr (fun p hp => by
      obtain ⟨i,hi,B,hB,c⟩ := (fn0_of_function_l K ff).1 p hp
      exact (prod p).mpr ⟨i,hi,B,(power B).mpr (uκ B hB),c⟩)
    exact ⟨f,fQ,(re n f).mpr ⟨U,nu,ff,onto⟩⟩)
  refine ⟨A,L,?_,?_⟩
  · apply (arr_ext_spec_sat_l Z.1 I _ _ _ _ _ _).mpr
    refine ⟨af.1,af.2.1,lf.1,lf.2.1,fun n U f nu nf => ?_⟩
    obtain ⟨V,nv,ff,onto⟩ := (re n f).mp (lc n f nf)
    have eq := af.1.2 n V U nv nu
    exact ⟨(fields (af.input_mem_of_pairMember nu) (arow nu)).2.2,eq ▸ ff,eq ▸ onto⟩
  · intro n U B nu bu
    obtain ⟨W,nW,spec⟩ := arow nu
    exact ((spec B).mp bu).elim (fun bW => .inl ⟨W,nW,bW⟩) (fun eq => .inr (fun x hx => ((hC x).mp (eq ▸ hx)).2))

end YesMetaZFC.SetTheory.Pmax
