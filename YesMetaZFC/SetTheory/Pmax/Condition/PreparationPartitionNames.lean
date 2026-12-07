import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperPull
import YesMetaZFC.SetTheory.Ideal.Precipitous
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperArray

section _merged_0_PreparationPartitionRows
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
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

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
  obtain_dep ⟨C,hC⟩ := KP.difference_exists_d K S κ
  let ρ : Env M 2 := (⟨fun _ => F,fun _ => F⟩ : Env M 1).push C
  let φ : BinarySchema 2 := {code := closedₛ co_part_row_m (.bound 1) (.bound 3) (.bound 2) .newest}
  have read n A : φ.denote ρ n A ↔ Co_part_row_d n F C A := readₛ co_part_row_sat_l Z.1 ((ρ.push n).push A) ..
  have Cκ : M.MemberSubset C κ := fun x hx => ((hC x).mp hx).1
  have fields {n A} (hn : M.mem n ω) (ha : Co_part_row_d n F C A) :
      M.mem C A ∧ (∀ B, M.mem B A → M.MemberSubset B κ) ∧ Ns_predense_fam_d κ A := by
    obtain_dep ⟨W,nW,spec⟩ := ha
    have part := seq.2.2.2.2.1 n W hn nW
    have sub B (hB : M.mem B A) : M.MemberSubset B κ :=
      ((spec B).mp hB).elim (fun h => (part.2.1 B h).1.1) (fun e => e.symm ▸ Cκ)
    refine ⟨(spec C).mpr (.inr rfl),sub,sub,?_⟩
    intro T Tκ t
    obtain_dep ⟨D,hD⟩ := KP.intersection_exists_d K T S
    have dκ : M.MemberSubset D κ := fun x hx => Tκ x ((hD x).mp hx).1
    by_cases dn : M.mem D J
    · obtain_dep ⟨V,hV⟩ := KP.intersection_exists_d K T C
      have vp : Id_pos_d κ J V := ⟨fun x hx => Tκ x ((hV x).mp hx).1,fun vj => by
        obtain_dep ⟨U,uj,hu⟩ := ideal.1.2.2.2 D V dn vj
        apply ((ns_pos_iff_stationary_l ns T).mpr t).2 (ideal.1.2.2.1 U T uj ?_)
        intro x hx
        apply (hu x).mpr
        by_cases xs : M.mem x S
        · exact .inl ((hD x).mpr ⟨hx,xs⟩)
        · exact .inr ((hV x).mpr ⟨hx,(hC x).mpr ⟨Tκ x hx,xs⟩⟩)⟩
      exact_pack ⟨C,V,(spec C).mpr (.inr rfl),(ns_pos_iff_stationary_l ns V).mp vp,
        fun x hx => ((hV x).mp hx).1,fun x hx => ((hV x).mp hx).2⟩
    · obtain_dep ⟨B,V,bW,vp,vb,vd⟩ := part.2.2.2 D ⟨dκ,dn⟩ (fun x hx => ((hD x).mp hx).2)
      exact_pack ⟨B,V,(spec B).mpr (.inl bW),(ns_pos_iff_stationary_l ns V).mp vp,fun x hx => ((hD x).mp (vd x hx)).1,vb⟩
  obtain_dep ⟨U,pU⟩ := ZF.exists_powerSet Z P
  obtain_dep ⟨A,af,ac⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := U)
    (fun n hn => by
      obtain_dep ⟨W,nW⟩ := seq.2.2.1 n hn
      obtain_dep ⟨A,hA⟩ := KP.exists_insert K W C
      exact ⟨A,(read n A).mpr ⟨W,nW,hA⟩⟩)
    (fun n _ A B a b => by
      obtain_dep ⟨W,nW,aW⟩ := (read n A).mp a
      obtain_dep ⟨V,nV,bV⟩ := (read n B).mp b
      obtain rfl := seq.2.2.2.1 n W V nW nV
      exact Z.1.eq_of_same_members A B (fun x => (aW x).trans (bV x).symm))
    (fun n A hn ha => (pU A).mpr fun B hB => (power B).mpr ((fields hn ((read n A).mp ha)).2.1 B hB))
  have arow {n U} (e : Rd_entry_d n U A) := (read n U).mp ((ac n U).mp e).2
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I η P
  obtain_dep ⟨Q,pQ⟩ := ZF.exists_powerSet Z D
  let σ : Env M 2 := (⟨fun _ => η,fun _ => η⟩ : Env M 1).push A
  let ψ : BinarySchema 2 := {code := closedₛ co_part_enum_m (.bound 1) (.bound 2) (.bound 3) .newest}
  have re n f : ψ.denote σ n f ↔ Co_part_enum_d I n A η f := readₛ co_part_enum_sat_l I Z.1 ((σ.push n).push f) ..
  obtain_dep ⟨L,lf,lc⟩ := ZFC.uniformize_formula_l I CM ψ σ (X := ω) (Y := Q) (fun n hn => by
    obtain_dep ⟨U,_,nu⟩ := af.2.2 n hn
    obtain_dep ⟨cU,uκ,_⟩ := fields hn (arow nu)
    obtain_dep ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I (fun B hB => (power B).mpr (uκ B hB))
    obtain_dep ⟨h,hi⟩ := size
    obtain_dep ⟨j,ji⟩ := ZF.exists_compositionInjection Z I gi hi
    obtain_dep ⟨f,ff,fe⟩ := ZF.injection_retract_l I Z ji (fun _ h => h) cU
    have onto : M.IsSetSurjectiveOnto I f η U := fun B hB => by
      obtain_dep ⟨i,hi,bi⟩ := ji.1.2.2 B hB
      exact ⟨i,hi,fe B i bi⟩
    have fQ := (pQ f).mpr (fun p hp => by
      obtain_dep ⟨i,hi,B,hB,c⟩ := (fn0_of_function_l K ff).1 p hp
      exact (prod p).mpr ⟨i,hi,B,(power B).mpr (uκ B hB),c⟩)
    exact ⟨f,fQ,(re n f).mpr ⟨U,nu,ff,onto⟩⟩)
  refine ⟨A,L,?_,?_⟩
  · apply (arr_ext_spec_sat_l Z.1 I _ _ _ _ _ _).mpr
    refine ⟨af.1,af.2.1,lf.1,lf.2.1,fun n U f nu nf => ?_⟩
    obtain_dep ⟨V,nv,ff,onto⟩ := (re n f).mp (lc n f nf)
    have eq := af.1.2 n V U nv nu
    exact ⟨(fields (af.input_mem_of_pairMember nu) (arow nu)).2.2,eq ▸ ff,eq ▸ onto⟩
  · intro n U B nu bu
    obtain_dep ⟨W,nW,spec⟩ := arow nu
    exact ((spec B).mp bu).elim (fun bW => .inl ⟨W,nW,bW⟩) (fun eq => .inr (fun x hx => ((hC x).mp (eq ▸ hx)).2))

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationPartitionRows

section _merged_1_PreparationPartitionNames
/-! # 将实际坍缩扩张的分割反例写成地面 nice 阵列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 从实际首段扩张中的分割列同时取起始正集的低秩名称与整列预稠密数组。
    数组的每个规范值都精确落回原分割行，或与起始正集不交。 -/
theorem co_lcoll_partition_names_l {ω κ η V B R b : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (hκ : M.IsHartogsNumber I κ ω) (κη : M.mem κ η)
    (reg : M.IsRegularCardinal I η) (strong : M.IsStrongLimitCardinal I η)
    (rank : V_d I η V) (col : Lcoll_d I ω κ η B R)
    (O : Cond_order_d M B R B) (bB : M.mem b B) (empty : ∀ x, ¬ M.mem x b)
    (top : ∀ p, M.mem p B → Entry_d M p b R)
    {G : M.Domain → Prop} (g : Generic_d M B R B G) (bg : G b)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)
    (ev : ∀ a s, Check_d M b a s → Qval_d M B R B G s (e a))
    {J S F : (extension_l M Z B R B G).Domain}
    (ns : Ns_ideal_d (e κ) J) (seq : Id_part_seq_d (e ω) (e κ) J S F) :
    let E := extension_l M Z B R B G
    ∃ s A, Lcoll_nice_sub_d M b κ B s ∧ M.mem s V ∧ Qval_d M B R B G s S ∧
      Ns_nice_array_d I ω κ η V b B R A ∧
      ∀ n N ξ t x, M.mem n ω → Rd_entry_d n N A → M.mem ξ η → Entry_d M ξ t N → Qval_d M B R B G t x →
        (∃ W, Rd_entry_d (e n) W F ∧ E.mem x W) ∨ (∀ a, E.mem a x → ¬ E.mem a S) := by
  let E := extension_l M Z B R B G
  obtain_dep ⟨CE,wE,kE,_,_,power,_⟩ := lcoll_cardinals_l CM hw wη hκ κη reg strong rank col O
    (lcoll_on_closed_l CM hw col).1 g bg e ei ef ev
  let ZE := ZFC.models_zf_l CE
  let IE := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨d,dd⟩ := ZF.exists_identityBijection Z I ω
  have wκ := (hκ.2 ω (hw.isOrdinal K)).mpr ⟨d,dd.1⟩
  have wκE : E.mem (e ω) (e κ) := (image_member_l e ei ef).mpr wκ
  obtain_dep ⟨j,jj⟩ := ZF.exists_identityBijection ZE IE (e ω)
  have kr := ZFC.hartogs_regular_l IE CE wE ⟨ZF.omega_cardinal_l IE ZE wE,j,jj.1⟩ kE
  have id := ns_is_ideal_l IE ZE wE wκE kr ns
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet ZE (e κ)
  obtain_dep ⟨i,ii⟩ := power P pow
  obtain_dep ⟨T,U,sat,exactRow⟩ := co_partition_predense_rows_l CE id ns seq pow ⟨i,ii.1⟩
  obtain_dep ⟨t,nt,vt⟩ := value_name_l T
  obtain_dep ⟨u,nu,vu⟩ := value_name_l U
  obtain_dep ⟨w,cw,_,_⟩ := zf_check_l M Z bB ω
  obtain_dep ⟨k,ck,_,_⟩ := zf_check_l M Z bB κ
  obtain_dep ⟨a,ca,_,_⟩ := zf_check_l M Z bB η
  obtain_dep ⟨s,nS,sV,sS⟩ := lcoll_nice_sub_from_ext_l CM hw wη hκ κη reg strong rank col O
    empty bB g bg bg e ei ef ev seq.1.1
  obtain_dep ⟨z,ez,zω⟩ := hw.1.1
  have bz := Z.1.eq_of_same_members b z (fun x => iff_of_false (empty x) (ez x))
  have bη : M.mem b η := bz.symm ▸ reg.isCardinal.1.transitive ω wη z zω
  let φ : Formula 1 5 := arr_ext_spec_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have closed : φ.FreeClosed := arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  let ρ := arr_env5_d w k a t u (fun _ => B)
  let σ := arr_env5_d (e ω) (e κ) (e η) T U (fun _ => T)
  have sat' : Formula.satisfies σ φ :=
    (Formula.closed_env_l φ closed (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))).mp sat
  have read : ∀ i, Qval_d M B R B G (ρ.bound i) (σ.bound i) := Fin.cases (ev ω w cw)
    (Fin.cases (ev κ k ck) (Fin.cases (ev η a ca) (Fin.cases vt (fun _ => vu))))
  obtain_dep ⟨p,pg,force⟩ := (forcing_closed_truth_l Z O g φ closed ρ σ read).mpr sat'
  have pp := g.proper p pg
  obtain_dep ⟨A,array,actual⟩ := ns_nice_array_from_ext_l CM hw wκ wη hκ κη reg strong rank col O
    empty bB (fun h => KP.mem_irrefl_d K B (h ▸ bB)) top bη pp.1 pp.2 cw ck ca nt nu force
  refine_pack ⟨s,A,nS,sV,sS,array,?_⟩
  intro n N ξ v x hn nN hξ ξv vx
  obtain_dep ⟨_,_,nice,_,Vn,_,vn,_⟩ := array.2.2.2.2 n N nN
  obtain_dep ⟨Y,vy⟩ := name_value_l (R := R) (z := B) (U := G) (ns_nice_fam_name_name_l Z bB
    (fun j t _ h => (nice j t h).1) vn)
  exact exactRow (e n) Y x (actual g bg pg ei ef ev vt vu hn nN vn vy)
    ((ns_nice_fam_name_val_l O Z g bg vn vy x).mpr ⟨ξ,v,hξ,ξv,vx⟩)

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationPartitionNames
