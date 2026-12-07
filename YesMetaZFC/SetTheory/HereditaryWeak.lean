import YesMetaZFC.SetTheory.Hereditary
import YesMetaZFC.SetTheory.Collapse.NumericReference
import YesMetaZFC.SetTheory.KP.Finite
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.InnerModel.Recursion.LocalExtend

/-! # 弱地面中的实际遗传大小片段 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Hweak_code_d / hweak_code_m (A B p) in M using ext :=
  ⟪∃ D ∈ A, ∃ R ∈ B, kpair0_sat_l(p,D,R) ∧ Wf_rel_d(D,R) ∧ wc_ext_sat_l(D,R)⟫

variable (ext : Extensional M) in
private set_predicate Hweak_eval_d / hweak_eval_m (p T W) in M using ext :=
  ⟪∃ D ∈ W, ∃ R ∈ W, ∃ F ∈ W, kpair0_sat_l(p,D,R) ∧ wc_iso_sat_l(D,R,T,F)⟫

private theorem hweak_eval_delta_l {n} (p T W : Term n) : (hweak_eval_m p T W).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (wc_iso_delta_l ..))))

variable (kp : M.Models KP)
local_alias "I" => kp_pair_l kp

/-- 以 `χ × χ` 上的良基外延关系作为统一的代码域。
    对有界坍塌证书作实际收集，再在其值域的并上检验原遗传大小公式。 -/
theorem kp_h_exists_l (sep : Sep_schema_d M) (power : ∀ A, ∃ B, M.IsPowerSetOf B A)
    {χ : M.Domain} (trans : M.TransitiveSet χ) : ∃ H, H_d I χ H := by
  obtain_dep ⟨Q,q⟩ := KP.kprod_exists_l kp χ χ
  obtain_dep ⟨U,u⟩ := power χ
  obtain_dep ⟨V,v⟩ := power Q
  obtain_dep ⟨P,p⟩ := KP.kprod_exists_l kp U V
  let ρ : Env M 2 := ⟨Fin.cases U (fun _ => V),fun _ => P⟩
  let φ : UnarySchema 2 := {code := closedₛ hweak_code_m (.bound 1) (.bound 2) .newest}
  obtain_dep ⟨D,hD⟩ := sep φ ρ P
  have code b : M.mem b D ↔ Hweak_code_d U V b := by
    refine ((hD b).trans (and_congr_right fun _ => readₛ hweak_code_sat_l kp.1 (ρ.push b) ..)).trans ?_
    exact ⟨And.right,fun h => ⟨(p b).mpr (by
      obtain_dep ⟨X,xU,R,rV,pair,_,_⟩ := h
      exact ⟨X,xU,R,rV,pair⟩),h⟩⟩
  let σ : Env M 0 := ⟨Fin.elim0,fun _ => D⟩
  let ψ : S1_binary 0 := ⟨{
    code := closedₛ hweak_eval_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ hweak_eval_delta_l .. }⟩
  have read b T W : ψ.matrix.toUnarySchema.denote ((σ.push b).push T) W ↔ Hweak_eval_d b T W := by
    simp only [schema_read, ψ]
    exact hweak_eval_sat_l kp.1 _ _ _ _
  obtain ⟨B,col⟩ := KP.s1_collection_l kp ψ σ D (fun b bD => by
    obtain_dep ⟨X,_,R,_,pair,wf,ext⟩ := (code b).mp bD
    obtain_dep ⟨T,F,iso⟩ := wc_iso_exists_l kp sep wf ext
    obtain_dep ⟨W,w⟩ := kp_finite_cover_l kp [X,R,F]
    exact ⟨T,(ψ.sat_l σ b T).mpr ⟨W,(read b T W).mpr
      ⟨X,(w X (by simp)).2,R,(w R (by simp)).2,F,(w F (by simp)).2,pair,iso⟩⟩⟩)
  obtain_dep ⟨A,hA⟩ := KP.exists_union kp B
  have cover x (hx : Hmem_d I χ x) : M.mem x A := by
    obtain_dep ⟨T,μ,tc,μχ,count⟩ := hx
    obtain_dep ⟨X,R,F,sub,rel,iso⟩ := wc_numeric_exists_l kp tc.1 count
    have xχ : M.MemberSubset X χ := fun a ha => trans μ μχ a (sub a ha)
    have rQ : M.MemberSubset R Q := by
      intro t ht
      obtain_dep ⟨a,b,ab⟩ := rel.1 t ht
      have ends := rel.2 a b ⟨t,ab,ht⟩
      exact (q t).mpr ⟨a,xχ a ends.1,b,xχ b ends.2,ab⟩
    obtain ⟨p₀,pair⟩ := (I).total X R
    have wf := iso.well_founded_l kp
    have pd := (code p₀).mpr ⟨X,(u X).mpr xχ,R,(v R).mpr rQ,pair,wf,iso.extensional_l kp.1⟩
    obtain_dep ⟨Y,yB,W,_,hW⟩ := col p₀ pd
    obtain_dep ⟨X',_,R',_,G,_,pair',same⟩ := (read p₀ Y W).mp hW
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
    obtain_dep ⟨a,aX,ax⟩ := iso.onto x tc.2.1
    obtain_dep ⟨y,yY,ay⟩ := same.function.2.1 a aX
    have eq := wc_value_unique_l kp.1 sep wf ⟨F,iso.graph_l,ax⟩ ⟨G,same.graph_l,ay⟩
    exact (hA x).mpr ⟨Y,yB,eq.symm ▸ yY⟩
  let η : Env M 1 := ⟨fun _ => χ,fun _ => A⟩
  let δ : UnarySchema 1 := {code := closedₛ hmem_m (𝒞 := kpair_convention_l) (.bound 1) .newest}
  obtain_dep ⟨H,hH⟩ := sep δ η A
  exact ⟨H,fun x => ((hH x).trans (and_congr_right fun _ => readₛ hmem_sat_l I kp.1 (η.push x) ..)).trans
    ⟨And.right,fun h => ⟨cover x h,h⟩⟩⟩

/-- 任一传递小容器给出原遗传大小见证。取最小传递包后，只限制已有的注入图。 -/
theorem kp_hmem_of_transitive_l (sep : Sep_schema_d M) {χ x T μ : M.Domain}
    (tr : M.TransitiveSet T) (xT : M.mem x T) (μχ : M.mem μ χ)
    (count : M.CardinalLessOrEqual I T μ) : Hmem_d I χ x := by
  obtain_dep ⟨U,tc⟩ := tc_within_l sep tr xT
  have sub := tc.2.2 T tr xT
  obtain_dep ⟨f,inj⟩ := count
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ψ := S1_binary.of_delta0 φ
  have read a b : ψ.schema.denote ρ a b ↔ Rd_entry_d a b f :=
    (S1_binary.of_delta0_sat_l ..).trans (readₛ rd_entry0_sat_l kp.1 ..)
  obtain_dep ⟨g,fn,graph⟩ := s1_function_l kp ψ ρ U μ
    (fun a aU => (inj.1.2.2 a (sub a aU)).imp (fun b h => (read a b).mpr h.2))
    (fun a _ b c ab ac => inj.1.1.2 a b c ((read a b).mp ab) ((read a c).mp ac))
    (fun a _ b ab => inj.1.output_mem_of_pairMember ((read a b).mp ab))
  exact_pack ⟨U,μ,tc,μχ,g,fn0_function_l kp fn,fun a b c ac bc =>
    inj.2 a b c ((read a c).mp ((graph a c).mp ac).2) ((read b c).mp ((graph b c).mp bc).2)⟩

/-- 弱地面计算的精确遗传片段已经传递。 -/
theorem kp_h_transitive_l (sep : Sep_schema_d M) {χ H : M.Domain} (h : H_d I χ H) :
    M.TransitiveSet H := by
  intro x hx y hy
  obtain_dep ⟨T,μ,tc,μχ,count⟩ := (h x).mp hx
  exact (h y).mpr (kp_hmem_of_transitive_l kp sep tc.1 (tc.1 x tc.2.1 y hy) μχ count)

/-- 极限指标以下的每个序数都属于弱地面计算的相应片段。 -/
theorem kp_h_ordinal_l (sep : Sep_schema_d M) {χ H a : M.Domain}
    (lim : M.IsLimitOrdinal χ) (h : H_d I χ H) (ha : M.mem a χ) : M.mem a H := by
  obtain_dep ⟨b,bχ,ab⟩ := lim.2.2 a ha
  obtain_dep ⟨f,fn,read⟩ := fn0_identity_l kp b
  apply (h a).mpr (kp_hmem_of_transitive_l kp sep (lim.1.mem bχ).transitive ab bχ ?_)
  exact ⟨f,fn0_function_l kp fn,fun x y z xz yz => ((read x z).mp xz).2.trans ((read y z).mp yz).2.symm⟩

/-- 实际旧子集仍在原片段。传递容器至多多出该子集一项，其单射图沿用旧值。 -/
theorem kp_h_subsets_l (sep : Sep_schema_d M) {χ H B D : M.Domain}
    (lim : M.IsLimitOrdinal χ) (h : H_d I χ H) (bH : M.mem B H) (sub : M.MemberSubset D B) :
    M.mem D H := by
  classical
  obtain_dep ⟨T,μ,tc,μχ,count⟩ := (h B).mp bH
  by_cases dT : M.mem D T
  · exact (h D).mpr (kp_hmem_of_transitive_l kp sep tc.1 dT μχ count)
  obtain_dep ⟨γ,γχ,μγ⟩ := lim.2.2 μ μχ
  obtain_dep ⟨ν,oν,s⟩ := KP.ordinal_successor_l kp (lim.1.mem μχ)
  have νγ c (hc : M.mem c ν) : M.mem c γ := ((s c).mp hc).elim
    (fun h => (lim.1.mem γχ).transitive μ μγ c h)
    (fun e => (kp.1.eq_of_same_members c μ e).symm ▸ μγ)
  have νχ := ordinal_down_l kp oν lim.1 νγ γχ
  obtain_dep ⟨U,hu⟩ := KP.exists_insert kp T D
  have tr : M.TransitiveSet U := by
    intro a ha x hx
    apply (hu x).mpr
    rcases (hu a).mp ha with aT | rfl
    · exact .inl (tc.1 a aT x hx)
    · exact .inl (tc.1 B tc.2.1 x (sub x hx))
  obtain_dep ⟨F,inj⟩ := count
  obtain_dep ⟨p,pair⟩ := (I).total D μ
  obtain_dep ⟨G,hg⟩ := KP.exists_insert kp F p
  have read x y := rd_entry_insert_l hg pair x y
  have up x (hx : M.mem x μ) := (s x).mpr (.inl hx)
  have old := fn0_of_function_l kp inj.1
  have fn : Fn0_d U ν G := by
    refine ⟨?_,?_,?_⟩
    · intro q qG
      rcases (hg q).mp qG with qF | rfl
      · obtain_dep ⟨a,aT,b,bμ,code⟩ := old.1 q qF
        exact ⟨a,(hu a).mpr (.inl aT),b,up b bμ,code⟩
      · exact ⟨D,(hu D).mpr (.inr rfl),μ,s.predecessor_mem,pair⟩
    · intro a aU
      rcases (hu a).mp aU with aT | aD
      · obtain_dep ⟨b,bμ,ab⟩ := old.2.1 a aT
        exact ⟨b,up b bμ,(read a b).mpr (.inl ab)⟩
      · subst a
        exact ⟨μ,s.predecessor_mem,(read D μ).mpr (.inr ⟨rfl,rfl⟩)⟩
    · intro a _ b _ c _ ab ac
      rcases (read a b).mp ab with ab | ⟨ea,eb⟩ <;> rcases (read a c).mp ac with ac | ⟨ed,ec⟩
      · exact inj.1.1.2 a b c ab ac
      · exact (dT (ed ▸ (old.bound_l ab).1)).elim
      · exact (dT (ea ▸ (old.bound_l ac).1)).elim
      · exact eb.trans ec.symm
  have unique a b x (ax : Rd_entry_d a x G) (bx : Rd_entry_d b x G) : a = b := by
    rcases (read a x).mp ax with ax | ⟨ea,ex⟩ <;> rcases (read b x).mp bx with bx | ⟨eb,ey⟩
    · exact inj.2 a b x ax bx
    · exact (KP.mem_irrefl_d kp μ (ey ▸ (old.bound_l ax).2)).elim
    · exact (KP.mem_irrefl_d kp μ (ex ▸ (old.bound_l bx).2)).elim
    · exact ea.trans eb.symm
  exact (h D).mpr (kp_hmem_of_transitive_l kp sep tr ((hu D).mpr (.inr rfl)) νχ
    ⟨G,fn0_function_l kp fn,unique⟩)

end YesMetaZFC.SetTheory
