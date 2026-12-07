import YesMetaZFC.SetTheory.Ideal.Precipitous
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.Model.SetTheory.Source.Elementary
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.SetTheory.Pmax.Prep.SemiproperStationary

section _merged_0_PreparationPartitionBranch
/-! # 从同步捕获重建原分割列的实际分支 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
/-- 同一点捕获的两个正集有正的共同子集。极大反链由此唯一确定每一行，
    细化关系迫使两行之间的包含，最后直接用原替换得到分支图。 -/
theorem co_partition_captured_branch_l {ω κ J S F Y b : M.Domain}
    (seq : Id_part_seq_d ω κ J S F)
    (hit : ∀ n W, M.mem n ω → Rd_entry_d n W F →
      ∃ A, M.mem A W ∧ M.mem A Y ∧ M.mem b A)
    (meet : ∀ A B, M.mem A Y → M.mem B Y → M.mem b A → M.mem b B →
      ∃ C, Id_pos_d κ J C ∧ M.MemberSubset C A ∧ M.MemberSubset C B) :
    ∃ B, Id_part_branch_d ω F B := by
  let ρ : Env M 3 := ((⟨fun _ => F,fun _ => F⟩ : Env M 1).push Y).push b
  let φ : BinarySchema 3 := {
    code := closedₛ .conj (.mem .newest (.bound 3)) (.conj (.mem (.bound 2) .newest)
      (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 5)) (.mem (.bound 1) .newest)))) }
  have read n A : φ.denote ρ n A ↔ M.mem A Y ∧ M.mem b A ∧ ∃ W, Rd_entry_d n W F ∧ M.mem A W := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, rd_entry0_sat_l Z.1]
    rfl
  have total n (hn : M.mem n ω) : ∃ A, φ.denote ρ n A := by
    obtain_dep ⟨W,nW⟩ := seq.2.2.1 n hn
    obtain_dep ⟨A,aW,aY,ba⟩ := hit n W hn nW
    exact ⟨A,(read n A).mpr ⟨aY,ba,W,nW,aW⟩⟩
  have unique n (hn : M.mem n ω) A B (hA : φ.denote ρ n A) (hB : φ.denote ρ n B) : A = B := by
    obtain_dep ⟨aY,ba,W,nW,aW⟩ := (read n A).mp hA
    obtain_dep ⟨bY,bb,V,nV,bV⟩ := (read n B).mp hB
    have eq := seq.2.2.2.1 n W V nW nV
    exact (seq.2.2.2.2.1 n W hn nW).2.2.1 A aW B (eq.symm ▸ bV) (meet A B aY bY ba bb)
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z κ
  obtain_dep ⟨B,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := P)
    total unique (fun n A hn hA => by
      obtain_dep ⟨_,_,W,nW,aW⟩ := (read n A).mp hA
      exact (power A).mpr ((seq.2.2.2.2.1 n W hn nW).2.1 A aW).1.1)
  have edge {n A} (h : Rd_entry_d n A B) := (values n A).mp h
  refine_pack ⟨B,?_,?_,fn.1.2,?_,?_,b,?_⟩
  · intro p hp
    obtain_dep ⟨n,A,code⟩ := fn.1.1 p hp
    exact ⟨n,A,(edge ⟨p,code,hp⟩).1,code⟩
  · intro n hn
    obtain_dep ⟨A,_,nA⟩ := fn.2.2 n hn
    exact ⟨A,nA⟩
  · intro n W A _ nW nA
    obtain_dep ⟨_,_,V,nV,aV⟩ := (read n A).mp (edge nA).2
    exact (seq.2.2.2.1 n V W nV nW) ▸ aV
  · intro n m A C hn succ nA mC
    obtain_dep ⟨aY,ba,W,nW,aW⟩ := (read n A).mp (edge nA).2
    obtain_dep ⟨cY,bc,V,mV,cV⟩ := (read m C).mp (edge mC).2
    obtain_dep ⟨A',a'W,sub⟩ := seq.2.2.2.2.2 n m W V C hn succ nW mV cV
    obtain_dep ⟨D,d,da,dc⟩ := meet A C aY cY ba bc
    have eq := (seq.2.2.2.2.1 n W hn nW).2.2.1 A aW A' a'W ⟨D,d,da,fun x hx => sub x (dc x hx)⟩
    exact eq.symm ▸ sub
  · intro n A _ nA
    exact ((read n A).mp (edge nA).2).2.1

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationPartitionBranch

section _merged_1_PreparationCaptureTrace
/-! # 共同初等壳的迹给出实际平稳交 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 壳中两个集合若都含该壳的 κ 迹，它们在 κ 上的交平稳。
    只需背景传递层包含 κ 上的 club；避交 club 和其中的更大点均沿同一壳回拉。 -/
theorem co_trace_stationary_meet_l {ω κ H c R Y d S b : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet H) (src : Smem_d I c H R) (sub : Ssub_d I c d H R Y S)
    (elem : Selem_d I ω c d) (κY : M.mem κ Y) (bκ : M.mem b κ)
    (trace : ∀ x, M.mem x b ↔ M.mem x Y ∧ M.mem x κ)
    (clubs : ∀ C, Oc_club_d κ C → M.mem C H)
    {A B : M.Domain} (aY : M.mem A Y) (bY : M.mem B Y) (ba : M.mem b A) (bb : M.mem b B) :
    ∃ D, Oc_stationary_d κ D ∧ M.MemberSubset D A ∧ M.MemberSubset D B := by
  let L := smdl_structure_l I (R := R) sub.source.2.1
  let V := smdl_structure_l I (R := S) sub.target.2.1
  let j : L.Domain → M.Domain := Subtype.val
  let lift (v : V.Domain) : L.Domain := ⟨v.val,sub.subset v.val v.property⟩
  have inj : Function.Injective j := fun _ _ e => Subtype.ext e
  have full := smem_full_l I src tr
  have pull {n} (φ : UnarySchema n) (δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase) (ρ : Env V n) {u : M.Domain}
      (hu : M.mem u H) (h : φ.denote (image_env_l (N := M) Subtype.val ρ) u) :
      ∃ u, M.mem u Y ∧ φ.denote (image_env_l (N := M) Subtype.val ρ) u := by
    let η := image_env_l lift ρ
    have read (x : L.Domain) : φ.denote η x ↔ φ.denote (image_env_l (N := M) Subtype.val ρ) x.val := by
      apply (UnarySchema.denote_iff φ η x).trans
      apply Iff.trans _ (UnarySchema.denote_iff φ (image_env_l (N := M) Subtype.val ρ) x.val).symm
      exact (delta0_image_l j inj full δ (η.push x)).trans
        (Formula.closed_env_l φ.code.erase φ.code.closed (funext (Fin.cases rfl (fun _ => rfl))))
    obtain_dep ⟨v,hv⟩ := selem_witness_l I Z hw sub elem φ η ρ (fun _ => rfl) ⟨⟨u,hu⟩,(read ⟨u,hu⟩).mpr h⟩
    exact ⟨v.val,v.property,(read _).mp hv⟩
  have κH := sub.subset κ κY
  have at_club {C} (cY : M.mem C Y) (hc : Oc_club_d κ C) : M.mem b C := by
    have next β (βb : M.mem β b) : ∃ ξ, M.mem ξ b ∧ M.mem β ξ ∧ M.mem ξ C := by
      let ρ : Env V 2 := ⟨Fin.cases ⟨β,((trace β).mp βb).1⟩ (fun _ => ⟨C,cY⟩),fun _ => ⟨C,cY⟩⟩
      let φ : UnarySchema 2 := {code := closedₛ .conj (.mem (.bound 1) .newest) (.mem .newest (.bound 2))}
      obtain_dep ⟨ξ,ξC,βξ⟩ := hc.2 β ((trace β).mp βb).2
      have sat : φ.denote (image_env_l (N := M) Subtype.val ρ) ξ := ⟨βξ,ξC⟩
      obtain_dep ⟨a,ha,ab,ac⟩ := pull φ (.conj (.mem _ _) (.mem _ _)) ρ (tr C (sub.subset C cY) ξ ξC) sat
      exact ⟨a,(trace a).mpr ⟨ha,hc.1.1 a ac⟩,ab,ac⟩
    let ρ : Env V 1 := ⟨fun _ => ⟨C,cY⟩,fun _ => ⟨C,cY⟩⟩
    let φ : UnarySchema 1 := {code := .mem 0 1}
    obtain_dep ⟨ξ,ξC,_⟩ := hc.2 b bκ
    obtain_dep ⟨a,ha,ac⟩ := pull φ (.mem _ _) ρ (tr C (sub.subset C cY) ξ ξC) (show
      φ.denote (image_env_l (N := M) Subtype.val ρ) ξ from ξC)
    exact hc.1.2 b bκ ⟨⟨a,(trace a).mpr ⟨ha,hc.1.1 a ac⟩,ac⟩,next⟩
  let ρ : Env V 3 := ⟨Fin.cases ⟨κ,κY⟩ (Fin.cases ⟨A,aY⟩ (fun _ => ⟨B,bY⟩)),fun _ => ⟨κ,κY⟩⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .conj (oc_club_m (.bound 1) .newest)
      (Formula.forallMem .newest (.neg (.conj (.mem .newest (.bound 3)) (.mem .newest (.bound 4))))) }
  have δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .conj (oc_club_delta_l ..) (.forallMem _ (.neg (.conj (.mem _ _) (.mem _ _))))
  have read C : φ.denote (image_env_l (N := M) Subtype.val ρ) C ↔
      Oc_club_d κ C ∧ ∀ x, M.mem x C → ¬ (M.mem x A ∧ M.mem x B) := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, oc_club_sat_l, Formula.satisfies_forallMem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    rfl
  let ψ : UnarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 1)) (.mem .newest (.bound 2))}
  let σ : Env M 2 := ⟨Fin.cases A (fun _ => B),fun _ => A⟩
  obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d Z ψ σ κ
  have spec x : M.mem x D ↔ M.mem x κ ∧ M.mem x A ∧ M.mem x B := (hD x).trans Iff.rfl
  refine ⟨D,⟨fun x hx => ((spec x).mp hx).1,?_⟩,
    fun x hx => ((spec x).mp hx).2.1,fun x hx => ((spec x).mp hx).2.2⟩
  intro C hc
  apply Classical.byContradiction
  intro missing
  have no x (xc : M.mem x C) (h : M.mem x A ∧ M.mem x B) : False :=
    missing ⟨x,(spec x).mpr ⟨hc.1.1 x xc,h⟩,xc⟩
  obtain_dep ⟨C',cY,g⟩ := pull φ δ ρ (clubs C hc) ((read C).mpr ⟨hc,no⟩)
  obtain_dep ⟨hc',bad⟩ := (read C').mp g
  exact bad b (at_club cY hc') ⟨ba,bb⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationCaptureTrace

section _merged_2_PreparationReflectedPartition
/-! # 从初段半适当族恢复整个坍缩中的分割分支 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 在实际中间模型一次捕获可数列。进入大扩张后，反链使用原捕获行，
    与起始正集不交的补集条目自动排除。后段只使用平稳性保持。 -/
theorem co_reflected_partition_branch_l (CM : M.Models ZFC) (ZE : E.Models ZF)
    {ω κ X ℓ W c R A_seq : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) κ ω)
    (hX : Oc_stationary_d κ X)
    (add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ℓ κ ω)
    (core : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ℓ W)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c W R)
    (rows : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) A_seq ω W)
    (sp : ∀ n A, Rd_entry_d n A A_seq → (∀ B, M.mem B A → M.MemberSubset B κ) ∧
      Sp_semiproper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ A)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (keep : ∀ D, Oc_stationary_d κ D → Oc_stationary_d (e κ) (e D))
    {J F : E.Domain} (ns : Ns_ideal_d (e κ) J) (seq : Id_part_seq_d (e ω) (e κ) J (e X) F)
    (exactRow : ∀ n A B, Rd_entry_d n A A_seq → M.mem B A →
      (∃ P, Rd_entry_d (e n) P F ∧ E.mem (e B) P) ∨ (∀ x, E.mem x (e B) → ¬ E.mem x (e X))) :
    ∃ B, Id_part_branch_d (e ω) F B := by
  let Z := ZFC.models_zf_l CM
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain_dep ⟨o,empty⟩ := KP.exists_empty K
  have small : M.CardinalLessOrEqual I o ω := ZF.exists_inclusionInjection Z I (fun x hx => (empty x hx).elim)
  obtain_dep ⟨χ,H,cH,RH,T₀,T₁,T₂,T₃,Y,d,S,b,pack,sub,elem,_,_,closed,bX,bκ,trace,capture⟩ :=
    sp_countable_families_l CM hw hκ add core source rows sp hX small
  obtain_dep ⟨_,_,_,_,_,κY,_⟩ := pack.closed_props_l CM sub.subset closed
  have tr := ZF.h_transitive_l I Z pack.hset
  have em {x y} : E.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei ef
  have subimage {A B : M.Domain} (sub : M.MemberSubset A B) : E.MemberSubset (e A) (e B) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (ef A x).mp hx
    exact em.mpr (sub y hy)
  apply co_partition_captured_branch_l ZE seq (Y := e Y) (b := e b)
  · intro n P hn nP
    obtain ⟨m,hm,rfl⟩ := (ef ω n).mp hn
    obtain_dep ⟨A,_,mA⟩ := rows.2.2 m hm
    obtain_dep ⟨B,a,bA,bY,atr,aB⟩ := capture m A mA
    have eq := Z.1.eq_of_same_members a b (fun x => (atr x).trans (trace x).symm)
    have bB : M.mem b B := eq ▸ aB
    rcases exactRow m A B mA bA with ⟨P',mP',bP'⟩ | dis
    · exact ⟨e B,(seq.2.2.2.1 (e m) P' P mP' nP) ▸ bP',em.mpr bY,em.mpr bB⟩
    · exact (dis (e b) (em.mpr bB) (em.mpr bX)).elim
  · intro A B aY bY ba bb
    obtain ⟨A₀,aY₀,rfl⟩ := (ef Y A).mp aY
    obtain ⟨B₀,bY₀,rfl⟩ := (ef Y B).mp bY
    obtain_dep ⟨D,d,da,db⟩ := co_trace_stationary_meet_l Z hw tr pack.hmem sub elem κY bκ trace
      (fun C hC => ZF.h_subsets_l I Z pack.reg.isLimitOrdinal pack.hset (sub.subset κ κY) C hC.1.1)
      aY₀ bY₀ (em.mp ba) (em.mp bb)
    exact ⟨e D,(ns_pos_iff_stationary_l ns _).mpr (keep D d),subimage da,subimage db⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_PreparationReflectedPartition
