import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection
import YesMetaZFC.SetTheory.Descriptive.Analytic.Code
import YesMetaZFC.Model.SetTheory.TransfiniteChoice
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # 可数标号树的解析表示 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

variable (Jp : kpair_convention_l.Interpretation M) in
private set_predicate Mh_letter_d / mh_letter_m (J h v p) in M using Jp :=
  ⟪∃ a b ξ, np_sat_l(J,a,b,v) ∧ Formula.satisfies_orderedPairMem_iff(b,ξ,h) ∧
      OrderedPairConvention.Interpretation.satisfies_code_iff(p,a,ξ)⟫

/-- 把 ω×Γ 的实际字母收回到内部自然数。允许枚举重复，分支逆向只选择一个实际名字。 -/
theorem mh_countable_projection_l {ω Γ Y F T B A J h : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Y ω Γ)
    (words : Fseq_space_d I ω Y F) (hB : Baire_d I ω B) (hA : Fseq_space_d I ω ω A)
    (cA : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J)
    (fh : M.IsSetFunctionFromTo I h ω Γ) (onto : ∀ ξ, M.mem ξ Γ → ∃ b, Rd_entry_d b ξ h) :
    ∃ D, An_d I ω A B J D ∧ ∀ x, M.mem x D ↔ Tp_projection_d I ω ω Y F T x := by
  let ρ : Env M 2 := ⟨Fin.cases J (fun _ => h),fun _ => ω⟩
  let φ : BinarySchema 2 := {code := closedₛ mh_letter_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat v p : φ.denote ρ v p ↔ ∃ a b ξ, Np_d I J a b v ∧ Rd_entry_d b ξ h ∧ (I).Codes p a ξ :=
    readₛ mh_letter_sat_l I ..
  obtain ⟨e,fe,code⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := Y)
    (fun v hv => by
      obtain ⟨a,b,_,hb,ab⟩ := np_surj_l I hJ hv
      obtain ⟨ξ,_,bξ⟩ := fh.2.2 b hb
      obtain ⟨p,ap⟩ := (I).total a ξ
      exact ⟨p,(sat v p).mpr ⟨a,b,ξ,ab,bξ,ap⟩⟩)
    (fun v _ p p' hp hp' => by
      obtain ⟨a,b,ξ,ab,bξ,ap⟩ := (sat v p).mp hp
      obtain ⟨a',b',ξ',ab',bξ',ap'⟩ := (sat v p').mp hp'
      obtain ⟨rfl,rfl⟩ := np_injective_l I hJ ab ab'
      exact (I).unique ap (fh.1.2 b ξ' ξ bξ' bξ ▸ ap'))
    (fun v p _ hp => by
      obtain ⟨a,b,ξ,ab,bξ,ap⟩ := (sat v p).mp hp
      exact (pair p).mpr ⟨a,(np_type_l I hJ ab).1,ξ,fh.output_mem_of_pairMember bξ,ap⟩)
  have entry {v p} : Rd_entry_d v p e ↔ ∃ a b ξ, Np_d I J a b v ∧ Rd_entry_d b ξ h ∧ (I).Codes p a ξ :=
    (code v p).trans ⟨fun h => (sat v p).mp h.2,fun ⟨a,b,ξ,ab,hξ,ap⟩ =>
      ⟨(np_type_l I hJ ab).2.2,(sat v p).mpr ⟨a,b,ξ,ab,hξ,ap⟩⟩⟩
  have image p (hp : M.mem p Y) : ∃ v, M.mem v ω ∧ Rd_entry_d v p e := by
    obtain ⟨a,ha,ξ,hξ,ap⟩ := (pair p).mp hp
    obtain ⟨b,bξ⟩ := onto ξ hξ
    obtain ⟨v,hv,ab⟩ := np_total_l I hJ ha (fh.input_mem_of_pairMember bξ)
    exact ⟨v,hv,entry.mpr ⟨a,b,ξ,ab,bξ,ap⟩⟩
  have left {u q x y} (fu : M.IsSetFunctionFromTo I u ω ω) (fx : M.IsSetFunctionFromTo I x ω ω)
      (rp : Rp_d I J x y u) (recode : Fseq_recode_d I e u q) : M.IsLeftFunctionProjection I x q ω ω := by
    refine ⟨fx,fun i a => ⟨?_,?_⟩⟩
    · intro ia
      obtain ⟨v,_,iv⟩ := fu.2.2 i (fx.input_mem_of_pairMember ia)
      obtain ⟨a',b,ia',_,ab⟩ := (rp.2 i v).mp iv
      obtain ⟨p,_,vp⟩ := fe.2.2 v (fu.output_mem_of_pairMember iv)
      obtain ⟨a'',b',ξ,ab',_,ap⟩ := entry.mp vp
      have eq := (np_injective_l I hJ ab' ab).1.trans (fx.1.2 i a' a ia' ia)
      exact ⟨p,ξ,(recode.2 i p).mpr ⟨v,iv,vp⟩,eq ▸ ap⟩
    · rintro ⟨p,ξ,ip,ap⟩
      obtain ⟨v,iv,vp⟩ := (recode.2 i p).mp ip
      obtain ⟨a',b,ia',_,ab⟩ := (rp.2 i v).mp iv
      obtain ⟨a'',b',ξ',ab',_,ap'⟩ := entry.mp vp
      have eq := (np_injective_l I hJ ab ab').1.trans ((I).injective ap' ap).1
      exact eq ▸ ia'
  obtain ⟨S,pull⟩ := tr_pull_exists_l I Z e A T
  obtain ⟨R,D,body,pr,an⟩ := an_tree_l I Z (B := B) (J := J) hw hA cA S
  refine ⟨D,an,fun x => ⟨?_,?_⟩⟩
  · intro xd
    obtain ⟨xb,y,u,_,ub,rp,uR⟩ := (pr x).mp xd
    have fu := (hB.2 u).mp ub
    obtain ⟨q,fq,recode⟩ := ZF.fseq_compose_l I Z fe fu
    exact ⟨q,fq,(pull.branch_l I Z hw fe hA words fu recode).mp ((body u).mp uR).2,
      left fu ((hB.2 x).mp xb) rp recode⟩
  · rintro ⟨q,fq,branch,xq⟩
    let η : Env M 2 := ⟨Fin.cases q (fun _ => e),fun _ => ω⟩
    let ψ : BinarySchema 2 := {code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (rd_entry0_m (.bound 1) .newest (.bound 4)))}
    have query i v : ψ.denote η i v ↔ ∃ p, Rd_entry_d i p q ∧ Rd_entry_d v p e := by
      simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain ⟨u,fu,read⟩ := ZFC.uniformize_formula_l I CM ψ η (X := ω) (Y := ω) (fun i hi => by
      obtain ⟨p,hp,ip⟩ := fq.2.2 i hi
      obtain ⟨v,hv,vp⟩ := image p hp
      exact ⟨v,hv,(query i v).mpr ⟨p,ip,vp⟩⟩)
    have recode : Fseq_recode_d I e u q := by
      refine ⟨fq.1.1,fun i p => ⟨?_,?_⟩⟩
      · intro ip
        obtain ⟨v,_,iv⟩ := fu.2.2 i (fq.input_mem_of_pairMember ip)
        obtain ⟨p',ip',vp'⟩ := (query i v).mp (read i v iv)
        exact ⟨v,iv,fq.1.2 i p' p ip' ip ▸ vp'⟩
      · rintro ⟨v,iv,vp⟩
        obtain ⟨p',ip',vp'⟩ := (query i v).mp (read i v iv)
        exact fe.1.2 v p' p vp' vp ▸ ip'
    obtain ⟨x',y,fx',fy,rp⟩ := rp_decode_l I Z hJ fu
    have x'q := left fu fx' rp recode
    have ex := xq.1.1.1.eq_of_pairMember_iff Z.1 fx'.1.1 fun i a => (xq.2 i a).trans (x'q.2 i a).symm
    have ub := (hB.2 u).mpr fu
    exact (pr x).mpr ⟨(hB.2 x).mpr xq.1,y,u,(hB.2 y).mpr fy,ub,ex.symm ▸ rp,
      (body u).mpr ⟨ub,(pull.branch_l I Z hw fe hA words fu recode).mpr branch⟩⟩

end YesMetaZFC.SetTheory.Pmax
