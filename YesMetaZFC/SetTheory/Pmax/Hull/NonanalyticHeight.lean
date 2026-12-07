import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection
import YesMetaZFC.SetTheory.Descriptive.Analytic.Code
import YesMetaZFC.Model.SetTheory.TransfiniteChoice
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Descriptive.Projective.Strict
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs

section _merged_0_CountableProjection
/-! # 可数标号树的解析表示 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨e,fe,code⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := Y)
    (fun v hv => by
      obtain_dep ⟨a,b,_,hb,ab⟩ := np_surj_l I hJ hv
      obtain_dep ⟨ξ,_,bξ⟩ := fh.2.2 b hb
      obtain_dep ⟨p,ap⟩ := (I).total a ξ
      exact ⟨p,(sat v p).mpr ⟨a,b,ξ,ab,bξ,ap⟩⟩)
    (fun v _ p p' hp hp' => by
      obtain_dep ⟨a,b,ξ,ab,bξ,ap⟩ := (sat v p).mp hp
      obtain_dep ⟨a',b',ξ',ab',bξ',ap'⟩ := (sat v p').mp hp'
      obtain ⟨rfl,rfl⟩ := np_injective_l I hJ ab ab'
      exact (I).unique ap (fh.1.2 b ξ' ξ bξ' bξ ▸ ap'))
    (fun v p _ hp => by
      obtain_dep ⟨a,b,ξ,ab,bξ,ap⟩ := (sat v p).mp hp
      exact (pair p).mpr ⟨a,(np_type_l I hJ ab).1,ξ,fh.output_mem_of_pairMember bξ,ap⟩)
  have entry {v p} : Rd_entry_d v p e ↔ ∃ a b ξ, Np_d I J a b v ∧ Rd_entry_d b ξ h ∧ (I).Codes p a ξ :=
    (code v p).trans ⟨fun h => (sat v p).mp h.2,fun ⟨a,b,ξ,ab,hξ,ap⟩ =>
      ⟨(np_type_l I hJ ab).2.2,(sat v p).mpr ⟨a,b,ξ,ab,hξ,ap⟩⟩⟩
  have image p (hp : M.mem p Y) : ∃ v, M.mem v ω ∧ Rd_entry_d v p e := by
    obtain_dep ⟨a,ha,ξ,hξ,ap⟩ := (pair p).mp hp
    obtain ⟨b,bξ⟩ := onto ξ hξ
    obtain_dep ⟨v,hv,ab⟩ := np_total_l I hJ ha (fh.input_mem_of_pairMember bξ)
    exact ⟨v,hv,entry.mpr ⟨a,b,ξ,ab,bξ,ap⟩⟩
  have left {u q x y} (fu : M.IsSetFunctionFromTo I u ω ω) (fx : M.IsSetFunctionFromTo I x ω ω)
      (rp : Rp_d I J x y u) (recode : Fseq_recode_d I e u q) : M.IsLeftFunctionProjection I x q ω ω := by
    refine ⟨fx,fun i a => ⟨?_,?_⟩⟩
    · intro ia
      obtain_dep ⟨v,_,iv⟩ := fu.2.2 i (fx.input_mem_of_pairMember ia)
      obtain_dep ⟨a',b,ia',_,ab⟩ := (rp.2 i v).mp iv
      obtain_dep ⟨p,_,vp⟩ := fe.2.2 v (fu.output_mem_of_pairMember iv)
      obtain_dep ⟨a'',b',ξ,ab',_,ap⟩ := entry.mp vp
      have eq := (np_injective_l I hJ ab' ab).1.trans (fx.1.2 i a' a ia' ia)
      exact ⟨p,ξ,(recode.2 i p).mpr ⟨v,iv,vp⟩,eq ▸ ap⟩
    · rintro ⟨p,ξ,ip,ap⟩
      obtain_dep ⟨v,iv,vp⟩ := (recode.2 i p).mp ip
      obtain_dep ⟨a',b,ia',_,ab⟩ := (rp.2 i v).mp iv
      obtain_dep ⟨a'',b',ξ',ab',_,ap'⟩ := entry.mp vp
      have eq := (np_injective_l I hJ ab ab').1.trans ((I).injective ap' ap).1
      exact eq ▸ ia'
  obtain_dep ⟨S,pull⟩ := tr_pull_exists_l I Z e A T
  obtain_dep ⟨R,D,body,pr,an⟩ := an_tree_l I Z (B := B) (J := J) hw hA cA S
  refine ⟨D,an,fun x => ⟨?_,?_⟩⟩
  · intro xd
    obtain_dep ⟨xb,y,u,_,ub,rp,uR⟩ := (pr x).mp xd
    have fu := (hB.2 u).mp ub
    obtain_dep ⟨q,fq,recode⟩ := ZF.fseq_compose_l I Z fe fu
    exact ⟨q,fq,(pull.branch_l I Z hw fe hA words fu recode).mp ((body u).mp uR).2,
      left fu ((hB.2 x).mp xb) rp recode⟩
  · rintro ⟨q,fq,branch,xq⟩
    let η : Env M 2 := ⟨Fin.cases q (fun _ => e),fun _ => ω⟩
    let ψ : BinarySchema 2 := {code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (rd_entry0_m (.bound 1) .newest (.bound 4)))}
    have query i v : ψ.denote η i v ↔ ∃ p, Rd_entry_d i p q ∧ Rd_entry_d v p e := by
      simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨u,fu,read⟩ := ZFC.uniformize_formula_l I CM ψ η (X := ω) (Y := ω) (fun i hi => by
      obtain_dep ⟨p,hp,ip⟩ := fq.2.2 i hi
      obtain_dep ⟨v,hv,vp⟩ := image p hp
      exact ⟨v,hv,(query i v).mpr ⟨p,ip,vp⟩⟩)
    have recode : Fseq_recode_d I e u q := by
      refine ⟨fq.1.1,fun i p => ⟨?_,?_⟩⟩
      · intro ip
        obtain_dep ⟨v,_,iv⟩ := fu.2.2 i (fq.input_mem_of_pairMember ip)
        obtain_dep ⟨p',ip',vp'⟩ := (query i v).mp (read i v iv)
        exact ⟨v,iv,fq.1.2 i p' p ip' ip ▸ vp'⟩
      · rintro ⟨v,iv,vp⟩
        obtain_dep ⟨p',ip',vp'⟩ := (query i v).mp (read i v iv)
        exact fe.1.2 v p' p vp' vp ▸ ip'
    obtain_dep ⟨x',y,fx',fy,rp⟩ := rp_decode_l I Z hJ fu
    have x'q := left fu fx' rp recode
    have ex := xq.1.1.1.eq_of_pairMember_iff Z.1 fx'.1.1 fun i a => (xq.2 i a).trans (x'q.2 i a).symm
    have ub := (hB.2 u).mpr fu
    exact (pr x).mpr ⟨(hB.2 x).mpr xq.1,y,u,(hB.2 y).mpr fy,ub,ex.symm ▸ rp,
      (body u).mpr ⟨ub,(pull.branch_l I Z hw fe hA words fu recode).mpr branch⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_CountableProjection

section _merged_1_NonanalyticHeight
/-! # 由一个精确非解析投影确定大坍塌的高度 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 一份固定的余解析对角集已经足够作为高度检验。 -/
theorem mh_height_test_exists_l {ω B A J : M.Domain} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (cA : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J) :
    ∃ D, Coan_d I ω A B J D ∧ ¬ An_d I ω A B J D := by
  obtain_dep ⟨o,⟨z,hz,zo⟩,oω⟩ := hB.1.exists_ordinalOne_mem
  obtain_dep ⟨_,D,_,_,co,no,_⟩ := projective_nonselfdual_l I Z hB hA cA hJ oω ⟨z,zo.predecessor_mem⟩
  exact ⟨D,(pp_one_l I Z hB.1 hA ⟨z,hz,zo⟩).mp co,fun h => no ((ps_one_l I Z hB.1 hA ⟨z,hz,zo⟩).mpr h)⟩

/-- 若传递大壳遗漏一个背景可数序数，由壳内序数界住大小的标号集就有自然数枚举。
    精确投影就有解析码，与同一个实际集合的非解析性矛盾。 -/
theorem mh_nonanalytic_height_l {ω Ω N γ Γ Y F T B A J D : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (trN : M.TransitiveSet N) (γN : M.mem γ N) (oγ : M.IsOrdinal γ)
    (small : M.CardinalLessOrEqual I Γ γ)
    (pair : M.IsCartesianProduct I Y ω Γ) (words : Fseq_space_d I ω Y F)
    (hB : Baire_d I ω B) (hA : Fseq_space_d I ω ω A) (cA : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J)
    (exactProjection : ∀ x, M.mem x D ↔ Tp_projection_d I ω ω Y F T x) (no : ¬ An_d I ω A B J D) :
    M.MemberSubset Ω N := by
  intro ξ ξΩ
  apply Classical.byContradiction
  intro ξN
  have oξ := hΩ.1.mem ξΩ
  have sub : M.MemberSubset γ ξ := by
    rcases oγ.trichotomy Z.1 oξ (KP.difference_exists_d K) (KP.intersection_exists_d K γ ξ) with eq | lt | gt
    · exact Z.1.eq_of_same_members γ ξ eq ▸ fun _ h => h
    · exact oξ.transitive γ lt
    · exact (ξN (trN γ γN ξ gt)).elim
  obtain_dep ⟨d,dd⟩ := small
  obtain_dep ⟨e,inj⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨f,ff⟩ := (hΩ.2 ξ oξ).mp ξΩ
  obtain_dep ⟨k,kk⟩ := ZF.exists_compositionInjection Z I dd inj
  obtain_dep ⟨g,gg⟩ := ZF.exists_compositionInjection Z I kk ff
  apply no
  by_cases ne : ∃ y, M.mem y Γ
  · obtain ⟨y₀,yΓ⟩ := ne
    let ρ : Env M 1 := ⟨fun _ => g,fun _ => ω⟩
    let φ : BinarySchema 1 := {
      code := closedₛ .disj (rd_entry0_m .newest (.bound 1) (.bound 2))
        (.neg (.existsE (rd_entry0_m .newest (.bound 2) (.bound 3)))) }
    have sat b y : φ.denote ρ b y ↔ Rd_entry_d y b g ∨ ¬ ∃ v, Rd_entry_d v b g := by
      simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,
        Formula.satisfies_exists_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨h,fh,get⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := ω) (Y := Γ) (fun b _ => by
      by_cases present : ∃ y, Rd_entry_d y b g
      · obtain_dep ⟨y,yb⟩ := present
        exact ⟨y,gg.1.input_mem_of_pairMember yb,(sat b y).mpr (.inl yb)⟩
      · exact ⟨y₀,yΓ,(sat b y₀).mpr (.inr present)⟩)
    have onto y (hy : M.mem y Γ) : ∃ b, Rd_entry_d b y h := by
      obtain_dep ⟨b,bω,yb⟩ := gg.1.2.2 y hy
      obtain_dep ⟨v,_,bv⟩ := fh.2.2 b bω
      rcases (sat b v).mp (get b v bv) with vb | no
      · exact ⟨b,gg.2 v y b vb yb ▸ bv⟩
      · exact (no ⟨y,yb⟩).elim
    obtain_dep ⟨E,an,proj⟩ := mh_countable_projection_l CM hw pair words hB hA cA hJ fh onto
    exact Z.1.eq_of_same_members E D (fun x => (proj x).trans (exactProjection x).symm) ▸ an
  · obtain_dep ⟨z,hz,zω⟩ := hw.1.1
    obtain_dep ⟨L,E,body,pr,an⟩ := an_tree_l I Z (B := B) (J := J) hw hA cA z
    have noE x (xe : M.mem x E) : False := by
      obtain_dep ⟨_,y,u,_,ub,_,uL⟩ := (pr x).mp xe
      obtain_dep ⟨v,rv⟩ := ZF.exists_restriction Z I u z
      have fv := rv.isSetFunctionFromTo ((hB.2 u).mp ub) (hw.transitive K z zω)
      exact hz v (((body u).mp uL).2 v ((hA v).mpr ⟨z,zω,fv⟩) ((ds_restrict_iff_l I fv ((hB.2 u).mp ub).1).mp rv))
    have noD x (xd : M.mem x D) : False := by
      obtain_dep ⟨q,fq,_,_⟩ := (exactProjection x).mp xd
      obtain_dep ⟨p,py,_⟩ := fq.2.2 z zω
      obtain_dep ⟨_,_,y,hy,_⟩ := (pair p).mp py
      exact ne ⟨y,hy⟩
    exact Z.1.eq_of_same_members E D (fun x => iff_of_false (noE x) (noD x)) ▸ an

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NonanalyticHeight
