import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.SortedSupport
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedCoherence

/-! # 任意支撑的被动测度查询
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c S j d d' f g P x a b A V n F q u χ m L : M.Domain}
variable {s T U W G T' K : M.Domain}

/-- 对可能重复的支撑，先取一个无重复支撑上的逆像，再查询被动记录。
所有变量都由被动谓词、行号、源层与临界点确定，不读原来的扩张子。 -/
set_predicate Eg_query_d / eg_query_m (ω P L X d a x) in M using (Extensional M) :=
  ⟪x ∈ X ∧ ∃ m ∈ ω, Fn0_d(m,L,a) ∧ Eg_arity_d(d,m,x) ∧
    ∃ n ∈ ω, ∃ b q T, Co_inj0_d(n,L,b) ∧ Fn0_d(m,n,q) ∧ Cp0_d(m,n,L,q,b,a) ∧
      Es_pull_d(m,n,d,q,x,T) ∧ Eg_answer_d(P,L,X,b,T)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (acc : Ra_acceptable_d k P L) (row : Eg_record_d k ω P L d F X)
include hw acc row

/-- 一个被动序列确定全部内部有限支撑的每个测度，包括非单射支撑。 -/
theoremₛ Eg_record_d.query_l (a x : M.Domain) : Eg_query_d ω P L X d a x ↔ Eg_hit_d F a x := by
  haveₛ⟨A,χ,_,_,data,_⟩ := id row
  haveₛ⟨_,_,j,b,S,idx,_,_,seq,fam⟩ := id data
  haveₛ⟨map,_,sub,_⟩ := idx.recover_l Z hw
  haveₛ⟨_,lx,_,_,crit,_,_,card,_⟩ := idx
  have coh := fam.compatible_l Z hw card.2.1 lx map crit.image sub
  have total {m u} (mw : M.mem m ω) (fu : Fn0_d m L u) :=
    (fam.2.1 u).mp ((seq u).mpr ⟨m,mw,fn0_function_l k fu⟩)
  constructor
  · rintro ⟨xx,m,mw,fa,ar,n,nw,c,q,T,inj,fq,ca,pull,yes⟩
    haveₛ⟨U,au⟩ := total mw fa
    haveₛ⟨V,cv,tv⟩ := row.positive_l Z yes
    haveₛ⟨T',pull',eq⟩ := coh m n q c a U V x mw nw xx fq inj.1 ca cv au ar
    obtain rfl := Z.1.eq_of_same_members T' T fun s => (pull' s).trans (pull s).symm
    exact ⟨U,au,eq.mp tv⟩
  intro hit
  haveₛ⟨U,au,xu⟩ := id hit
  haveₛ⟨m,mw,fn⟩ := (seq _).mp ((fam.2.1 _).mpr ⟨U,au⟩)
  have fa := fn0_of_function_l k fn
  haveₛ⟨xx,ar⟩ := data.test_l k fa hit
  haveₛ⟨n,c,q,nw,inj,_,fq,ca,_⟩ := eo_sort_l Z hw card.2.1 mw fa
  haveₛ⟨V,cv⟩ := total nw inj.1
  haveₛ⟨T,pull,eq⟩ := coh m n q c a U V x mw nw xx fq inj.1 ca cv au ar
  exact ⟨xx,m,mw,fa,ar,n,nw,c,q,T,inj,fq,ca,pull,(row.read_l Z hw acc nw inj).mpr ⟨V,cv,eq.mpr xu⟩⟩

/-- 给定任意支撑 a，直接用 P 刻画 F 在 a 处所取的集合。 -/
theoremₛ Eg_record_d.column_l (a U : M.Domain) :
    Rd_entry_d a U F ↔ (∃ n, M.mem n ω ∧ Fn0_d n L a) ∧
      ∀ x, M.mem x U ↔ Eg_query_d ω P L X d a x := by
  haveₛ⟨_,_,_,_,⟨_,_,_,_,S,_,_,_,seq,fam⟩,_⟩ := id row
  have read {V} (av : Rd_entry_d a V F) x : M.mem x V ↔ Eg_query_d ω P L X d a x := by
    rw [row.query_l Z hw acc]
    exact ⟨fun xv => ⟨V,av,xv⟩,fun ⟨W,aw,xw⟩ => fam.1.2 a W V aw av ▸ xw⟩
  constructor
  · intro au
    haveₛ⟨n,nw,fn⟩ := (seq a).mp ((fam.2.1 _).mpr ⟨U,au⟩)
    exact ⟨⟨n,nw,fn0_of_function_l k fn⟩,read au⟩
  rintro ⟨⟨n,nw,fn⟩,eq⟩
  haveₛ⟨V,av⟩ := (fam.2.1 _).mp ((seq _).mpr ⟨n,nw,fn0_function_l k fn⟩)
  exact (Z.1.eq_of_same_members V U fun x => (read av x).trans (eq x).symm) ▸ av

/-- 同一行号只能解出一张测度图。无需指定索引超幂的目标和原见证图。 -/
theoremₛ Eg_record_d.unique_l (other : Eg_record_d k ω P L d' G Y) :
    X = Y ∧ d = d' ∧ F = G := by
  obtain rfl := ja_value_unique_l K (row.level_l Z).2.1 (other.level_l Z).2.1
  obtain rfl := row.same_critical_l Z hw acc other
  haveₛ⟨_,_,_,_,⟨_,_,_,_,_,_,_,_,_,f⟩,_⟩ := id row
  haveₛ⟨_,_,_,_,⟨_,_,_,_,_,_,_,_,_,g⟩,_⟩ := id other
  exact ⟨rfl,rfl,Structure.IsSetRelation.eq_of_pairMember_iff Z.1 f.1.1 g.1.1 fun a U =>
    (row.column_l Z hw acc a U).trans (other.column_l Z hw acc a U).symm⟩

end YesMetaZFC.SetTheory.LargeCardinal
