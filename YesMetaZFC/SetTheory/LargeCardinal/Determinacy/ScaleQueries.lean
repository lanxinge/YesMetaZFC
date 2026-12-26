import YesMetaZFC.SetTheory.Stationary.ComparisonBranches
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ScaleComparison
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.CumulativeOmega
open scoped YesMetaZFC.Tactic.Slim

/-! # 最左分支比较的逐坐标互补树 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {ω β D U L i θ C J Y F Q T W A B H H' : M.Domain}
    (ms : Ms_scheme_d Z ω β D U L i θ C J Y F)

/-- 实数集 R 的解码图恰好是比较关系 K。 -/
structure Mq_table_d (ω B R K : M.Domain) : Prop where
  subset : M.MemberSubset R B
  relation : M.IsSetRelation I K
  read : ∃ H H', Mq_slots_d Z ω H H' ∧
    ∀ a b, Rd_entry_d a b K ↔ ∃ n x y z, M.mem n ω ∧ M.mem x B ∧ M.mem y B ∧
      KPair_d M a n x ∧ KPair_d M b n y ∧ M.mem z R ∧ Mq_code_d ω H H' z n x y

include ms in
theoremₛ mq_stage_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {δ α m R} (meas : Measurable_d I m) (tm : M.mem θ m)
    (wd : Woodin_d I δ) (low : M.mem δ β) (ad : M.mem α δ)
    (nodes : ∀ p, M.mem p W ↔ M.mem p F ∧ Rq_complement_node_d ω D Q T U i θ J θ p)
    (quad : Rd_quad_d A θ W H H') (left : Fn0_d ω ω H) (right : Fn0_d ω ω H')
    (read : ∀ x, Fn0_d ω ω x → (M.mem x R ↔ Mq_query_d Z ω A x)) : Tc_stage_d I ω α R := by
  have hw := ms.clock
  obtain ⟨_,Vδ,_,_,rd,_,rank,_⟩ := id wd
  obtain ⟨χ,ac,cd,wχ,reg,str⟩ := woodin_inaccessible_above_l I CM hw wd ad
  obtain ⟨V,rV⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  have wV := ZF.v_ordinal_mem_l I Z rV wχ
  obtain ⟨P,space⟩ := ZF.fseq_space_exists_l I Z hw α
  have pV := ZF.v_fseq_mem_l I Z rV reg.isLimitOrdinal hw wV (ZF.v_ordinal_mem_l I Z rV ac) space
  obtainₛ R₀,rel,order := ⟪r, t ∈ P | t ⊆ r⟫ using I
  have r₀V := v_relation_mem_l I rV reg.isLimitOrdinal pV (fun p hp => by
    obtain ⟨r,t,pair⟩ := rel.1 p hp
    obtain ⟨pr,pt,_⟩ := (order _ _).mp ⟨p,pair,hp⟩
    exact ⟨r,pr,t,pt,pair⟩)
  have om := meas.1.1
  have bm := om.transitive _ tm _ ms.budget.above
  have χm := om.transitive _ (om.transitive _ bm _ low) _ cd
  obtain ⟨K,rK⟩ := ZF.v_exists_l I Z om
  have regm := meas.regular_l I Z
  have lim := regm.isLimitOrdinal
  have wK := ZF.v_ordinal_mem_l I Z rK (om.transitive _ χm _ wχ)
  have θK := ZF.v_ordinal_mem_l I Z rK tm
  have yK := ZF.v_product_mem_l I Z rK lim wK θK ms.pair
  have fK := ZF.v_fseq_mem_l I Z rK lim hw wK yK ms.words
  have tK := v_subset_mem_l I rK fK (fun p hp => ((nodes p).mp hp).1)
  have real {g} (fn : Fn0_d ω ω g) : M.mem g K :=
    v_relation_mem_l I rK lim wK (fun p hp => fn.1 p hp)
  have aK : M.mem A K := by
    obtain ⟨v,hv,w,hw',ha⟩ := id quad
    have vK := ZF.v_kpair_mem_l Z lim rK (real left) (real right) hv
    have wK' := ZF.v_kpair_mem_l Z lim rK tK vK hw'
    exact ZF.v_kpair_mem_l Z lim rK θK wK' ha
  obtain ⟨X,c,R',a,xV,src⟩ := mq_source_l Z CM hw (td_cond_order_l CM order)
    wχ reg str rV pV r₀V rd.isCardinal rank cd χm regm (meas.strong_limit_l I CM) rK aK
  obtain ⟨S,f,fs,fn,good⟩ := mq_good_club_l CM s onto wd rank low ms nodes quad left right src xV
  have hereditary := ZFC.inaccessible_hereditary_l I CM hw wχ reg str rV
  exact mq_signed_l CM s onto src space order wχ reg hereditary fs fn good read

include ms in
/-- 将同一张比较表写成一个实数集。它同时通过塔高以下的各个坍缩检验。 -/
theoremₛ mq_table_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {m X Z₀ K} {b} (meas : Measurable_d I m) (tm : M.mem θ m) (base : Baire_d I ω B)
    (sign : Ms_sign_d Z b ω B X D U i θ J Y F Q Z₀ T W)
    (rel : M.IsSetRelation I K) (table : Sm_table_d ω θ Y F W B K) :
    ∃ R, Mq_table_d CM ω B R K ∧
      ∀ δ α, Woodin_d I δ → M.mem δ β → M.mem α δ → Tc_stage_d I ω α R := by
  let k := ZF.modelsKP Z
  obtain ⟨H,H',slots⟩ := mq_slots_l Z ms.clock
  obtain ⟨a,quad⟩ := rd_quad_exists_l k θ W H H'
  obtainₛ R, read := ⟪z ∈ B | Mq_query_d(ω,a,z)⟫
  have left := fn0_of_function_l k slots.left.1
  have right := fn0_of_function_l k slots.right.1
  refine ⟨R,⟨fun z hz => ((read z).mp hz).1,rel,H,H',slots,?_⟩,
    fun δ α wd low ad => mq_stage_l CM ms s onto meas tm wd low ad sign.nodes quad left right
      (fun x fx => (read _).trans (and_iff_right ((base.2 _).mpr (fn0_function_l k fx))))⟩
  intro p q
  apply (table p q).trans
  constructor
  · rintro ⟨n,hn,x,hx,y,hy,px,qy,less⟩
    obtain ⟨z,fz,code⟩ := slots.write_l Z ms.clock hn
      (fn0_of_function_l k ((base.2 _).mp hx)) (fn0_of_function_l k ((base.2 _).mp hy))
    exact ⟨n,x,y,z,hn,hx,hy,px,qy,(read _).mpr ⟨(base.2 _).mpr (fn0_function_l k fz),
      θ,W,H,H',Y,F,quad,ms.pair,ms.words,sign.tree,left,right,fz,n,hn,x,y,code,less⟩,code⟩
  · rintro ⟨n,x,y,z,hn,hx,hy,px,qy,hz,code⟩
    obtain ⟨_,θ',W',L',R',Y',F',quad',pair,space,_,_,_,fz,n',_,x',y',code',less⟩ := (read _).mp hz
    obtain ⟨rfl,rfl,rfl,rfl⟩ := quad'.unique_l quad
    have py := CM.1.eq_of_same_members Y' Y fun p => (pair p).trans (ms.pair p).symm
    subst Y'
    have ff := CM.1.eq_of_same_members F' F fun p => (space p).trans (ms.words p).symm
    subst F'
    obtain ⟨rfl,rfl,rfl⟩ := code'.unique_l Z slots fz code
    exact ⟨_,hn,_,hx,_,hy,px,qy,less⟩

end YesMetaZFC.SetTheory.LargeCardinal
