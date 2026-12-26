import YesMetaZFC.SetTheory.Descriptive.Game.EvenSchedule
import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness
import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice
import YesMetaZFC.SetTheory.Ord.Code.Parity
open scoped YesMetaZFC.Tactic.Slim

/-! # 交替书写两个实数的博弈

自然数加倍和随后的一步给出两列回合。覆盖性、次序和奇偶性都在
模型的 ω 内证明，包含所有内部有限的局面。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

structure Alt_d (J : kpair_convention_l.Interpretation M) (ω L R : M.Domain) : Prop where
  first : M.IsSetInjectionFromTo J L ω ω
  second : M.IsSetInjectionFromTo J R ω ω
  zero : ∀ z, (∀ a, ¬ M.mem a z) → Rd_entry_d z z L
  same : ∀ n i j, Rd_entry_d n i L → Rd_entry_d n j R → M.SuccessorOf j i
  next : ∀ n m i j, M.SuccessorOf m n → Rd_entry_d n i R → Rd_entry_d m j L → M.SuccessorOf j i
  earlier : ∀ n m i j, M.mem n m → Rd_entry_d n i R → Rd_entry_d m j L → M.mem i j

theoremₛ alt_exists_l {ω} (hw : M.IsOmega ω) : ∃ L R, Alt_d I ω L R := by
  have kp := ZF.modelsKP hZF
  have ord := hw.members_areOrdinals kp
  obtain ⟨z,hz,zω⟩ := hw.1.1
  obtain ⟨o,so,oω⟩ := hw.1.2 z zω
  obtain ⟨t,st,tω⟩ := hw.1.2 o oω
  have one : M.IsOrdinalOne o := ⟨z,hz,so⟩
  have two : M.IsOrdinalTwo t := ⟨o,one,st⟩
  obtainₛ (point) L, fl, left := ⟪n ∈ ω ↦ i ∈ ω |
    Formula.satisfies_isOrdinalMultiplication_iff(i,t,n)⟫ using I
  case value =>
    intro n hn
    obtain ⟨i,mul,unique⟩ := ZF.ordinalMultiplication_existsUnique hZF I t (ord n hn)
    exact ⟨i,ZF.ordinalMultiplication_mem_omega hZF I hw tω hn mul,mul,fun j hj => (unique j hj).symm⟩
  obtainₛ (point) R, fr, right := ⟪n ∈ ω ↦ j ∈ ω | ∃ i, Rd_entry_d(n,i,L) ∧ KP.succ0_sat_l(j,i)⟫ using I
  case value =>
    intro n hn
    obtain ⟨i,hi,ni⟩ := fl.2.2 n hn
    obtain ⟨j,sj,hj⟩ := hw.1.2 i hi
    refine ⟨j,hj,⟨i,ni,sj⟩,?_⟩
    rintro l ⟨k,nk,sk⟩
    have eq := fl.1.2 n i k ni nk
    subst k
    exact sj.eq hZF.1 sk
  have adj n i j (ni : Rd_entry_d n i L) (nj : Rd_entry_d n j R) : M.SuccessorOf j i := by
    obtain ⟨_,k,nk,step⟩ := (right n j).mp nj
    exact (fl.1.2 n k i nk ni) ▸ step
  have less n m i j (nm : M.mem n m) (ni : Rd_entry_d n i R) (mj : Rd_entry_d m j L) : M.mem i j := by
    obtain ⟨_,k,nk,succ⟩ := (right n i).mp ni
    obtain ⟨hm,mul⟩ := (left m j).mp mj
    exact (ZF.ordinalMultiplication_mem_iff hZF I (ord t tω) (ord m hm) mul).mpr
      ⟨n,nm,k,((left n k).mp nk).2,o,st.predecessor_mem,(ZF.ordinalAddition_one_iff hZF I one).mpr succ⟩
  have il n m i (nm : M.mem n m) (ni : Rd_entry_d n i L) (mi : Rd_entry_d m i L) : False := by
    obtain ⟨j,hj,nj⟩ := fr.2.2 n (fl.input_mem_of_pairMember ni)
    exact KP.mem_irrefl_d kp i ((ord i (fl.output_mem_of_pairMember mi)).transitive j (less n m j i nm nj mi)
      i (adj n i j ni nj).predecessor_mem)
  have ir n m i (nm : M.mem n m) (ni : Rd_entry_d n i R) (mi : Rd_entry_d m i R) : False := by
    obtain ⟨j,_,mj⟩ := fl.2.2 m (fr.input_mem_of_pairMember mi)
    exact KP.mem_irrefl_d kp i ((ord i (fr.output_mem_of_pairMember mi)).transitive j (adj m j i mj mi).predecessor_mem
      i (less n m i j nm ni mj))
  refine ⟨L,R,⟨fl,?_⟩,⟨fr,?_⟩,?_,adj,?_,less⟩
  · intro n m i ni mi
    rcases (hw.isOrdinal kp).compare_eq_l hZF.1 (fl.input_mem_of_pairMember ni) (fl.input_mem_of_pairMember mi)
      with eq | nm | mn
    · exact eq
    · exact (il n m i nm ni mi).elim
    · exact (il m n i mn mi ni).elim
  · intro n m i ni mi
    rcases (hw.isOrdinal kp).compare_eq_l hZF.1 (fr.input_mem_of_pairMember ni) (fr.input_mem_of_pairMember mi)
      with eq | nm | mn
    · exact eq
    · exact (ir n m i nm ni mi).elim
    · exact (ir m n i mn mi ni).elim
  · intro a ha
    have eq := hZF.1.eq_of_empty_l ha hz
    exact (left a a).mpr ⟨eq.symm ▸ zω,(ZF.ordinalMultiplication_zero_iff hZF I (ord t tω) ha).mpr ha⟩
  · intro n m i j sm ni mj
    obtain ⟨hn,k,nk,sk⟩ := (right n i).mp ni
    obtain ⟨k',mk',add⟩ := (ZF.ordinalMultiplication_successor_iff hZF I (ord t tω) (ord n hn) sm).mp
      ((left m j).mp mj).2
    have eq := fl.1.2 n k k' nk ((left n k').mpr ⟨hn,mk'⟩)
    subst k'
    obtain ⟨i',si',sj⟩ := (ZF.ordinalAddition_two_iff hZF I two).mp add
    exact si'.eq hZF.1 sk ▸ sj

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Alt_d.even_l {ω L R} (clock : Alt_d I ω L R) (hw : M.IsOmega ω) :
    ∀ n i, Rd_entry_d n i L → Gm_even_d I ω i := by
  have all : ∀ n, M.mem n ω → ∀ i, Rd_entry_d n i L → Gm_even_d I ω i := by
    apply hw.induction
    · letₛ D := ⟪n ∈ ω | ∀ i, Rd_entry_d(n,i,L) → Gm_even_d(ω,i)⟫ using I
      exact ⟨D,hD⟩
    · intro z hz i zi
      exact (clock.first.1.1.2 z z i (clock.zero z hz) zi) ▸ gm_even_zero_l I hZF hw hz
    · intro n hn ih m succ k mk
      obtain ⟨i,hi,ni⟩ := clock.first.1.2.2 n hn
      obtain ⟨j,hj,nj⟩ := clock.second.1.2.2 n hn
      exact (gm_even_successor_l I hZF hw hj (clock.next n m j k succ nj mk)).mpr
        fun h => (gm_even_successor_l I hZF hw hi (clock.same n i j ni nj)).mp h (ih i ni)
  exact fun n i h => all n (clock.first.1.input_mem_of_pairMember h) i h

theoremₛ Alt_d.odd_l {ω L R} (clock hw) : ∀ n j, Rd_entry_d n j R → ¬ Gm_even_d I ω j := by
  intro n j nj
  obtain ⟨i,hi,ni⟩ := clock.first.1.2.2 n (clock.second.1.input_mem_of_pairMember nj)
  exact fun h => (gm_even_successor_l I hZF hw hi (clock.same n i j ni nj)).mp h (clock.even_l hZF hw n i ni)

theoremₛ Alt_d.cover_l {ω L R} (clock hw) :
    ∀ i, M.mem i ω → (∃ n, Rd_entry_d n i L) ∨ (∃ n, Rd_entry_d n i R) := by
  apply hw.induction
  · letₛ D := ⟪i ∈ ω | (∃ n, Rd_entry_d(n,i,L)) ∨ (∃ n, Rd_entry_d(n,i,R))⟫
    exact ⟨D,hD⟩
  · exact fun z hz => Or.inl ⟨z,clock.zero z hz⟩
  · intro i _ ih j succ
    rcases ih with ⟨n,ni⟩ | ⟨n,ni⟩
    · obtain ⟨k,_,nk⟩ := clock.second.1.2.2 n (clock.first.1.input_mem_of_pairMember ni)
      exact Or.inr ⟨n,(clock.same n i k ni nk).eq hZF.1 succ ▸ nk⟩
    · obtain ⟨m,sm,hm⟩ := hw.1.2 n (clock.second.1.input_mem_of_pairMember ni)
      obtain ⟨k,_,mk⟩ := clock.first.1.2.2 m hm
      exact Or.inl ⟨m,(clock.next n m i k sm ni mk).eq hZF.1 succ ▸ mk⟩

/-- 对手可在单射指定的所有自己回合逐项写入任意给定实数。 -/
theoremₛ alt_write_l {ω F J A x} (hw : M.IsOmega ω) (space : Fseq_space_d I ω ω F)
    (slots : M.IsSetInjectionFromTo I A ω ω) (fx : M.IsSetFunctionFromTo I x ω ω)
    {b : Bool} (own : ∀ n i, Rd_entry_d n i A → (if b then M.mem i J else ¬ M.mem i J)) :
    ∃ σ, Fn0_d F ω σ ∧ ∀ y, M.IsSetFunctionFromTo I y ω ω →
      Cg_follows_d I b ω J σ y → Re_d I A y x := by
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨w,fw,code⟩ := nv_encode_l I hZF slots fx hz
  obtainₛ (point) σ,fn,read := ⟪s ∈ F ↦ v ∈ ω | ∃ i ∈ ω, Fn0_d(i,ω,s) ∧ Rd_entry_d(i,v,w)⟫ using I
  case value =>
    intro s hs
    obtain ⟨i,hi,fs⟩ := (space s).mp hs
    obtain ⟨v,hv,iv⟩ := fw.2.2 i hi
    refine ⟨v,hv,⟨i,hi,fn0_of_function_l (ZF.modelsKP hZF) fs,iv⟩,?_⟩
    rintro u ⟨j,_,gs,ju⟩
    have eq := fs.2.1.eq hZF.1 (fn0_function_l (ZF.modelsKP hZF) gs).2.1
    subst j
    exact fw.1.2 i v u iv ju
  refine ⟨σ,fn0_of_function_l (ZF.modelsKP hZF) fn,fun y fy follows => ⟨fx.1.1,?_⟩⟩
  have same n i (ni : Rd_entry_d n i A) v : Rd_entry_d i v w ↔ Rd_entry_d i v y := by
    have hi := slots.1.output_mem_of_pairMember ni
    obtain ⟨s,fs,cut,_⟩ := ds_prefix_l I hZF hw fy hi
    obtain ⟨u,_,iu⟩ := fy.2.2 i hi
    have su := follows i hi (own n i ni) s cut u iu
    have hs := (space s).mpr ⟨i,hi,fs⟩
    obtain ⟨t,_,it⟩ := fw.2.2 i hi
    have eq := fn.1.2 s u t su ((read s t).mpr ⟨hs,i,hi,fn0_of_function_l (ZF.modelsKP hZF) fs,it⟩)
    subst u
    exact ⟨fun iv => fw.1.2 i t v it iv ▸ iu,fun iv => fy.1.2 i t v iu iv ▸ it⟩
  intro n v
  constructor
  · intro nv
    obtain ⟨i,ni,iv⟩ := (code n v (fx.input_mem_of_pairMember nv)).mpr nv
    exact ⟨i,ni,(same n i ni v).mp iv⟩
  · rintro ⟨i,ni,iv⟩
    exact (code n v (slots.1.input_mem_of_pairMember ni)).mp ⟨i,ni,(same n i ni v).mpr iv⟩

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

structure Alt_base_d (J : kpair_convention_l.Interpretation M) (ω B F E V L R : M.Domain) : Prop where
  baire : Baire_d J ω B
  space : Fseq_space_d J ω ω F
  number : M.IsSetInjectionFromTo J E F ω
  turns : ∀ n, M.mem n V ↔ M.mem n ω ∧ Gm_even_d J ω n
  clock : Alt_d J ω L R

variable (J : kpair_convention_l.Interpretation M) (b : Bool) in
/-- u 总是第一方所写的实数，v 总是第二方所写的实数。 -/
set_predicate Alt_reply_d / alt_reply_m (ω B F E V L R r u v) in M using J :=
  ⟪∃ w ∈ B, Re_d(L,w,u) ∧ Re_d(R,w,v) ∧ Gs_follows_d[b] (ω,F,E,V,r,w)⟫

theoremₛ alt_base_l {ω B} (space : Baire_d I ω B) : ∃ F E V L R, Alt_base_d I ω B F E V L R := by
  obtain ⟨F,hF⟩ := ZF.fseq_space_exists_l I hZF space.1 ω
  obtain ⟨E,V,num,sub,par⟩ := gs_setup_l I hZF space.1 hF
  obtain ⟨L,R,clock⟩ := alt_exists_l hZF space.1
  exact ⟨F,E,V,L,R,space,hF,num.function,
    fun n => ⟨fun hn => ⟨sub n hn,(par n (sub n hn)).mp hn⟩,fun h => (par n h.1).mpr h.2⟩,clock⟩

variable {ω B F E V L R : M.Domain} (base : Alt_base_d I ω B F E V L R)
include base

theoremₛ Alt_base_d.parity_l : ∀ i, M.mem i ω → (M.mem i V ↔ Gm_even_d I ω i) :=
  fun i hi => (base.turns i).trans (and_iff_right hi)

/-- 将一对给定实数交织成对局，分别在偶数位和奇数位读回。 -/
theoremₛ Alt_base_d.interleave_l {u v} (hu : M.mem u B) (hv : M.mem v B) :
    ∃ w, M.mem w B ∧ Re_d I L w u ∧ Re_d I R w v := by
  have hw := base.baire.1
  obtain ⟨σ,fs,first⟩ := alt_write_l hZF (b := true) (J := V) hw base.space base.clock.first
    ((base.baire.2 _).mp hu) (fun n i ni => (base.turns i).mpr
      ⟨base.clock.first.1.output_mem_of_pairMember ni,base.clock.even_l hZF hw n i ni⟩)
  obtain ⟨τ,ft,second⟩ := alt_write_l hZF (b := false) (J := V) hw base.space base.clock.second
    ((base.baire.2 _).mp hv) (fun n i ni h => base.clock.odd_l hZF hw n i ni ((base.turns i).mp h).2)
  obtain ⟨w,fw,sw,tw⟩ := cg_battle_l hZF (J := V) hw base.space fs ft
  exact ⟨w,(base.baire.2 w).mpr fw,first _ fw sw,second _ fw tw⟩

theoremₛ Alt_base_d.first_l {r v} (hr : M.mem r B) (hv : M.mem v B) :
    ∃ u, M.mem u B ∧ Alt_reply_d I true ω B F E V L R r u v := by
  have kp := ZF.modelsKP hZF
  have hw := base.baire.1
  obtain ⟨σ,decode⟩ := gs_decode_l I hZF base.number.1 ((base.baire.2 r).mp hr)
  obtain ⟨τ,fn,read⟩ := alt_write_l hZF (b := false) (J := V) hw base.space base.clock.second
    ((base.baire.2 v).mp hv) (fun n i h hi => base.clock.odd_l hZF hw n i h ((base.turns i).mp hi).2)
  obtain ⟨w,fw,c,d⟩ := cg_battle_l hZF (J := V) hw base.space (fn0_of_function_l kp decode.1) fn
  obtain ⟨u,fu,left⟩ := re_exists_l I hZF base.clock.first.1 fw
  exact ⟨u,(base.baire.2 u).mpr fu,w,(base.baire.2 w).mpr fw,left,read w fw d,
    (gs_follows_iff_l kp true hw base.space base.number.1 (base.parity_l hZF) decode fw).mpr
      ((cg_follows_gm_l hZF base.turns).mp c)⟩

theoremₛ Alt_base_d.second_l {r u} (hr : M.mem r B) (hu : M.mem u B) :
    ∃ v, M.mem v B ∧ Alt_reply_d I false ω B F E V L R r u v := by
  have kp := ZF.modelsKP hZF
  have hw := base.baire.1
  obtain ⟨τ,decode⟩ := gs_decode_l I hZF base.number.1 ((base.baire.2 r).mp hr)
  obtain ⟨σ,fn,read⟩ := alt_write_l hZF (b := true) (J := V) hw base.space base.clock.first
    ((base.baire.2 u).mp hu) (fun n i h => (base.turns i).mpr
      ⟨base.clock.first.1.output_mem_of_pairMember h,base.clock.even_l hZF hw n i h⟩)
  obtain ⟨w,fw,c,d⟩ := cg_battle_l hZF (J := V) hw base.space fn (fn0_of_function_l kp decode.1)
  obtain ⟨v,fv,right⟩ := re_exists_l I hZF base.clock.second.1 fw
  exact ⟨v,(base.baire.2 v).mpr fv,w,(base.baire.2 w).mpr fw,read w fw c,right,
    (gs_follows_iff_l kp false hw base.space base.number.1 (base.parity_l hZF) decode fw).mpr
      ((cg_follows_gm_l hZF base.turns).mp d)⟩

/-- 任意内部二元胜负关系，由交替书写博弈选出一方的实数应答码。 -/
theoremₛ Alt_base_d.compare_l (ad : AD_d I) (P : M.Domain) :
    (∃ r, M.mem r B ∧ ∀ u v, M.mem u B → M.mem v B →
      Alt_reply_d I true ω B F E V L R r u v → ¬ Rd_entry_d u v P) ∨
    (∃ r, M.mem r B ∧ ∀ u v, M.mem u B → M.mem v B →
      Alt_reply_d I false ω B F E V L R r u v → Rd_entry_d u v P) := by
  letₛ X := ⟪w ∈ B | ¬ (∃ u ∈ B, ∃ v ∈ B, Re_d(L,w,u) ∧ Re_d(R,w,v) ∧ Rd_entry_d(u,v,P))⟫ using I
  have det := (ad_iff_l I hZF.1 base.baire base.space).mp ad X (fun w hw => ((hX w).mp hw).1)
  rcases (gs_det_iff_l hZF base.baire base.space base.number (base.parity_l hZF)).mp det with
      ⟨r,hr,win⟩ | ⟨r,hr,win⟩
  · refine Or.inl ⟨r,hr,?_⟩
    rintro u v hu hv ⟨w,hw,left,right,follows⟩ uv
    exact ((hX w).mp (win w hw follows)).2 ⟨u,hu,v,hv,left,right,uv⟩
  · refine Or.inr ⟨r,hr,?_⟩
    rintro u v _ _ ⟨w,hw,left,right,follows⟩
    apply Classical.byContradiction
    intro neg
    refine win w hw follows ((hX w).mpr ⟨hw,?_⟩)
    rintro ⟨u',_,v',_,l,r,uv⟩
    have eu := re_unique_l I hZF.1 l left
    have ev := re_unique_l I hZF.1 r right
    exact neg (eu ▸ ev ▸ uv)

end YesMetaZFC.SetTheory.Descriptive
