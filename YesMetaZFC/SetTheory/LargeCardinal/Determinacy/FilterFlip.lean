import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.FilterDigits
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ComparisonFlip
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd
open scoped YesMetaZFC.Tactic.Slim

/-! # 在同一判定条件下翻转一个新的位置 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω δ P R : M.Domain} (hw : M.IsOmega ω) (space : Fseq_space_d I ω δ P)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
variable {L h : M.Domain} (fh : Fn0_d δ ω h)
    (lab : ∀ p t, Rd_entry_d p t L ↔ ∃ n, M.mem n ω ∧ Fn0_d n δ p ∧ Cp0_d n δ ω p h t)
variable {o a : M.Domain}

include hw space order in
private theoremₛ mf_swap_l {b} (hb : M.mem b P) (od : M.mem o δ) (ad : M.mem a δ) :
    ∃ n p q A, M.mem n ω ∧ M.mem p P ∧ M.mem q P ∧
      M.MemberSubset b p ∧ M.MemberSubset b q ∧ Rd_entry_d n o p ∧ Rd_entry_d n a q ∧
      Aut_d M P R P A ∧ Rd_entry_d q p A ∧
      (∀ r t, Rd_entry_d r t A → Rd_entry_d t r A) ∧
      ∀ r t i v, Rd_entry_d r t A → Rd_entry_d i v r → i ≠ n → Rd_entry_d i v t := by
  classical
  obtain ⟨n,nw,fb⟩ := (space _).mp hb
  obtain ⟨m,p,mw,fp,ep⟩ := ZF.fseq_end_exists_l I Z hw nw fb od
  obtain ⟨l,q,lw,fq,eq⟩ := ZF.fseq_end_exists_l I Z hw nw fb ad
  have pp := (space p).mpr ⟨m,mw,fp⟩
  have qp := (space q).mpr ⟨l,lw,fq⟩
  have left := ep.entries_l I Z.1 fb.2.1
  have right := eq.entries_l I Z.1 fb.2.1
  have no := (left n o).mpr (.inr ⟨rfl,rfl⟩)
  have na := (right n a).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨A,aut,law,rev,_⟩ := fseq_swap_l Z hw space order pp qp
  have shift i v (ne : i ≠ n) : Fs_val_d p q i v v := by
    by_cases h : ∃ x y, Entry_d M i x p ∧ Entry_d M i y q
    · obtain ⟨x,y,ix,iy⟩ := h
      have xb := ((left _ _).mp ix).resolve_right fun e => ne e.1
      have yb := ((right _ _).mp iy).resolve_right fun e => ne e.1
      obtain rfl := fb.1.2 _ _ _ xb yb
      refine .inl ⟨x,x,ix,iy,?_⟩
      by_cases vx : v = x
      · exact .inl ⟨vx,vx⟩
      · exact .inr (.inr ⟨vx,vx,rfl⟩)
    · exact .inr ⟨h,rfl⟩
  have sw : Fs_swap_d p q p q := by
    refine ⟨fq.1.1,fun i v => ⟨?_,?_⟩⟩
    · intro iv
      by_cases h : i = n
      · subst i
        exact ⟨o,no,.inl ⟨o,a,no,na,.inl ⟨rfl,fq.1.2 _ _ _ iv na⟩⟩⟩
      · exact ⟨v,(left _ _).mpr (.inl (((right _ _).mp iv).resolve_right fun e => h e.1)),shift _ _ h⟩
    · rintro ⟨u,iu,uv⟩
      by_cases h : i = n
      · subst i
        have ua : Fs_val_d p q n u a := .inl ⟨o,a,no,na,.inl ⟨fp.1.2 _ _ _ iu no,rfl⟩⟩
        exact Fs_val_d.unique_l fp.1.2 fq.1.2 ua uv ▸ na
      · have iq := (right _ _).mpr (.inl (((left _ _).mp iu).resolve_right fun e => h e.1))
        exact Fs_val_d.unique_l fp.1.2 fq.1.2 (shift i u h) uv ▸ iq
  exact ⟨n,p,q,A,nw,pp,qp,ep.subset_l I,eq.subset_l I,no,na,aut,rev _ _ ((law _ _).mpr ⟨pp,sw⟩),
    rev,fun r t i v rt iv ne => (((law _ _).mp rt).2.2 _ _).mpr ⟨v,iv,shift _ _ ne⟩⟩

include hw space order fh lab in
/-- 在任何可数稠密表下，找到两个均被接受的实数，它们只在原条件
结束后的第一个位置不同。 -/
theoremₛ mf_two_l {b D} (hb : M.mem b P) (dense : Ul_dense_d ω P R D)
    (od : M.mem o δ) (ad : M.mem a δ) (limit : a ≠ o)
    (ho : Rd_entry_d o o h) (ha : Rd_entry_d a a h) :
    ∃ n x y, M.mem n ω ∧ Fn0_d ω ω x ∧ Fn0_d ω ω y ∧ Mm_flip_d ω o n x y ∧
      (∃ H, Ul_filter_d P R H ∧ M.mem b H ∧ Ul_meets_d ω H D ∧ Ul_read_d ω L H x) ∧
      (∃ K, Ul_filter_d P R K ∧ M.mem b K ∧ Ul_meets_d ω K D ∧ Ul_read_d ω L K y) := by
  obtain ⟨n,p,q,A,nw,pp,qp,bp,bq,no,na,aut,qp₀,rev,shift⟩ := mf_swap_l CM hw space order hb od ad
  obtain ⟨H,K,hf,kf,ph,hd,kd,long,keep⟩ := mf_filters_l CM hw space order aut dense ⟨o,od⟩ pp
  have qk := (keep _).mpr ⟨p,ph,qp₀⟩
  have bh := hf.2.2.1 p ph b hb ((order _ _).mpr ⟨pp,hb,bp⟩)
  have bk := kf.2.2.1 q qk b hb ((order _ _).mpr ⟨qp,hb,bq⟩)
  have shared i (iw : M.mem i ω) (ne : i ≠ n) :
      ∃ r t v, M.mem r H ∧ M.mem t K ∧ Rd_entry_d i v r ∧ Rd_entry_d i v t := by
    obtain ⟨r,rh,v,iv⟩ := long i iw
    obtain ⟨t,rt⟩ := aut.total r (hf.1 r rh)
    exact ⟨r,t,v,rh,(keep _).mpr ⟨r,rh,rev _ _ rt⟩,iv,shift _ _ _ _ rt iv ne⟩
  have long' i (iw : M.mem i ω) : ∃ t, M.mem t K ∧ ∃ v, Rd_entry_d i v t := by
    by_cases h : i = n
    · subst i
      exact ⟨q,qk,a,na⟩
    obtain ⟨_,t,v,_,tk,_,iv⟩ := shared _ iw h
    exact ⟨t,tk,v,iv⟩
  obtain ⟨x,fx,rx,l⟩ := mf_read_l CM hw space order fh lab hf long
  obtain ⟨y,fy,ry,r⟩ := mf_read_l CM hw space order fh lab kf long'
  refine ⟨n,x,y,nw,fx,fy,⟨l _ _ _ _ ph no ho,fun h => limit
    ((fn0_function_l (ZF.modelsKP Z) fy).1.2 _ _ _ (r _ _ _ _ qk na ha) h),?_⟩,
    ⟨H,hf,bh,hd,rx⟩,K,kf,bk,kd,ry⟩
  intro i iw ne u iu
  obtain ⟨s,t,v,sh,tk,is',it⟩ := shared i iw ne
  obtain ⟨_,_,fs⟩ := (space _).mp (hf.1 _ sh)
  obtain ⟨d,_,vd⟩ := fh.2.1 v (fs.output_mem_of_pairMember is')
  have du := (fn0_function_l (ZF.modelsKP Z) fx).1.2 _ _ _ (l _ _ _ _ sh is' vd) iu
  exact du ▸ r _ _ _ _ tk it vd

end YesMetaZFC.SetTheory.LargeCardinal
