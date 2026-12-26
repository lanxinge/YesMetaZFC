import YesMetaZFC.SetTheory.Descriptive.OrdinalGame.Reading
open scoped YesMetaZFC.Tactic.Slim

/-! # 两份避让历史可以同步前进 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Oa_out_d / oa_out_m (Y H R δ U s l) in M :=
  ⟪Oa_mark_d(Y,H,R,δ,s,l) ∧ ¬ Rd_entry_d(s,l,U)⟫

set_predicate Oa_both_d / oa_both_m (S Y H R δ U Y' H' R' δ' U' p) in M :=
  ⟪∃ s ∈ S, ∃ l r, Rd_triple_d(p,s,l,r) ∧
    Oa_out_d(Y,H,R,δ,U,s,l) ∧ Oa_out_d(Y',H',R',δ',U',s,r)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Oa_push_d / oa_push_m (ω p q) in M using J :=
  ⟪∃ s l r t u v, Rd_triple_d(p,s,l,r) ∧ Rd_triple_d(q,t,u,v) ∧
    Step_d(ω,s,t) ∧ l ⊆ u ∧ r ⊆ v⟫

variable {ω C S V Y H R δ α G U Y' H' R' δ' α' G' U' D W e : M.Domain}
    (space : Fseq_space_d I ω C S)
    (left : Oa_region_d I true ω C S V Y H R δ α G U)
    (right : Oa_region_d I false ω C S V Y' H' R' δ' α' G' U')
local_alias "both" => Oa_both_d S Y H R δ U Y' H' R' δ' U'

include space left right in
theoremₛ oa_next_l {p} (h : both p) : ∃ q, both q ∧ Oa_push_d I ω p q := by
  obtain ⟨s,hs,l,r,tr,⟨ml,ol⟩,mr,or'⟩ := h
  have combine {t a} (ht : M.mem t S) (st : Fseq_end_d I ω t s a)
      (a₁ : Oa_safe_d Y H R δ U l t) (a₂ : Oa_safe_d Y' H' R' δ' U' r t) :
      ∃ q, both q ∧ Oa_push_d I ω p q := by
    obtain ⟨u,mu,lu,ou⟩ := a₁
    obtain ⟨v,mv,rv,ov⟩ := a₂
    obtain ⟨w,uv⟩ := I.total u v
    obtain ⟨q,tw⟩ := I.total t w
    have tr' : Rd_triple_d q t u v := ⟨w,uv,tw⟩
    exact ⟨q,⟨t,ht,u,v,tr',⟨mu,ou⟩,mv,ov⟩,s,l,r,t,u,v,tr,tr',⟨a,st⟩,lu,rv⟩
  obtain ⟨n,_,fs⟩ := (space s).mp hs
  by_cases turn : M.mem n V
  · obtain ⟨a,ha,t,ht,st,safe⟩ := right.escape_l Z hs mr or' fun h =>
      (Oa_turn_d.iff_l Z fs.2.1).mp h turn
    exact combine ht st (left.defend_l Z hs ml ol ((Oa_turn_d.iff_l Z fs.2.1).mpr turn) ha st) safe
  · obtain ⟨a,ha,t,ht,st,safe⟩ := left.escape_l Z hs ml ol fun h =>
      turn ((Oa_turn_d.iff_l Z fs.2.1).mp h)
    exact combine ht st safe (right.defend_l Z hs mr or' ((Oa_turn_d.iff_l Z fs.2.1).mpr turn) ha st)

include Z in
theoremₛ oa_states_l (S Y H R δ U Y' H' R' δ' U' : M.Domain) :
    ∃ L N T, (∀ p, M.mem p T ↔ Oa_both_d S Y H R δ U Y' H' R' δ' U' p) ∧
    ∀ p s l r, M.mem p T → Rd_triple_d p s l r → M.mem s S ∧ M.mem l L ∧ M.mem r N := by
  letₛ L := ⟪𝒫((Y × δ as A))⟫ using I
  letₛ N := ⟪𝒫((Y' × δ' as B))⟫ using I
  letₛ T := ⟪p ∈ (S × (L × N as P) as Q) | Oa_both_d(S,Y,H,R,δ,U,Y',H',R',δ',U',p)⟫ using I
  refine ⟨L,N,T,fun p => (hT p).trans ⟨And.right,fun h => ⟨?_,h⟩⟩,?_⟩
  · obtain ⟨s,hs,l,r,⟨x,lr,sx⟩,⟨ml,_⟩,mr,_⟩ := h
    exact (hQ p).mpr ⟨s,hs,x,(hP x).mpr ⟨l,(hL l).mpr (ml.sub_l Z hA),r,(hN r).mpr (mr.sub_l Z hB),lr⟩,sx⟩
  · rintro p s l r hp ⟨x,lr,sx⟩
    obtain ⟨a,ha,b,hb,ab⟩ := (hQ p).mp ((hT p).mp hp).1
    obtain ⟨rfl,rfl⟩ := I.injective sx ab
    obtain ⟨u,hu,v,hv,uv⟩ := (hP x).mp hb
    obtain ⟨rfl,rfl⟩ := I.injective lr uv
    exact ⟨ha,hu,hv⟩

theoremₛ oa_coords_l {L N T f} (fn : M.IsSetFunctionFromTo I f ω T)
    (shape : ∀ p, M.mem p T → ∃ s l r, Rd_triple_d p s l r)
    (types : ∀ p s l r, M.mem p T → Rd_triple_d p s l r → M.mem s S ∧ M.mem l L ∧ M.mem r N) :
    ∃ F B A, M.IsSetFunctionFromTo I F ω S ∧ M.IsSetFunctionFromTo I B ω L ∧
      M.IsSetFunctionFromTo I A ω N ∧ ∀ i p s l r, Rd_entry_d i p f → Rd_triple_d p s l r →
      Rd_entry_d i s F ∧ Rd_entry_d i l B ∧ Rd_entry_d i r A := by
  letₛ E := ⟪L × N⟫ using I
  obtain ⟨F,Q,ff,fq,outer⟩ := ZF.function_coords_l I Z (Y := S) (Z := E) fn (by
    intro p hp
    obtain ⟨s,l,r,x,lr,sx⟩ := shape p hp
    obtain ⟨hs,hl,hr⟩ := types p s l r hp ⟨x,lr,sx⟩
    exact ⟨s,x,hs,(hE x).mpr ⟨l,hl,r,hr,lr⟩,sx⟩)
  obtain ⟨B,A,fb,fa,inner⟩ := ZF.function_coords_l I Z (Y := L) (Z := N) fq (by
    intro x hx
    obtain ⟨l,hl,r,hr,lr⟩ := (hE x).mp hx
    exact ⟨l,r,hl,hr,lr⟩)
  refine ⟨F,B,A,ff,fb,fa,?_⟩
  rintro i p s l r ip ⟨x,lr,sx⟩
  obtain ⟨is',ix⟩ := outer i p s x ip sx
  exact ⟨is',inner i x l r ix lr⟩

include space left right in
/-- 两张表不可能都允许从根一直避开。只为实际走到的局面延续标号。 -/
theoremₛ oa_root_l (hw : M.IsOmega ω) (dc : Dc_d I ω) (empty : ∀ y, ¬ M.mem y e)
    (runs : M.IsFunctionSpace I D ω C)
    (pos : Oa_rep_d true S Y H R D W) (neg : Oa_rep_d false S Y' H' R' D W) :
    Rd_entry_d e e U ∨ Rd_entry_d e e U' := by
  by_cases yes : Rd_entry_d e e U
  · exact Or.inl yes
  apply Or.inr
  apply Classical.byContradiction
  intro no
  obtain ⟨L,N,T,states,types⟩ := oa_states_l Z S Y H R δ U Y' H' R' δ' U'
  obtainₛ P,rel,read := ⟪p, q ∈ T | Oa_push_d(ω,p,q)⟫ using I
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain rfl := Z.1.eq_of_same_members e z fun y => iff_of_false (empty y) (hz y)
  have es := (space e).mpr ⟨e,zw,ds_empty_fun_l I empty⟩
  obtain ⟨w,ee⟩ := I.total e e
  obtain ⟨p,ew⟩ := I.total e w
  have init : Rd_triple_d p e e e := ⟨w,ee,ew⟩
  have pt := (states p).mpr ⟨e,es,e,e,init,⟨pos.1.root_l empty,yes⟩,neg.1.root_l empty,no⟩
  obtain ⟨f,fn,first,step⟩ := dc T P p pt (by
    intro t ht
    obtain ⟨q,hq,push⟩ := oa_next_l Z space left right ((states t).mp ht)
    exact ⟨q,(states q).mpr hq,(read t q).mpr ⟨ht,(states q).mpr hq,push⟩⟩)
  obtain ⟨F,B,A,ff,fb,fa,coords⟩ := oa_coords_l Z fn (by
    intro t ht
    obtain ⟨s,_,l,r,tr,_⟩ := (states t).mp ht
    exact ⟨s,l,r,tr⟩) types
  have consecutive i j (succ : M.SuccessorOf j i) (hi : M.mem i ω) (hj : M.mem j ω) :
      ∃ s l r t u v, Rd_entry_d i s F ∧ Rd_entry_d i l B ∧ Rd_entry_d i r A ∧
        Rd_entry_d j t F ∧ Rd_entry_d j u B ∧ Rd_entry_d j v A ∧ Step_d I ω s t ∧
        M.MemberSubset l u ∧ M.MemberSubset r v := by
    obtain ⟨x,_,ix⟩ := fn.2.2 i hi
    obtain ⟨y,_,jy⟩ := fn.2.2 j hj
    obtain ⟨_,_,s,l,r,t,u,v,tr,tr',h⟩ := (read x y).mp (step i j x y succ ix jy)
    obtain ⟨is',il,ir⟩ := coords i x s l r ix tr
    obtain ⟨jt,ju,jv⟩ := coords j y t u v jy tr'
    exact ⟨s,l,r,t,u,v,is',il,ir,jt,ju,jv,h⟩
  obtain ⟨x,fx,path⟩ := ds_path_run_l I Z hw (fun s h => (space s).mp h) ff empty
    (fun o ho => (coords _ _ _ _ _ (first o ho) init).1) (by
      intro i j s t succ is' jt
      obtain ⟨a,_,_,b,_,_,ia,_,_,jb,_,_,h,_⟩ := consecutive i j succ
        (ff.input_mem_of_pairMember is') (ff.input_mem_of_pairMember jt)
      exact ff.1.2 i a s ia is' ▸ ff.1.2 j b t jb jt ▸ h)
  have marks i s (is' : Rd_entry_d i s F) :
      (∀ l, Rd_entry_d i l B → Oa_mark_d Y H R δ s l) ∧
      (∀ r, Rd_entry_d i r A → Oa_mark_d Y' H' R' δ' s r) := by
    obtain ⟨t,ht,it⟩ := fn.2.2 i (ff.input_mem_of_pairMember is')
    obtain ⟨a,_,l,r,tr,⟨ml,_⟩,mr,_⟩ := (states t).mp ht
    obtain ⟨ia,il,ir⟩ := coords i t a l r it tr
    obtain rfl := ff.1.2 i s a is' ia
    exact ⟨fun v iv => fb.1.2 i l v il iv ▸ ml,fun v iv => fa.1.2 i r v ir iv ▸ mr⟩
  have xd := (runs x).mpr fx
  by_cases won : M.mem x W
  · obtain ⟨X,hx⟩ := oa_fiber_l Z S Y H x
    apply (pos.2 _ _ xd hx).mp won
    apply oa_read_l Z hw space ff fb fx path hx (fun i s l is' => (marks i s is').1 l)
    intro i j l r succ il jr
    obtain ⟨_,a,_,_,b,_,_,ia,_,_,jb,_,_,sub,_⟩ := consecutive i j succ
      (fb.input_mem_of_pairMember il) (fb.input_mem_of_pairMember jr)
    exact fb.1.2 i a l ia il ▸ fb.1.2 j b r jb jr ▸ sub
  · obtain ⟨X,hx⟩ := oa_fiber_l Z S Y' H' x
    apply (neg.2 _ _ xd hx).mp won
    apply oa_read_l Z hw space ff fa fx path hx (fun i s r is' => (marks i s is').2 r)
    intro i j l r succ il jr
    obtain ⟨_,_,a,_,_,b,_,_,ia,_,_,jb,_,_,sub⟩ := consecutive i j succ
      (fa.input_mem_of_pairMember il) (fa.input_mem_of_pairMember jr)
    exact fa.1.2 i a l ia il ▸ fa.1.2 j b r jb jr ▸ sub

end YesMetaZFC.SetTheory.Descriptive
