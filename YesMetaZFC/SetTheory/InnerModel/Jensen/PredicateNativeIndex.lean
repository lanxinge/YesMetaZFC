import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNaturalCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax
import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound
import YesMetaZFC.SetTheory.Card.FiniteAdmissible
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

/-! # 原生 Σ₁ 查询编号的低层证书

逐行保留原编码，利用有限方块检查配对与折叠。给定程序和返回位置时，有界证书
读回主码使用的同一个规范自然数编号，见证全在低层。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private set_predicate Ra_ix_node_d / ra_ix_node_m (U b X P c z) in M :=
  ⟪∃ o ∈ b, ∃ p ∈ U, ∃ i ∈ b, ∃ j ∈ b, ∃ t ∈ b,
    kpair0_sat_l(c, o, p) ∧ kpair0_sat_l(p, i, j) ∧ Oc_sq_entry_d(X, P, i, j, t) ∧ Oc_sq_entry_d(X, P, o, t, z)⟫

private theorem ra_ix_node_delta_l {d} (U b X P c z : Term d) : (ra_ix_node_m U b X P c z).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (oc_sq_entry_delta_l ..) (oc_sq_entry_delta_l ..)))

variable (k : M.Models KP) in
set_predicate Ra_ix_d / ra_ix_m (U b X η P t Y θ Q H a m F r G c z i j) in M using k, k.1 :=
  ⟪KP.n0_sat_l(b) ∧ Oc_square_d(b, X, η, P) ∧ m ∈ b ∧ r ∈ m ∧ i ∈ b ∧
    kpair0_sat_l(a, F, r) ∧ Fb_program_d(U, b, m, U, F) ∧ fn0_sat_l(m, b, G) ∧
    (∀ l ∈ m, ∀ x ∈ b, rd_entry0_sat_l(l, x, G) → ∃ p ∈ U, rd_entry0_sat_l(l, p, F) ∧ Ra_ix_node_d(U, b, X, P, p, x)) ∧
    Oc_nat_seq_d(t, Y, θ, Q, H, G, c) ∧ Oc_sq_entry_d(X, P, c, r, z) ∧ Oc_sq_entry_d(X, P, z, i, j)⟫

theorem ra_ix_delta_l {d} (U b X η P t Y θ Q H a m F r G c z i j : Term d) :
    (ra_ix_m U b X η P t Y θ Q H a m F r G c z i j).IsDelta0 :=
  .conj (KP.n0_delta_l _) <| .conj (oc_square_delta_l ..) <| .conj (.mem ..) <| .conj (.mem ..) <| .conj (.mem ..) <|
    .conj (kpair0_delta_l ..) <| .conj (fb_program_delta_l ..) <| .conj (fn0_delta_l ..) <|
    .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _
      (.conj (rd_entry0_delta_l ..) (ra_ix_node_delta_l ..)))))) <|
    .conj (oc_nat_seq_delta_l ..) (.conj (oc_sq_entry_delta_l ..) (oc_sq_entry_delta_l ..))

theorem Ra_ix_d.read_l (Z : M.Models ZF) {ω U b X η P t Y θ Q H a m F r G c z i j : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_ix_d (ZF.modelsKP Z) U b X η P t Y θ Q H a m F r G c z i j) :
    let I := kp_pair_l (ZF.modelsKP Z)
    Sformula_d I ω a m F r ∧ Sc_num_d I ω a z ∧ M.mem i ω ∧ Oc_pair_d I z i j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain_dep ⟨bn,sq,mb,rm,ib,tag,prog,fn,rows,seq,zf,ji⟩ := h
  have bw := hw'.eq_l Z.1 hw ▸ (nat b).mpr bn
  have mw := hw.transitive k b bw m mb
  have Gf := fn0_function_l k fn
  have hF := ((show Fb_program_d k ω b m U F from ⟨bw,mw,prog.2.2⟩).read_l Z hw).1
  have hf : Sformula_d I ω a m F r := ⟨tag,hF,rm⟩
  have rhs {l x} (lx : Rd_entry_d l x G) : ∃ p, Rd_entry_d l p F ∧ Sc_node_d I p x := by
    obtain_dep ⟨p,_,lp,code⟩ := rows l (fn.bound_l lx).1 x (fn.bound_l lx).2 lx
    obtain_dep ⟨o,_,v,_,i,_,j,_,t,_,op,ij,it,ot⟩ := code
    exact ⟨p,lp,o,v,i,j,t,op,ij,((sq.codes_l Z i j t).mpr it).1,((sq.codes_l Z o t x).mpr ot).1⟩
  have hg : Sc_rows_d I ω m F G := ⟨Gf.mono_target_l I (hw.transitive k b bw),fun l x => ⟨
    fun lx => ⟨fn.bound_l lx |>.1,rhs lx⟩,fun ⟨lm,p,lp,pz⟩ => by
      obtain_dep ⟨y,_,ly⟩ := Gf.2.2 l lm
      obtain_dep ⟨p',lp',py⟩ := rhs ly
      have eq := hF.2.1.2.1.2 l p p' lp lp'
      subst p'
      exact sc_node_unique_l I Z py pz ▸ ly⟩⟩
  exact ⟨hf,⟨m,F,r,G,c,hf,hg,(seq.sound_l Z hw).1,((sq.codes_l Z c r z).mpr zf).1⟩,
    hw.transitive k b bw i ib,((sq.codes_l Z z i j).mpr ji).1⟩

/-- 每个合法原生查询的标号拥有实际低层证书，包含非标准有限程序。 -/
theorem ja_ix_exists_l (Z : M.Models ZF) {ω A α B a m F r i : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hB : Ja_value_d A α B) (nat : M.MemberSubset ω B) (iw : M.mem i ω)
    (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a m F r) :
    ∃ U b X η P t Y θ Q H G c z j, M.mem U B ∧ M.mem b B ∧ M.mem X B ∧ M.mem η B ∧ M.mem P B ∧
      M.mem t B ∧ M.mem Y B ∧ M.mem θ B ∧ M.mem Q B ∧ M.mem H B ∧ M.mem G B ∧ M.mem c B ∧
      M.mem z B ∧ M.mem j B ∧ Ra_ix_d (ZF.modelsKP Z) U b X η P t Y θ Q H a m F r G c z i j := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let tr := ja_value_trans_l K hB
  let cl := (ja_value_closed_l K oa hB).1
  let ow := hw.isOrdinal k
  have mw := ha.2.1.1
  have rw := ow.transitive m mw r ha.2.2
  obtain_dep ⟨z,n,F',r',G,c,ha',rest⟩ := sc_num_exists_l I Z hw ha
  obtain ⟨hm,hF,hr⟩ := sformula_unique_l I Z.1 ha' ha
  subst n F' r'
  obtain ⟨hg,seq,cz⟩ := rest
  have cw := oc_seq_natural_l I Z hw hg.1 seq
  have zw := oc_pair_natural_l I Z hw cw rw cz
  obtain_dep ⟨j,idx⟩ := oc_pair_exists_l I Z (ow.mem zw) (ow.mem iw)
  have jw := oc_pair_natural_l I Z hw zw iw idx
  obtain_dep ⟨s,sw,small⟩ := sbound_exists_l I Z hw ha.2.1
  obtain_dep ⟨v,vw,cap⟩ := oc_range_nat_bound_l Z hw mw hg.1
  obtain_dep ⟨b,bw,cap'⟩ := kp_list_omega_bound_l k hw [s,v,c,r,z,i,m]
  have top x (hx : x ∈ [s,v,c,r,z,i,m]) : M.mem x b := by
    refine cap' x hx ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have inc x (xv : M.mem x v) : M.mem x b := (ow.mem bw).transitive v (top _ (by simp)) x xv
  obtain_dep ⟨X,xp⟩ := ZF.exists_cartesianProduct Z I b b
  obtain_dep ⟨η,P,sq⟩ := oc_square_exists_l Z (ow.mem bw) xp
  obtain ⟨xB,ηB,pB⟩ := rd_nat_square_mem_l Z hw tr cl nat bw sq
  have GB := rd_finite_seq_mem_l Z hw cl (nat _ mw) mw (hg.1.mono_target_l I nat)
  have FB := (ha.1.mem_l M tr (rd_sformula_mem_l Z hw cl nat ha)).1
  obtain_dep ⟨U,uB,tu,fu⟩ := ja_transitive_enclosure_l Z hB FB
  obtain_dep ⟨U',uB',tu',_,inside⟩ := rd_finite_enclosed_l k cl uB tu [F,b,m] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with e | e | e
    · exact ja_transitive_enclosure_l Z hB (e.symm ▸ FB)
    · exact ja_transitive_enclosure_l Z hB (e.symm ▸ nat b bw)
    · exact ja_transitive_enclosure_l Z hB (e.symm ▸ nat m mw))
  have fU := inside F (by simp)
  have sU {x} (hx : M.mem x s) := (ow.mem bw).transitive s (top _ (by simp)) x hx
  have ffn : Fn0_d m U' F := fn0_of_function_l k ⟨ha.2.1.2.1.2.1,ha.2.1.2.1.2.2,fun i hi => by
    obtain_dep ⟨p,ip⟩ := (ha.2.1.2.1.2.2 i).mp hi
    exact ⟨p,(rd_entry_transitive_l tu' fU ip).2,ip⟩⟩
  have prog := fb_program_of_l k ha.2.1 bw (fun i a b h =>
    ⟨sU (small i a b h).1,sU (small i a b h).2⟩) ffn
  obtain_dep ⟨t,Y,θ,Q,H,tB,yB,θB,qB,hB',cert⟩ := ja_nat_seq_cert_l Z hw oa hB (nat c cw) hg.1 mw seq
  have hb : KP.N0_d b := by
    obtain_dep ⟨o,ho,read⟩ := KPi.exists_omega_l K
    exact (read b).mp ((ho.eq_l Z.1 hw).symm ▸ bw)
  refine ⟨U',b,X,η,P,t,Y,θ,Q,H,G,c,z,j,uB',nat b bw,xB,ηB,pB,tB,yB,θB,qB,hB',GB,nat c cw,nat z zw,nat j jw,
    hb,sq,top _ (by simp),ha.2.2,top _ (by simp),ha.1,⟨inside b (by simp),inside m (by simp),prog.2.2⟩,
    (fn0_of_function_l k hg.1).retarget_l (fun i x h => inc x (cap i x h)), ?_, cert,
    (sq.entry_l Z (top _ (by simp)) (top _ (by simp))).mpr cz,
    (sq.entry_l Z (top _ (by simp)) (top _ (by simp))).mpr idx⟩
  intro l lm x xb lx
  obtain_dep ⟨p,lp,o,q,i,j,t,op,ij,it,ot⟩ := ((hg.2 l x).mp lx).2
  have pU := (rd_entry_transitive_l tu' fU lp).2
  obtain_dep ⟨S,hS⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain_dep ⟨T,hT⟩ := ZF.exists_cartesianProduct Z I ω S
  obtain_dep ⟨o',ow',q',qS,op'⟩ := (hT p).mp (sfm_node_mem_l I Z hw hS hT
    (ow.transitive m mw l lm) (ha.2.1.2.2 l p lp))
  obtain ⟨eo,eq⟩ := kpair_injective_l M op' op
  subst o' q'
  obtain_dep ⟨i',i'w,j',j'w,ij'⟩ := (hS q).mp qS
  obtain ⟨ei,ej⟩ := kpair_injective_l M ij' ij
  subst i' j'
  have tw := oc_pair_natural_l I Z hw i'w j'w it
  have lift {a c} (aw : M.mem a ω) (cw : M.mem c ω) (sub : M.MemberSubset a c) (cb : M.mem c b) : M.mem a b := by
    rcases KP.ordinal_trichotomy_l k (ow.mem aw) (ow.mem cw) with eq | lt | lt
    · exact eq.symm ▸ cb
    · exact (ow.mem bw).transitive c cb a lt
    · exact (KP.mem_irrefl_d k c (sub c lt)).elim
  have ob := lift ow' (hg.1.output_mem_of_pairMember lx) (oc_pair_left_bound_l I Z hw ow' tw ot) xb
  have tb := lift tw (hg.1.output_mem_of_pairMember lx) (oc_pair_right_bound_l I Z hw ow' tw ot) xb
  have ib := lift i'w tw (oc_pair_left_bound_l I Z hw i'w j'w it) tb
  have jb := lift j'w tw (oc_pair_right_bound_l I Z hw i'w j'w it) tb
  exact ⟨p,pU,lp,o,ob,q,(op.mem_l M tu' pU).2,i,ib,j,jb,t,tb,op,ij,(sq.entry_l Z ib jb).mpr it,(sq.entry_l Z ob tb).mpr ot⟩

end YesMetaZFC.SetTheory.InnerModel
