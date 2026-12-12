import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateIndexedSupport
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNativeIndex
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneRootsBounded

/-! # 原生 Skolem 名字的序数支持

在序数实参列末尾附上公式及返回位置的自然数编号，然后编码整列。
低层只需核验一份纯隶属有界证书即可恢复公式、位置与实参。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_ns_arg_d / ra_ns_arg_m (U n l F P s j) in M using k,k.1 :=
  ⟪KP.succ0_sat_l(l,n) ∧ Ra_is_d(U,l,F,P) ∧ Fn0_d(n,U,s) ∧ rd_entry0_sat_l(n,j,F) ∧
    ∀ i ∈ n, ∀ a ∈ U, rd_entry0_sat_l(i,a,s) → rd_entry0_sat_l(i,a,F)⟫

private theorem ra_ns_arg_delta_l {d} (U n l F P s j : Term d) : (ra_ns_arg_m U n l F P s j).IsDelta0 :=
  .conj (KP.succ0_delta_l ..) <| .conj (ra_is_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

variable (k : M.Models KP) in
set_predicate Ra_ns_d / ra_ns_m (W P a i s) in M using k,k.1 :=
  ⟪a ∈ W ∧ i ∈ W ∧ s ∈ W ∧ Formula.satisfies_isTransitive_iff(W) ∧ ∃ U ∈ W, ∃ n ∈ W, ∃ l ∈ W, ∃ F ∈ W, ∃ j ∈ W,
    ∃ V ∈ W, ∃ b ∈ W, ∃ X ∈ W, ∃ η ∈ W, ∃ S ∈ W, ∃ t ∈ W, ∃ Y ∈ W, ∃ θ ∈ W,
    ∃ Q ∈ W, ∃ H ∈ W, ∃ m ∈ W, ∃ D ∈ W, ∃ r ∈ W, ∃ G ∈ W, ∃ c ∈ W, ∃ z ∈ W, ∃ T ∈ W, ∃ E ∈ W,
    Ra_ns_arg_d(U,n,l,F,P,s,j) ∧ Ra_ix_d(V,b,X,η,S,t,Y,θ,Q,H,a,m,D,r,G,c,z,i,j) ∧
    Ss1_roots0_d(W,D,m,T,E) ∧ r ∈ E⟫

theorem ra_ns_delta_l {d} (W P a i s : Term d) : (ra_ns_m W P a i s).IsDelta0 := by
  refine .conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) (.conj (Formula.isTransitive_delta0 _) ?_)))
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (ra_ns_arg_delta_l ..) (.conj (ra_ix_delta_l ..) (.conj (ss1_roots0_delta_l ..) (.mem ..)))

/-- 名字的有界核验随低层嵌入搬运。 -/
theorem Ra_ns_d.image_l (k : M.Models KP) {c R X A d S Y B j W P a i s W' P' a' i' s' : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (ww : Rd_entry_d W W' j) (pp : Rd_entry_d P P' j) (aa : Rd_entry_d a a' j) (ii : Rd_entry_d i i' j) (ss : Rd_entry_d s s' j) :
    Ra_ns_d k W P a i s ↔ Ra_ns_d k W' P' a' i' s' := by
  let ρ (W P a i s : M.Domain) : Env M 5 := ⟨fun l => [W,P,a,i,s].get l,fun _ => W⟩
  let φ := ra_ns_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have read W P a i s : Formula.satisfies (ρ W P a i s) φ ↔ Ra_ns_d k W P a i s := ra_ns_sat_l k ..
  have pc : φ.FreeClosed := by balance [ra_ns_m_freeClosed, Eq.refl]
  have image : ∀ l, Rd_entry_d ((ρ W P a i s).bound l) ((ρ W' P' a' i' s').bound l) j :=
    Fin.cases ww (Fin.cases pp (Fin.cases aa (Fin.cases ii (Fin.cases ss (fun l => l.elim0)))))
  exact (read W P a i s).symm.trans ((f.base_l _ k sx sy tx ty (ra_ns_delta_l ..) pc _ _ image).trans (read W' P' a' i' s'))

theorem Ra_ns_d.unique_l (Z : M.Models ZF) {ω W W' P a a' i i' s s' : M.Domain} (hw : M.IsOmega ω)
    (h : Ra_ns_d (ZF.modelsKP Z) W P a i s) (g : Ra_ns_d (ZF.modelsKP Z) W' P a' i' s') :
    a = a' ∧ i = i' ∧ s = s' := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨_,_,_,_,U,_,n,_,l,_,F,_,j,_,V,_,b,_,X,_,η,_,S,_,t,_,Y,_,θ,_,Q,_,H,_,m,_,D,_,r,_,G,_,c,_,z,_,T,_,E,_,hf,hi,_⟩ := h
  obtain_dep ⟨_,_,_,_,U',_,n',_,l',_,F',_,j',_,V',_,b',_,X',_,η',_,S',_,t',_,Y',_,θ',_,Q',_,H',_,m',_,D',_,r',_,G',_,c',_,z',_,T',_,E',_,hg,hj,_⟩ := g
  obtain ⟨rfl,rfl⟩ := hf.2.1.unique_l Z hw hg.2.1
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have lw := hw'.eq_l Z.1 hw ▸ (nat l).mpr hf.2.1.1
  have no := ((hw.isOrdinal k).mem lw).mem hf.1.predecessor_mem
  have en := Structure.SuccessorOf.predecessor_eq Z.1 no hf.1 hg.1
  subst n'
  have f := (fn0_function_l k hf.2.1.2.1).1
  have ej := f.2 n j j' hf.2.2.2.1 hg.2.2.2.1
  subst j'
  obtain_dep ⟨_,ha,_,ci⟩ := hi.read_l Z hw
  obtain_dep ⟨_,ha',_,cj⟩ := hj.read_l Z hw
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z ci cj
  have eq := sc_num_injective_l I Z hw ha ha'
  have sub {U U' s s'} (h : Ra_ns_arg_d U n l F P s j) (g : Ra_ns_arg_d U' n l F P s' j)
      {u x} (ux : Rd_entry_d u x s) : Rd_entry_d u x s' := by
    obtain ⟨un,xU⟩ := h.2.2.1.bound_l ux
    obtain_dep ⟨y,yU,uy⟩ := g.2.2.1.2.1 u un
    exact f.2 u y x (g.2.2.2.2 u un y yU uy) (h.2.2.2.2 u un x xU ux) ▸ uy
  exact ⟨eq,rfl,(fn0_function_l k hf.2.2.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l k hg.2.2.1).1.1
    (fun _ _ => ⟨sub hf hg,sub hg hf⟩)⟩

/-- 从实际支持读回 Skolem 名字，并恢复序数实参界。 -/
theorem Ra_ns_d.read_l (Z : M.Models ZF) {ω ρ W P a i s : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal ρ) (small : M.MemberSubset P ρ) (h : Ra_ns_d (ZF.modelsKP Z) W P a i s) :
    ∃ n m D r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a m D r ∧ M.mem i ω ∧ M.mem n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n ρ := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨_,_,_,tw,U,_,n,_,l,_,F,_,j,_,V,_,b,_,X,_,η,_,S,_,t,_,Y,_,θ,_,Q,_,H,_,m,_,D,dW,r,_,G,_,c,_,z,_,T,_,E,_,hf,hi,roots,re⟩ := h
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have lw := hw'.eq_l Z.1 hw ▸ (nat l).mpr hf.2.1.1
  have nw := hw.transitive k l lw n hf.1.predecessor_mem
  obtain_dep ⟨ha,_,iw,_⟩ := hi.read_l Z hw
  refine ⟨n,m,D,r,⟨ha,T,E,(ss1_roots0_read_l tw dW).mp roots,re⟩,iw,nw,fn0_function_l k (hf.2.2.1.retarget_l (fun u x ux => ?_))⟩
  obtain ⟨un,xU⟩ := hf.2.2.1.bound_l ux
  have ux' := hf.2.2.2.2 u un x xU ux
  obtain_dep ⟨y,yP,cert⟩ := hf.2.1.2.2.1 u (hf.2.1.2.1.bound_l ux').1 x xU ux'
  exact (cert.value_l Z hw).bound_l Z hw lim (small y yP)

/-- 低层自行构造原生名字的支持及其有界解码证书。 -/
theorem ja_ns_exists_l (Z : M.Models ZF) {ω A α B ρ a m D r i n s : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hB : Ja_value_d A α B) (lim : M.IsLimitOrdinal ρ)
    (ωρ : M.MemberSubset ω ρ) (low : M.MemberSubset ρ B) (iw : M.mem i ω) (nw : M.mem n ω)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a m D r)
    (fs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n ρ) :
    ∃ W P, M.mem W B ∧ M.mem P B ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P ρ ∧
      Ra_ns_d (ZF.modelsKP Z) W P a i s := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let nat x (hx : M.mem x ω) := low x (ωρ x hx)
  let tr := ja_value_trans_l K hB
  let cl := (ja_value_closed_l K oa hB).1
  obtain_dep ⟨ha,T,E,roots,re⟩ := ha
  obtain_dep ⟨V,b,X,η,S,t,Y,θ,Q,H,G,c,z,j,vB,bB,xB,ηB,sB,tB,yB,θB,qB,hB',gB,cB,zB,jB,ix⟩ :=
    ja_ix_exists_l Z hw oa hB nat iw ha
  obtain_dep ⟨_,hz,_,pair⟩ := ix.read_l Z hw
  obtain_dep ⟨m',_,r',_,_,ha',hg,hc,hz'⟩ := hz
  have rw := (hw.isOrdinal k).transitive m' ha'.2.1.1 r' ha'.2.2
  have zw := oc_pair_natural_l I Z hw (oc_seq_natural_l I Z hw hg.1 hc) rw hz'
  have jw := oc_pair_natural_l I Z hw zw iw pair
  obtain_dep ⟨l,nl,lw⟩ := hw.1.2 n nw
  obtain_dep ⟨F,fF,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem nw) nl fs (ωρ j jw)
  obtain_dep ⟨U,P,uB,pB,fin,small,code⟩ := ja_is_exists_l Z hw oa hB lim nat low lw fF
  have aB := rd_sformula_mem_l Z hw cl nat ha
  have s'B := rd_finite_seq_mem_l Z hw cl (nat n nw) nw (fs.mono_target_l I low)
  have fB := rd_finite_seq_mem_l Z hw cl (nat l lw) lw (fF.mono_target_l I low)
  have dB := (ha.1.mem_l M tr aB).1
  have rB := (ha.1.mem_l M tr aB).2
  have finite {Y} (sub : M.MemberSubset Y m) : M.mem Y B := rd_finite_mem_l Z hw cl aB
    (ZF.finite_subset_l I Z ⟨m,ha.2.1.1,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ sub)
    (fun x hx => nat x ((hw.isOrdinal k).transitive m ha.2.1.1 x (sub x hx)))
  let row : Fin 26 → {x // M.mem x B} := fun u => [⟨a,aB⟩,⟨i,nat i iw⟩,⟨s,s'B⟩,⟨U,uB⟩,⟨n,nat n nw⟩,⟨l,nat l lw⟩,⟨F,fB⟩,⟨j,jB⟩,
    ⟨V,vB⟩,⟨b,bB⟩,⟨X,xB⟩,⟨η,ηB⟩,⟨S,sB⟩,⟨t,tB⟩,⟨Y,yB⟩,⟨θ,θB⟩,⟨Q,qB⟩,⟨H,hB'⟩,⟨m,nat m ha.2.1.1⟩,
    ⟨D,dB⟩,⟨r,rB⟩,⟨G,gB⟩,⟨c,cB⟩,⟨z,zB⟩,⟨T,finite roots.1.1⟩,⟨E,finite roots.2.1⟩].get u
  obtain_dep ⟨J,pack⟩ := rt_tuple_exists_l k (fun u => (row u).val)
  obtain_dep ⟨W,wB,tw,jW⟩ := ja_transitive_enclosure_l Z hB (rd_tuple_mem_l k cl pack fun u => (row u).property)
  have mem := Rt_tuple_d.members_l pack tw jW
  have fn := (fn0_of_function_l k fs).retarget_l (fun u x e => (code.2.1.bound_l ((app u x).mpr (.inl e))).2)
  refine ⟨W,P,wB,pB,fin,small,mem 0,mem 1,mem 2,tw,U,mem 3,n,mem 4,l,mem 5,F,mem 6,j,mem 7,V,mem 8,b,mem 9,
    X,mem 10,η,mem 11,S,mem 12,t,mem 13,Y,mem 14,θ,mem 15,Q,mem 16,H,mem 17,m,mem 18,D,mem 19,r,mem 20,G,mem 21,c,mem 22,z,mem 23,
    T,mem 24,E,mem 25,⟨nl,code,fn,(app n j).mpr (.inr ⟨rfl,rfl⟩),fun u _ x _ ux => (app u x).mpr (.inl ux)⟩,ix,
    (ss1_roots0_read_l tw (mem 19)).mpr roots,re⟩

end YesMetaZFC.SetTheory.InnerModel
