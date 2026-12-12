import YesMetaZFC.SetTheory.Ord.Code.FiniteTail
import YesMetaZFC.SetTheory.Ord.Code.FiniteCertificate

/-! # 限序数内的自然数索引

保持序数的零或极限部分，把其自然数尾与索引典范配对。这样任意内部自然数
均可作标签，配对不越出原限序数。两条后继列和自然数方块给出有界核验。 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

def Oc_index_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω i a b : M.Domain) : Prop :=
  ∃ c n m, (Num_d 0 c ∨ M.IsLimitOrdinal c) ∧ M.mem i ω ∧ M.mem n ω ∧ M.mem m ω ∧
    M.IsOrdinalAddition I a c n ∧ Oc_pair_d I i n m ∧ M.IsOrdinalAddition I b c m

variable (k : M.Models KP) in
set_predicate Oc_index0_d / oc_index0_m (U i a b) in M using k :=
  ⟪∃ c ∈ U, ∃ n ∈ U, ∃ m ∈ U, ∃ l ∈ U, ∃ s ∈ U, ∃ F ∈ U, ∃ G ∈ U,
    ∃ t ∈ U, ∃ X ∈ U, ∃ η ∈ U, ∃ P ∈ U,
    Oc_tail_d(U,c,n,l,F,a) ∧ Oc_tail_d(U,c,m,s,G,b) ∧ KP.n0_sat_l(t) ∧ i ∈ t ∧ n ∈ t ∧
    Oc_square_d(t,X,η,P) ∧ Oc_sq_entry_d(X,P,i,n,m)⟫

theorem oc_index0_delta_l {d} (U i a b : Term d) : (oc_index0_m U i a b).IsDelta0 := by
  unfold oc_index0_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (oc_tail_delta_l ..) (.conj (oc_tail_delta_l ..) (.conj (KP.n0_delta_l _)
    (.conj (.mem ..) (.conj (.mem ..) (.conj (oc_square_delta_l ..) (oc_sq_entry_delta_l ..))))))

theorem Oc_index0_d.mono_l {U V i a b : M.Domain} (h : Oc_index0_d U i a b) (sub : M.MemberSubset U V) :
    Oc_index0_d V i a b := by
  obtain_dep ⟨c,cU,n,nU,m,mU,l,lU,s,sU,F,fU,G,gU,t,tU,X,xU,η,ηU,P,pU,ha,hb,tn,it,nt,sq,pair⟩ := h
  exact ⟨c,sub c cU,n,sub n nU,m,sub m mU,l,sub l lU,s,sub s sU,F,sub F fU,G,sub G gU,t,sub t tU,
    X,sub X xU,η,sub η ηU,P,sub P pU,ha.mono_l sub,hb.mono_l sub,tn,it,nt,sq,pair⟩

theorem Oc_index0_d.value_l (Z : M.Models ZF) {ω U i a b : M.Domain} (hw : M.IsOmega ω) (h : Oc_index0_d U i a b) :
    Oc_index_d (kp_pair_l (ZF.modelsKP Z)) ω i a b := by
  obtain_dep ⟨c,_,n,_,m,_,l,_,s,_,F,_,G,_,t,_,X,_,η,_,P,_,ha,hb,tn,it,nt,sq,pair⟩ := h
  obtain_dep ⟨nw,base,add⟩ := ha.value_l Z hw
  obtain_dep ⟨mw,_,add'⟩ := hb.value_l Z hw
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have tw := hw'.eq_l Z.1 hw ▸ (nat t).mpr tn
  exact ⟨c,n,m,base,hw.transitive (ZF.modelsKP Z) t tw i it,nw,mw,add,(sq.entry_l Z it nt).mp pair,add'⟩

theorem Oc_index_d.injective_l (Z : M.Models ZF) {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {ω i j a b x : M.Domain} (hw : M.IsOmega ω) (h : Oc_index_d I ω i a x) (g : Oc_index_d I ω j b x) :
    i = j ∧ a = b := by
  obtain_dep ⟨c,n,m,hc,_,nw,mw,ha,hm,hx⟩ := h
  obtain_dep ⟨d,p,q,hd,_,_,qw,hb,hq,hy⟩ := g
  obtain ⟨rfl,rfl⟩ := oc_tail_coordinates_l Z I hw mw qw hc hd hx hy
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z hm hq
  obtain_dep ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique Z I c ((hw.isOrdinal (ZF.modelsKP Z)).mem nw)
  exact ⟨rfl,(uniq a ha).trans (uniq b hb).symm⟩

theorem Oc_index_d.unique_l (Z : M.Models ZF) {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {ω i a b x : M.Domain} (hw : M.IsOmega ω) (h : Oc_index_d I ω i a b) (g : Oc_index_d I ω i a x) : b = x := by
  obtain_dep ⟨c,n,m,hc,_,nw,mw,ha,hm,hb⟩ := h
  obtain_dep ⟨d,p,q,hd,_,pw,_,ha',hq,hx⟩ := g
  obtain ⟨rfl,rfl⟩ := oc_tail_coordinates_l Z I hw nw pw hc hd ha ha'
  have eq := oc_pair_unique_l I Z hm hq
  subst q
  obtain_dep ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique Z I c ((hw.isOrdinal (ZF.modelsKP Z)).mem mw)
  exact (uniq b hb).trans (uniq x hx).symm

/-- 解码也保留限序数界。 -/
theorem Oc_index_d.bound_l (Z : M.Models ZF) {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {ω ρ i a b : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ρ) (br : M.mem b ρ)
    (h : Oc_index_d I ω i a b) : M.mem a ρ := by
  obtain_dep ⟨c,n,m,_,_,nw,mw,ha,_,hb⟩ := h
  have cr := (ZF.ordinalAddition_left_eq_or_mem Z I ((hw.isOrdinal (ZF.modelsKP Z)).mem mw) hb).elim
    (fun e => e ▸ br) (lim.1.transitive b br c)
  balance [ZF.oa_finite_bound_l]

end YesMetaZFC.SetTheory
