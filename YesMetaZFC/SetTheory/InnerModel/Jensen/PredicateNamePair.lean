import YesMetaZFC.SetTheory.Ord.Code.Parity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.Card.FiniteChoice
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite

/-! # 两份低序数支持的可逆合并

左乘二及其后继分别标记两份支持。内部有限多行的证书收进同一个传递界，
用一个有界矩阵核验全部标记并恢复两份原支持。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

set_predicate Ra_np_d / ra_np_m (U P Q S) in M :=
  ⟪(∀ x ∈ P, ∃ y ∈ S, Oc_tag0_d[false] (U,x,y)) ∧ (∀ x ∈ Q, ∃ y ∈ S, Oc_tag0_d[true] (U,x,y)) ∧
    ∀ y ∈ S, (∃ x ∈ P, Oc_tag0_d[false] (U,x,y)) ∨ (∃ x ∈ Q, Oc_tag0_d[true] (U,x,y))⟫

theorem ra_np_delta_l {d} (U P Q S : Term d) : (ra_np_m U P Q S).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (oc_tag0_delta_l ..))) (.conj (.forallMem _ (.existsMem _ (oc_tag0_delta_l ..)))
    (.forallMem _ (.disj (.existsMem _ (oc_tag0_delta_l ..)) (.existsMem _ (oc_tag0_delta_l ..)))))

variable (k : M.Models KP) (o : Bool) in
private set_predicate Ra_np_record_d / ra_np_record_m (ω ρ F i w) in M using k, k.1, o :=
  ⟪∃ x y v n l H G c, rd_entry0_sat_l(i,x,F) ∧ y ∈ ρ ∧ kpair0_sat_l(w,y,v) ∧
    rt_tuple0_sat_l(rowₛ[n,l,H,G,c], v) ∧ n ∈ ω ∧ Oc_double_d(ρ,n,l,H,G,x,c) ∧
    (if o then KP.succ0_sat_l(y,c) else Formula.satisfies_extensionalEq_iff_eq(y,c))⟫

private theorem ra_np_record_exists_l (Z : M.Models ZF) {ω A α B ρ F i x : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hB : Ja_value_d A α B) (lim : M.IsLimitOrdinal ρ) (nat : M.MemberSubset ω B)
    (sub : M.MemberSubset ρ B) (ix : Rd_entry_d i x F) (xr : M.mem x ρ) (o : Bool) :
    ∃ w, M.mem w B ∧ Ra_np_record_d o ω ρ F i w := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa hB).1
  obtain_dep ⟨n,nw,l,H,G,c,trace⟩ := oc_double_exists_l Z hw lim xr
  obtain_dep ⟨l',nl',lw⟩ := hw.1.2 n nw
  have eq := Structure.SuccessorOf.eq Z.1 nl' trace.1
  subst l'
  have cr := (trace.2.2.1.bound_l trace.2.2.2.2.1).2
  have hB' := rd_finite_seq_mem_l Z hw cl (nat n nw) lw (fn0_function_l k (trace.2.1.mono_target_l sub))
  have gB := rd_finite_seq_mem_l Z hw cl (nat n nw) lw (fn0_function_l k (trace.2.2.1.mono_target_l sub))
  let a : Fin 5 → {y // M.mem y B} := fun j => [⟨n,nat n nw⟩,⟨l,nat l lw⟩,⟨H,hB'⟩,⟨G,gB⟩,⟨c,sub c cr⟩].get j
  obtain_dep ⟨v,tag⟩ := rt_tuple_exists_l k (fun j => (a j).val)
  have vB := rd_tuple_mem_l k cl tag (fun j => (a j).property)
  have step : ∃ y, M.mem y ρ ∧ (if o then M.SuccessorOf y c else y = c) := by
    cases o
    · exact ⟨c,cr,rfl⟩
    · obtain_dep ⟨y,s⟩ := KP.exists_successor k c
      exact ⟨y,oc_succ_in_lim_l k lim cr s,s⟩
  obtain_dep ⟨y,yr,last⟩ := step
  obtain_dep ⟨w,pack⟩ := I.total y v
  exact ⟨w,cl .opair y v y (sub y yr) vB (sub y yr) w (rd_opair_value_l Z.1 pack),x,y,v,n,l,H,G,c,ix,yr,pack,tag,nw,trace,last⟩

private theorem ja_np_side_l (Z : M.Models ZF) {ω A α B ρ P : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hB : Ja_value_d A α B) (lim : M.IsLimitOrdinal ρ) (nat : M.MemberSubset ω B)
    (sub : M.MemberSubset ρ B) (pB : M.mem P B) (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P)
    (small : M.MemberSubset P ρ) (o : Bool) :
    ∃ U S, M.mem U B ∧ M.TransitiveSet U ∧ M.mem S B ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω S ∧ M.MemberSubset S ρ ∧
      (∀ x, M.mem x P → ∃ y, M.mem y S ∧ Oc_tag0_d o U x y) ∧
      (∀ y, M.mem y S → ∃ x, M.mem x P ∧ Oc_tag0_d o U x y) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let cl := (ja_value_closed_l K oa hB).1
  obtain_dep ⟨m,mw,size⟩ := fin
  obtain_dep ⟨n,F,nw,_,fn⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) mw size
  let η : Env M 3 := ⟨fun i => [F,ρ,ω].get i,fun _ => P⟩
  let φ : BinarySchema 3 := {code := closedₛ ra_np_record_m o (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat i w : φ.denote η i w ↔ Ra_np_record_d o ω ρ F i w := readₛ ra_np_record_sat_l k ..
  obtain_dep ⟨R,fr,rows⟩ := ZF.finite_uniformize_l I Z hw nw φ η (Y := B) (by
    intro i in'
    obtain_dep ⟨x,xP,ix⟩ := fn.1.1.2.2 i in'
    obtain_dep ⟨w,wB,h⟩ := ra_np_record_exists_l Z hw oa hB lim nat sub ix (small x xP) o
    exact ⟨w,wB,(sat i w).mpr h⟩)
  have rB := rd_finite_seq_mem_l Z hw cl pB nw fr
  obtain_dep ⟨U,uB,tu,rU⟩ := ja_transitive_enclosure_l Z hB rB
  have row {i w} (iw : Rd_entry_d i w R) : ∃ x y v, Rd_entry_d i x F ∧ M.mem y ρ ∧ KPair_d M w y v ∧ Oc_tag0_d o U x y := by
    obtain_dep ⟨x,y,v,n,l,H,G,c,ix,yr,pair,tag,nw,run,fin⟩ := (sat i w).mp (rows i w iw)
    have vU := (pair.mem_l M tu (rd_entry_transitive_l tu rU iw).2).2
    let a : Fin 5 → M.Domain := fun j => [n,l,H,G,c].get j
    have htag : Rt_tuple_d a v := tag
    have mem := Rt_tuple_d.members_l htag tu vU
    have hf {j x} (jx : Rd_entry_d j x H) := (rd_entry_transitive_l tu (mem 2) jx).2
    have hg {j x} (jx : Rd_entry_d j x G) := (rd_entry_transitive_l tu (mem 3) jx).2
    obtain_dep ⟨ω',hw',nat'⟩ := KPi.exists_omega_l K
    have nn := (nat' n).mp ((hw'.eq_l Z.1 hw).symm ▸ nw)
    exact ⟨x,y,v,ix,yr,pair,n,mem 0,l,mem 1,H,mem 2,G,mem 3,c,mem 4,nn,
      run.retarget_l tu (fun _ _ => hf) (fun _ _ => hg),fun j _ x _ jx => lim.1.mem (run.2.1.bound_l jx).2,fin⟩
  let ξ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  let ψ : BinarySchema 1 := {code := closedₛ .existsE (.existsE (.conj
    (rd_entry0_m (.bound 3) (.bound 1) (.bound 4)) (kpair0_m (.bound 1) (.bound 2) .newest)))}
  have proj i y : ψ.denote ξ i y ↔ ∃ w v, Rd_entry_d i w R ∧ KPair_d M w y v := by
    simp only [ψ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨J,fj,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ξ (source := n) (target := ρ)
    (fun i hi => by
      obtain_dep ⟨w,_,iw⟩ := fr.2.2 i hi
      obtain_dep ⟨_,y,v,_,_,pair,_⟩ := row iw
      exact ⟨y,(proj i y).mpr ⟨w,v,iw,pair⟩⟩)
    (fun i _ y y' hy hy' => by
      obtain_dep ⟨w,v,iw,pair⟩ := (proj i y).mp hy
      obtain_dep ⟨w',v',iw',pair'⟩ := (proj i y').mp hy'
      have eq := fr.1.2 i w w' iw iw'
      subst w'
      exact (kpair_injective_l M pair pair').1)
    (fun i y _ hy => by
      obtain_dep ⟨w,v,iw,pair⟩ := (proj i y).mp hy
      obtain_dep ⟨_,y',v',_,yr,pair',_⟩ := row iw
      exact (kpair_injective_l M pair' pair).1 ▸ yr)
  obtain_dep ⟨S,ran⟩ := ZF.exists_range_of_setFunction Z I fj.1 fj.2.1
  have small' y (hy : M.mem y S) := ((ran y).mp hy).elim fun _ => fj.output_mem_of_pairMember
  have image : M.IsSetFunctionFromTo I J n S := ⟨fj.1,fj.2.1,fun i hi =>
    (fj.2.2 i hi).imp fun y h => ⟨(ran y).mpr ⟨i,h.2⟩,h.2⟩⟩
  have fin' := ZF.finite_image_l I Z hw ⟨n,nw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ image
    (fun y hy => ((ran y).mp hy).imp fun i h => ⟨image.input_mem_of_pairMember h,h⟩)
  have S_B := rd_finite_mem_l Z hw cl pB fin' (fun y hy => sub y (small' y hy))
  have eval {i x y} (ix : Rd_entry_d i x F) (iy : Rd_entry_d i y J) : Oc_tag0_d o U x y := by
    obtain_dep ⟨w,v,iw,pair⟩ := (proj i y).mp ((read i y).mp iy).2
    obtain_dep ⟨x',y',v',ix',_,pair',ok⟩ := row iw
    exact fn.1.1.1.2 i x' x ix' ix ▸ (kpair_injective_l M pair' pair).1 ▸ ok
  refine ⟨U,S,uB,tu,S_B,fin',small',?_,?_⟩
  · intro x hx
    obtain_dep ⟨i,in',ix⟩ := fn.2 x hx
    obtain_dep ⟨y,yS,iy⟩ := image.2.2 i in'
    exact ⟨y,yS,eval ix iy⟩
  · intro y hy
    obtain_dep ⟨i,iy⟩ := (ran y).mp hy
    obtain_dep ⟨x,xP,ix⟩ := fn.1.1.2.2 i (fj.input_mem_of_pairMember iy)
    exact ⟨x,xP,eval ix iy⟩

/-- 两份有限低序数支持合成一个有限低序数集，解码证书全在同一低层。 -/
theorem ja_np_exists_l (Z : M.Models ZF) {ω A α B ρ P Q : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hB : Ja_value_d A α B) (lim : M.IsLimitOrdinal ρ) (nat : M.MemberSubset ω B)
    (sub : M.MemberSubset ρ B) (pB : M.mem P B) (qB : M.mem Q B)
    (fp : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (fq : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Q)
    (pr : M.MemberSubset P ρ) (qr : M.MemberSubset Q ρ) :
    ∃ U S, M.mem U B ∧ M.mem S B ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω S ∧ M.MemberSubset S ρ ∧ Ra_np_d U P Q S := by
  let k := ZF.modelsKP Z
  let cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa hB).1
  obtain_dep ⟨U,E,uB,tu,eB,fe,er,pe,ep⟩ := ja_np_side_l Z hw oa hB lim nat sub pB fp pr false
  obtain_dep ⟨V,O,vB,tv,oB,fo,orr,qo,oq⟩ := ja_np_side_l Z hw oa hB lim nat sub qB fq qr true
  obtain_dep ⟨W,wB,ww⟩ := cl.union_l k uB vB
  obtain_dep ⟨S,sB,ss⟩ := cl.union_l k eB oB
  have uw x (h : M.mem x U) := (ww x).mpr (.inl h)
  have vw x (h : M.mem x V) := (ww x).mpr (.inr h)
  have tw : M.TransitiveSet W := fun x hx y hy => ((ww x).mp hx).elim
    (fun h => uw y (tu x h y hy)) (fun h => vw y (tv x h y hy))
  refine ⟨W,S,wB,sB,ZF.finite_union_l (kp_pair_l k) Z hw fe fo ss,fun y hy => ((ss y).mp hy).elim (er y) (orr y),?_⟩
  refine ⟨fun x hx => (pe x hx).imp (fun y h => ⟨(ss y).mpr (.inl h.1),h.2.mono_l tw uw⟩),
    fun x hx => (qo x hx).imp (fun y h => ⟨(ss y).mpr (.inr h.1),h.2.mono_l tw vw⟩),?_⟩
  exact fun y hy => ((ss y).mp hy).imp (fun h => (ep y h).imp fun x hx => ⟨hx.1,hx.2.mono_l tw uw⟩)
    (fun h => (oq y h).imp fun x hx => ⟨hx.1,hx.2.mono_l tw vw⟩)

theorem Ra_np_d.unique_l (Z : M.Models ZF) {ω U V P Q P' Q' S : M.Domain} (hw : M.IsOmega ω)
    (h : Ra_np_d U P Q S) (g : Ra_np_d V P' Q' S) : P = P' ∧ Q = Q' := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have left {U V P Q P' Q'} (h : Ra_np_d U P Q S) (g : Ra_np_d V P' Q' S) : M.MemberSubset P P' := by
    intro x hx
    obtain_dep ⟨y,yS,xy⟩ := h.1 x hx
    rcases g.2.2 y yS with ⟨z,hz,zy⟩ | ⟨z,_,zy⟩
    · exact ((xy.tag_l Z hw).injective_l Z I (zy.tag_l Z hw)).2.symm ▸ hz
    · exact (Nat.zero_ne_one ((xy.tag_l Z hw).injective_l Z I (zy.tag_l Z hw)).1).elim
  have right {U V P Q P' Q'} (h : Ra_np_d U P Q S) (g : Ra_np_d V P' Q' S) : M.MemberSubset Q Q' := by
    intro x hx
    obtain_dep ⟨y,yS,xy⟩ := h.2.1 x hx
    rcases g.2.2 y yS with ⟨z,_,zy⟩ | ⟨z,hz,zy⟩
    · exact (Nat.zero_ne_one ((zy.tag_l Z hw).injective_l Z I (xy.tag_l Z hw)).1).elim
    · exact ((xy.tag_l Z hw).injective_l Z I (zy.tag_l Z hw)).2.symm ▸ hz
  exact ⟨Z.1.eq_of_same_members P P' fun x => ⟨left h g x,left g h x⟩,
    Z.1.eq_of_same_members Q Q' fun x => ⟨right h g x,right g h x⟩⟩

theorem Ra_np_d.code_unique_l (Z : M.Models ZF) {ω U V P Q S S' : M.Domain} (hw : M.IsOmega ω)
    (h : Ra_np_d U P Q S) (g : Ra_np_d V P Q S') : S = S' := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have sub {U V S S'} (h : Ra_np_d U P Q S) (g : Ra_np_d V P Q S') : M.MemberSubset S S' := by
    intro y hy
    rcases h.2.2 y hy with ⟨x,hx,tag⟩ | ⟨x,hx,tag⟩
    · obtain_dep ⟨z,hz,tag'⟩ := g.1 x hx
      exact ((tag'.tag_l Z hw).value_unique_l Z I (tag.tag_l Z hw)) ▸ hz
    · obtain_dep ⟨z,hz,tag'⟩ := g.2.1 x hx
      exact ((tag'.tag_l Z hw).value_unique_l Z I (tag.tag_l Z hw)) ▸ hz
  exact Z.1.eq_of_same_members S S' fun y => ⟨sub h g y,sub g h y⟩

end YesMetaZFC.SetTheory.InnerModel
