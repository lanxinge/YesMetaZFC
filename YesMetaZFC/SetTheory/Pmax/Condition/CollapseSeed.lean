import YesMetaZFC.SetTheory.Pmax.Condition.RootSupport
import YesMetaZFC.SetTheory.Pmax.Condition.CollapseNS

/-! # 原历史、末端和固定根共用一个壳参数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

set_predicate Co_member0_d / co_member0_m (d Y R) in M using (Extensional M) :=
  ⟪Smdl0_d(d,Y,R) ∧ Formula.satisfies_isTransitive_iff(Y) ∧
    ∀ x ∈ Y, ∀ y ∈ Y, rd_entry0_sat_l(x,y,R) ↔ x ∈ y⟫

theorem co_member0_delta_l {n} (d Y R : Term n) : (co_member0_m d Y R).IsDelta0 :=
  .conj (smdl0_delta_l ..) (.conj (Formula.isTransitive_delta0 ..) (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.mem ..)))))

theorem co_member0_iff_l (kp : M.Models KP) {d Y R : M.Domain} :
    Co_member0_d d Y R ↔ M.TransitiveSet Y ∧ Smem_d (kp_pair_l kp) d Y R := by
  constructor
  · rintro ⟨model,tr,read⟩
    have src := (smdl0_iff_l kp).mp model
    exact ⟨tr,src,fun x y => ⟨fun h => ⟨(src.2.2.2 x y h).1,(src.2.2.2 x y h).2,
      (read x (src.2.2.2 x y h).1 y (src.2.2.2 x y h).2).mp h⟩,fun ⟨hx,hy,h⟩ => (read x hx y hy).mpr h⟩⟩
  · rintro ⟨tr,src⟩
    exact ⟨(smdl0_iff_l kp).mpr src.1,tr,fun x hx y hy => (src.2 x y).trans (by simp [hx,hy])⟩

/-- 原根、末模型、末箭头和两个参数像用同一份历史的表验证。 -/
set_predicate Co_c1_last0_d / co_c1_last0_m (v:29) in M using (Extensional M) :=
  ⟪KP.succ0_sat_l(v[4] ,v[18]) ∧ rd_entry0_sat_l(v[8] ,v[25] ,v[6]) ∧ rd_entry0_sat_l(v[18] ,v[20] ,v[6]) ∧
    Co_member0_d(v[20] ,v[21] ,v[22]) ∧ It_map0_d(v[7] ,v[8] ,v[18] ,v[23]) ∧
    rd_entry0_sat_l(v[9] ,v[18] ,v[23]) ∧ rd_entry0_sat_l(v[10] ,v[24] ,v[23]) ∧
    rd_entry0_sat_l(v[26] ,v[27] ,v[23]) ∧ Co_ns_trace0_d(v[24] ,v[21] ,v[19])⟫

theorem co_c1_last0_delta_l {n} (v : Fin 29 → Term n) : (co_c1_last0_m v).IsDelta0 :=
  .conj (KP.succ0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (co_member0_delta_l ..) (.conj (it_map0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (co_ns_trace0_delta_l ..))))))))

variable (kp : M.Models KP) in
set_predicate Co_c1_cert0_d / co_c1_cert0_m (v:29) in M using kp, kp.1 :=
  ⟪Il_history0_d(v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7] ,v[8] ,v[9] ,v[10] ,v[11] ,
    v[12] ,v[13] ,v[14] ,v[15] ,v[16]) ∧ Co_c1_last0_d(v)⟫

theorem co_c1_cert0_delta_l {n} (v : Fin 29 → Term n) : (co_c1_cert0_m v).IsDelta0 :=
  .conj (il_history0_delta_l ..) (co_c1_last0_delta_l ..)

def co_fixed_slots_l (v : Fin 29 → M.Domain) : Fin 9 → M.Domain :=
  fun i => [v 1,v 17,v 2,v 3,v 8,v 25,v 9,v 10,v 26].get i

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

structure Co_c1_seed_d (ω Ω z c X κ J a NS K : M.Domain) where
  p : M.Domain
  v : Fin 29 → M.Domain
  inside : M.mem p K
  code : Rt_tuple_d v p
  cert : Co_c1_cert0_d kp v
  omega : v 1 = ω
  zero : v 8 = z
  kappa : v 9 = κ
  ideal : v 10 = J
  height : v 18 = Ω
  ns : v 19 = NS
  root : v 25 = c
  param : v 26 = a
  prod : M.IsCartesianProduct I (v 17) ω ω
  ops : M.IsCartesianProduct I (v 2) ω (v 17)
  codes : Scode_d I ω (v 3)
  support : M.TransitiveSet (v 28)
  pins : ∀ i : Fin 9, M.mem (co_fixed_slots_l v i) (v 28)
  original : ∃ p₀, M.mem p₀ (v 28) ∧ Rt_tuple_d (fun i : Fin 3 => [X,J,a].get i) p₀
  count : ∃ u, M.mem u K ∧ M.IsSetInjectionFromTo I u (v 28) ω

/-- 把给定的实际迭代打包为有界证书，末箭头、载体和理想保留给下游种子。 -/
theorem co_condition_history_seed_l {ω Ω z c X R κ J P a NS χ K Pow S γ T Q G H E d Y R' j J' : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (ns : Ns_ideal_d Ω NS)
    (empty : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P) (count : M.CardinalLessOrEqual I X ω)
    (aX : M.mem a X) (hγ : M.SuccessorOf γ Ω) (hist : Co_history_d Z ω Ω z c κ J S γ T Q G H E)
    (Ωd : Rd_entry_d Ω d Q) (trY : M.TransitiveSet Y) (dst : Smem_d I d Y R')
    (zj : It_map_d G z Ω j) (kΩ : Rd_entry_d κ Ω j) (JJ : Rd_entry_d J J' j)
    (trace : ∀ B, M.mem B J' ↔ M.mem B Y ∧ M.mem B NS)
    (reg : M.IsRegularCardinal I χ) (Ωχ : M.mem Ω χ) (layer : H_d I χ K)
    (pow : M.IsPowerSetOf Pow Ω) (powK : M.mem Pow K) :
    ∃ s : Co_c1_seed_d CM ω Ω z c X κ J a NS K, s.v 23 = j ∧ s.v 21 = Y ∧ s.v 24 = J' := by
  obtain ⟨id,ei⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal kp)).mpr ⟨id,ei.1⟩
  have regΩ := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,id,ei.1⟩ hΩ
  have inf : M.IsInfiniteCardinal I ω Ω := ⟨regΩ.isCardinal,ZF.exists_inclusionInjection Z I (hΩ.1.transitive ω wΩ)⟩
  have wχ := reg.isCardinal.1.transitive Ω Ωχ ω wΩ
  obtain ⟨P₁,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain ⟨L,ops⟩ := ZF.exists_cartesianProduct Z I ω P₁
  obtain ⟨C,codes⟩ := scode_exists_l I Z hw
  obtain ⟨pK,lK,cK⟩ := co_code_hchi_l CM hw reg wχ layer prod ops codes
  obtain ⟨γK,tK,qK,gK,hK,_,yK⟩ := co_history_hchi_l CM hw wΩ regΩ.isLimitOrdinal inf hγ reg Ωχ layer hist
    empty root.model.1 root.kappa_mem root.ideal_mem Ωd trY dst
  obtain ⟨diag,linear,zc,stages,_,_,_,steps,limits,_⟩ := hist
  have zγ := (diag.model_domain z).mpr ⟨c,zc⟩
  have countSrc i k d X R (iγ : M.mem i γ) (sk : M.SuccessorOf i k) (kd : Rd_entry_d k d Q) (src : Smdl_d I d X R) :
      M.CardinalLessOrEqual I X ω := by
    have kγ := diag.order.ordinal.transitive i iγ k sk.predecessor_mem
    have kΩ : M.mem k Ω := by
      rcases ((hγ i).mp iγ).imp (fun h => h) (Z.1.eq_of_same_members i Ω) with iΩ | eq
      · exact hΩ.1.transitive i iΩ k sk.predecessor_mem
      · subst i
        exact (it_successor_not_limit_l Z.1 (hΩ.1.mem sk.predecessor_mem) sk regΩ.isLimitOrdinal).elim
    obtain ⟨b,V,W,kb,_,model,en⟩ := stages k kγ
    have eq := diag.model_function.2 k b d kb kd
    subst b
    have eq := (smdl_unique_l I model.1 src).1
    exact eq ▸ (co_enum_read_l Z (en kΩ)).1
  obtain ⟨V,D,W,A,U,B,vK,dK,wK,AK,uK,BK,cert⟩ := co_history_hchi_certificate_l CM hw reg wχ layer
    γK tK qK gK hK cK diag linear zγ empty zc root.model.1 root.kappa_mem root.ideal_mem root.kp
    root.theory root.uniform steps limits countSrc prod ops codes
  obtain ⟨Xf,u,tr,inj,inside,original⟩ := co_fixed_root_support_l CM hw hΩ empty root.model root.transitive count
    root.kappa_mem root.ideal_mem aX prod ops codes
  have xfK := (layer Xf).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal tr (fun _ h => h) wχ ⟨u,inj⟩)
  let closed := ZF.h_transitive_l I Z layer
  have ωK := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer wχ
  have ΩK := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer Ωχ
  have iK := ZFC.h_function_l CM hw reg wχ layer xfK (inj.1.mono_target_l I (closed ω ωK))
  have nK := ZF.h_subsets_l I Z reg.isLimitOrdinal layer powK NS (fun B h => (pow B).mpr ((ns B).mp h).1)
  have endK := (rd_entry_transitive_l closed qK Ωd).2
  have rK := (dst.1.1.mem_l M closed endK).2
  obtain ⟨p,pair,pj⟩ := zj
  have jK := (rd_entry_transitive_l closed gK pj).2
  have map := diag.elementary z Ω j c X R d Y R' ⟨p,pair,pj⟩ zc Ωd root.model.1 dst.1
  have J'K := closed Y yK J' (map.1.1.output_mem_of_pairMember JJ)
  obtain ⟨b,bY,ab⟩ := map.1.1.2.2 a aX
  let v : Fin 29 → M.Domain := fun i => [V,ω,L,C,γ,T,Q,G,z,κ,J,H,D,W,A,U,B,P₁,Ω,NS,d,Y,R',j,J',c,a,b,Xf].get i
  have zK : M.mem z K := closed Xf xfK z (inside 4)
  have κK : M.mem κ K := closed Xf xfK κ (inside 6)
  have JK : M.mem J K := closed Xf xfK J (inside 7)
  have c₀K : M.mem c K := closed Xf xfK c (inside 5)
  have aK : M.mem a K := closed Xf xfK a (inside 8)
  have bK := closed Y yK b bY
  have slots : ∀ i, M.mem (v i) K := by
    refine Fin.cases vK (Fin.cases ωK (Fin.cases lK (Fin.cases cK (Fin.cases γK ?_))))
    refine Fin.cases tK (Fin.cases qK (Fin.cases gK (Fin.cases zK (Fin.cases κK ?_))))
    refine Fin.cases JK (Fin.cases hK (Fin.cases dK (Fin.cases wK (Fin.cases AK ?_))))
    refine Fin.cases uK (Fin.cases BK (Fin.cases pK (Fin.cases ΩK (Fin.cases nK ?_))))
    refine Fin.cases endK (Fin.cases yK (Fin.cases rK (Fin.cases jK (Fin.cases J'K ?_))))
    exact Fin.cases c₀K (Fin.cases aK (Fin.cases bK (Fin.cases xfK fun i => Fin.elim0 i)))
  obtain ⟨q,code⟩ := rt_tuple_exists_l kp v
  have last : Co_c1_last0_d v := ⟨hγ,zc,Ωd,(co_member0_iff_l kp).mpr ⟨trY,dst⟩,it_map0_iff_l.mpr ⟨p,pair,pj⟩,
    kΩ,JJ,ab,co_ns_trace0_iff_l.mpr trace⟩
  exact ⟨⟨q,v,co_hchi_tuple_l CM hw reg wχ layer code slots,code,⟨cert,last⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    prod,ops,codes,tr,inside,original,⟨u,iK,inj⟩⟩,rfl,rfl,rfl⟩

/-- 原 Ulam 调度的实际历史选作无附加任务的默认扩壳种子。 -/
theorem co_condition_collapse_seed_l {ω Ω z c X R κ J P a NS χ K Pow : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (ns : Ns_ideal_d Ω NS)
    (empty : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P) (count : M.CardinalLessOrEqual I X ω)
    (aX : M.mem a X) (iterable : Co_iterable_d Z ω Ω z c κ J)
    (reg : M.IsRegularCardinal I χ) (Ωχ : M.mem Ω χ) (layer : H_d I χ K)
    (pow : M.IsPowerSetOf Pow Ω) (powK : M.mem Pow K) : Nonempty (Co_c1_seed_d CM ω Ω z c X κ J a NS K) := by
  obtain ⟨S,γ,F,T,Q,G,H,E,d,Y,R',j,J',C,hγ,_,hist,_,_,Ωd,trY,dst,zj,kΩ,JJ,_,trace⟩ :=
    co_condition_align_ns_l CM hw hΩ ns empty root count iterable
  obtain ⟨s,_,_,_⟩ := co_condition_history_seed_l CM hw hΩ ns empty root count aX hγ hist Ωd trY dst zj kΩ JJ trace
    reg Ωχ layer pow powK
  exact ⟨s⟩

end YesMetaZFC.SetTheory.Pmax
