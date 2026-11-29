import YesMetaZFC.SetTheory.Ideal.Precipitous
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.SetTheory.Pmax.Condition.HereditaryNS

/-! # 遗传片段中的理想分割列与非空交分支 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 直接使用 Jech–Prikry 分割列下传 precipitousness。分割的极大性只须检查载体的子集，
    背景给出的分支则由这条分割列自身的传递闭包界住。 -/
theorem co_hchi_precipitous_l {χ H : M.Domain} (lim : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (nh : Nonempty {x // M.mem x H}) (w D J : (rt_model_l H nh).Domain)
    (hw : M.IsOmega w.val) (wχ : M.mem w.val χ) (prec : Id_precipitous_d w.val D.val J.val) :
    Id_precipitous_d w D J := by
  let L := rt_model_l H nh
  have tr := ZF.h_transitive_l I Z hH
  have ext := rt_model_ext_l Z.1 tr nh
  let lift (A : L.Domain) (x : M.Domain) (h : M.mem x A.val) : L.Domain := ⟨x,tr A.val A.property x h⟩
  have sub (A B : L.Domain) : L.MemberSubset A B ↔ M.MemberSubset A.val B.val :=
    ⟨fun h x hx => h (lift A x hx) hx,fun h x hx => h x.val hx⟩
  have pos (A : L.Domain) : Id_pos_d D J A ↔ Id_pos_d D.val J.val A.val := and_congr (sub A D) Iff.rfl
  have localize {A : M.Domain} (h : Id_pos_d D.val J.val A) : M.mem A H :=
    ZF.h_subsets_l I Z lim hH D.property A h.1
  have pair (p x y : L.Domain) : KPair_d L p x y ↔ KPair_d M p.val x.val y.val := by
    let ρ : Env L 3 := ⟨Fin.cases p (Fin.cases x (fun _ => y)),fun _ => p⟩
    exact (kpair_sat_l L ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      (rt_kpair_formula_l tr nh Z.1 ρ (.bound 0) (.bound 1) (.bound 2))
  have entry (x y F : L.Domain) := rt_entry_l tr nh Z.1 x y F
  have part (S W : L.Domain) (p : Id_part_d D J S W) : Id_part_d D.val J.val S.val W.val := by
    refine ⟨(pos S).mp p.1,?_,?_,?_⟩
    · intro a ha
      let a₀ := lift W a ha
      exact ⟨(pos a₀).mp (p.2.1 a₀ ha).1,(sub a₀ S).mp (p.2.1 a₀ ha).2⟩
    · rintro a ha b hb ⟨c,hc,ca,cb⟩
      let a₀ := lift W a ha
      let b₀ := lift W b hb
      let c₀ : L.Domain := ⟨c,localize hc⟩
      exact congrArg Subtype.val (p.2.2.1 a₀ ha b₀ hb
        ⟨c₀,(pos c₀).mpr hc,(sub c₀ a₀).mpr ca,(sub c₀ b₀).mpr cb⟩)
    · intro b hb bs
      let b₀ : L.Domain := ⟨b,localize hb⟩
      obtain ⟨a,c,ha,hc,ca,cb⟩ := p.2.2.2 b₀ ((pos b₀).mpr hb) ((sub b₀ S).mpr bs)
      exact ⟨a.val,c.val,ha,(pos c).mp hc,(sub c a).mp ca,(sub c b₀).mp cb⟩
  intro S F seq
  have seqM : Id_part_seq_d w.val D.val J.val S.val F.val := by
    refine ⟨(pos S).mp seq.1,?_,?_,?_,?_,?_⟩
    · intro p hp
      obtain ⟨n,W,hn,hpW⟩ := seq.2.1 (lift F p hp) hp
      exact ⟨n.val,W.val,hn,(pair ..).mp hpW⟩
    · intro n hn
      obtain ⟨W,nW⟩ := seq.2.2.1 (lift w n hn) hn
      exact ⟨W.val,(entry ..).mp nW⟩
    · intro n A B nA nB
      have nAh := rd_entry_transitive_l tr F.property nA
      have nBh := rd_entry_transitive_l tr F.property nB
      exact congrArg Subtype.val (seq.2.2.2.1 ⟨n,nAh.1⟩ ⟨A,nAh.2⟩ ⟨B,nBh.2⟩
        ((entry ..).mpr nA) ((entry ..).mpr nB))
    · intro n W hn nW
      have h := rd_entry_transitive_l tr F.property nW
      exact part S ⟨W,h.2⟩ (seq.2.2.2.2.1 (lift w n hn) ⟨W,h.2⟩ hn ((entry ..).mpr nW))
    · intro n m A B b hn hm nA mB hb
      have nAh := rd_entry_transitive_l tr F.property nA
      have mBh := rd_entry_transitive_l tr F.property mB
      let n₀ := lift w n hn
      let m₀ : L.Domain := ⟨m,mBh.1⟩
      let A₀ : L.Domain := ⟨A,nAh.2⟩
      let B₀ : L.Domain := ⟨B,mBh.2⟩
      let b₀ := lift B₀ b hb
      obtain ⟨a,ha,ba⟩ := seq.2.2.2.2.2 n₀ m₀ A₀ B₀ b₀ hn ((rt_successor_l tr nh Z.1 m₀ n₀).mpr hm)
        ((entry ..).mpr nA) ((entry ..).mpr mB) hb
      exact ⟨a.val,ha,(sub b₀ a).mp ba⟩
  obtain ⟨B,branch⟩ := prec S.val F.val seqM
  obtain ⟨T,μ,t,μχ,size⟩ := (hH F.val).mp F.property
  have coord {n A} (hn : M.mem n w.val) (nA : Rd_entry_d n A B) : M.mem n T ∧ M.mem A T := by
    obtain ⟨W,nW⟩ := seqM.2.2.1 n hn
    have h := rd_entry_transitive_l t.1 t.2.1 nW
    exact ⟨h.1,t.1 W h.2 A (branch.2.2.2.1 n W A hn nW nA)⟩
  have th := (hH T).mpr (ZF.hmem_of_subset_l I Z lim t.1 (fun _ h => h) μχ size)
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I T T
  have pH := ZF.h_product_limit_l Z hw lim wχ hH th th prod
  have bH := ZF.h_subsets_l I Z lim hH pH B (fun p hp => by
    obtain ⟨n,A,hn,h⟩ := branch.1 p hp
    have c := coord hn ⟨p,h,hp⟩
    exact (prod p).mpr ⟨n,c.1,A,c.2,h⟩)
  let B₀ : L.Domain := ⟨B,bH⟩
  refine ⟨B₀,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨n,A,hn,h⟩ := branch.1 p.val hp
    have mn := h.mem_l M tr p.property
    exact ⟨⟨n,mn.1⟩,⟨A,mn.2⟩,hn,(pair ..).mpr h⟩
  · intro n hn
    obtain ⟨A,nA⟩ := branch.2.1 n.val hn
    exact ⟨⟨A,(rd_entry_transitive_l tr bH nA).2⟩,(entry ..).mpr nA⟩
  · intro n A C nA nC
    exact Subtype.ext (branch.2.2.1 n.val A.val C.val ((entry ..).mp nA) ((entry ..).mp nC))
  · intro n W A hn nW nA
    exact branch.2.2.2.1 n.val W.val A.val hn ((entry ..).mp nW) ((entry ..).mp nA)
  · intro n m A C hn hm nA mC
    exact (sub C A).mpr (branch.2.2.2.2.1 n.val m.val A.val C.val hn ((rt_successor_l tr nh Z.1 m n).mp hm)
      ((entry ..).mp nA) ((entry ..).mp mC))
  · obtain ⟨x,hx⟩ := branch.2.2.2.2.2
    obtain ⟨n,_,hn⟩ := hw.1.1
    obtain ⟨A,nA⟩ := branch.2.1 n hn
    have aH := (rd_entry_transitive_l tr bH nA).2
    exact ⟨⟨x,tr A aH x (hx n A hn nA)⟩,fun m C hm mC => hx m.val C.val hm ((entry ..).mp mC)⟩

/-- 真实 NS 与 precipitousness 在同一个遗传片段中同时成立。幂集参数只用于收入 NS 本身。 -/
theorem co_hchi_ns_precipitous_l {χ H ω κ J P : M.Domain} (lim : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (hw : M.IsOmega ω) (wχ : M.mem ω χ) (κH : M.mem κ H)
    (power : M.IsPowerSetOf P κ) (pH : M.mem P H) (ns : Ns_ideal_d κ J)
    (prec : Id_precipitous_d ω κ J) :
    ∃ wH : M.mem ω H, ∃ jH : M.mem J H,
      let nh : Nonempty {x // M.mem x H} := ⟨⟨κ,κH⟩⟩
      let L := rt_model_l H nh
      Ns_ideal_d (M := L) ⟨κ,κH⟩ ⟨J,jH⟩ ∧ Id_precipitous_d (M := L) ⟨ω,wH⟩ ⟨κ,κH⟩ ⟨J,jH⟩ := by
  have wH := ZF.h_ordinal_l I Z lim hH wχ
  have jH := ZF.h_subsets_l I Z lim hH pH J (fun A AJ => (power A).mpr ((ns A).mp AJ).1)
  exact ⟨wH,jH,co_native_ns_l (ZF.h_transitive_l I Z hH) κH jH (ZF.h_subsets_l I Z lim hH κH) ns,
    co_hchi_precipitous_l Z lim hH ⟨⟨κ,κH⟩⟩ ⟨ω,wH⟩ ⟨κ,κH⟩ ⟨J,jH⟩ hw wχ prec⟩

end YesMetaZFC.SetTheory.Pmax
