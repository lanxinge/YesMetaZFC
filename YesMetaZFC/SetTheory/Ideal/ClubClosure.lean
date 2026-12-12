import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # 序数内闭包的小基数界 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_closure_d / oc_closure_m (α D E) in M :=
  ⟪∀ x, x ∈ E ↔ x ∈ α ∧ (x ∈ D ∨ Oc_acc_d(D,x))⟫

private set_predicate Oc_next_closure_d / oc_next_closure_m (Y b x) in M :=
  ⟪x ∈ Y ∧ (Formula.satisfies_extensionalEq_iff_eq(b,x) ∨ b ∈ x) ∧
    ∀ y ∈ Y, (Formula.satisfies_extensionalEq_iff_eq(b,y) ∨ b ∈ y) →
      (Formula.satisfies_extensionalEq_iff_eq(x,y) ∨ x ∈ y)⟫

/-- 每个累积点由其右边的第一个原集点编号，末端用 α 本身编号。 -/
theorem oc_small_closure_l (Z : M.Models ZF) {ω κ α D μ}
    (hw : M.IsOmega ω) (kc : M.IsCardinal I κ) (wk : M.mem ω κ)
    (ao : M.IsOrdinal α) (sub : M.MemberSubset D α)
    (mk : M.mem μ κ) (small : M.CardinalLessOrEqual I D μ) :
    ∃ E, Oc_closure_d (M := M) α D E ∧ Oc_closed_d α E ∧
      ∃ a, M.mem a κ ∧ M.CardinalLessOrEqual I E a := by
  let kp := ZF.modelsKP Z
  let φ : UnarySchema 1 := {code := closedₛ (oc_acc_m (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  have sat x : φ.denote ρ x ↔ Oc_acc_d (M := M) D x := readₛ oc_acc_sat_l ..
  obtain ⟨G,gg⟩ := ZF.separation_exists_d Z φ ρ α
  have acc x := (gg x).trans (and_congr_right fun _ => sat x)
  obtain ⟨E,ee⟩ := KP.exists_unionOfTwo kp D G
  have close : Oc_closure_d (M := M) α D E := fun x =>
    (ee x).trans ⟨fun h => h.elim (fun h => ⟨sub x h,Or.inl h⟩)
      (fun h => ⟨((acc x).mp h).1,Or.inr ((acc x).mp h).2⟩),
      fun ⟨xa,h⟩ => h.imp_right fun h => (acc x).mpr ⟨xa,h⟩⟩
  refine ⟨E,close,⟨fun x hx => ((close x).mp hx).1,?_⟩,?_⟩
  · intro b bα lim
    have at_b x (xb : M.mem x b) : ∃ y, M.mem y b ∧ M.mem x y ∧ M.mem y D := by
      obtain ⟨y,yb,xy,ye⟩ := lim.2 x xb
      rcases ((close y).mp ye).2 with yd | ya
      · exact ⟨y,yb,xy,yd⟩
      · obtain ⟨t,ty,xt,td⟩ := ya.2 x xy
        exact ⟨t,(ao.mem bα).transitive y yb t ty,xt,td⟩
    obtain ⟨x,xb,_⟩ := lim.1
    exact (close b).mpr ⟨bα,Or.inr ⟨(at_b x xb).imp fun _ h => ⟨h.1,h.2.2⟩,at_b⟩⟩
  obtain ⟨S,ss⟩ := KP.exists_singleton kp α
  obtain ⟨Y,yy⟩ := KP.exists_unionOfTwo kp D S
  obtain ⟨α',succ⟩ := KP.exists_successor kp α
  let so := KP.successor_isOrdinal kp ao succ
  have ysub : M.MemberSubset Y α' := fun x hx => ((yy x).mp hx).elim
    (fun xd => (succ x).mpr (Or.inl (sub x xd))) (fun xs => ((ss x).mp xs).symm ▸ succ.predecessor_mem)
  have αy := (yy α).mpr (Or.inr ((ss α).mpr rfl))
  have gsub : M.MemberSubset G α := fun x hx => ((acc x).mp hx).1
  have ir {a b} (ab : a = b ∨ M.mem a b) (ba : b = a ∨ M.mem b a) (aα : M.mem a α') : a = b :=
    ab.elim id fun h => ba.elim Eq.symm fun k => (KP.mem_irrefl_d kp a ((so.mem aα).transitive b k a h)).elim
  let ψ : BinarySchema 1 := {code := closedₛ (oc_next_closure_m (.bound 2) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => Y,fun _ => Y⟩
  have sat' b x : ψ.denote η b x ↔ Oc_next_closure_d (M := M) Y b x := readₛ oc_next_closure_sat_l Z.1 ..
  obtain ⟨f,ff,fr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := G) (target := Y)
    (fun b bg => by
      obtain ⟨T,tt⟩ := KP.difference_exists_d kp b Y
      have bα := gsub b bg
      have bα' := so.transitive α succ.predecessor_mem b bα
      have t x : M.mem x T ↔ M.mem x Y ∧ (b = x ∨ M.mem b x) := by
        refine (tt x).trans (and_congr_right fun xy => ⟨?_,?_⟩)
        · intro n
          exact (so.compare_eq_l Z.1 bα' (ysub x xy)).elim Or.inl (fun h => Or.inr (h.resolve_right n))
        · intro bx xb
          exact bx.elim (fun e => KP.mem_irrefl_d kp b (e.symm ▸ xb))
            (fun bx => KP.mem_irrefl_d kp b ((ao.mem bα).transitive x xb b bx))
      obtain ⟨x,xt,least⟩ := so.least_eq_l Z.1 (fun y yt => ysub y ((t y).mp yt).1)
        ⟨α,(t α).mpr ⟨αy,Or.inr bα⟩⟩
      exact ⟨x,(sat' b x).mpr ⟨((t x).mp xt).1,((t x).mp xt).2,fun y yy by' => least y ((t y).mpr ⟨yy,by'⟩)⟩⟩)
    (fun b _ x y hx hy => by
      have hx := (sat' b x).mp hx
      have hy := (sat' b y).mp hy
      exact ir (hx.2.2 y hy.1 hy.2.1) (hy.2.2 x hx.1 hx.2.1) (ysub x hx.1))
    (fun b x _ h => ((sat' b x).mp h).1)
  have read b x (bx : M.PairMember I b x f) := (sat' b x).mp ((fr b x).mp bx).2
  have inj : M.IsSetInjective I f := by
    have off {b c x} (bc : M.mem b c) (bx : M.PairMember I b x f) (cx : M.PairMember I c x f) : False := by
      have cα := gsub c (ff.input_mem_of_pairMember cx)
      obtain ⟨y,yc,by',yd⟩ := ((acc c).mp (ff.input_mem_of_pairMember cx)).2.2 b bc
      have xy := (read b x bx).2.2 y ((yy y).mpr (Or.inl yd)) (Or.inr by')
      have xc := xy.elim (fun e => e.symm ▸ yc) ((ao.mem cα).transitive y yc x)
      exact (read c x cx).2.1.elim (fun e => KP.mem_irrefl_d kp c (e.symm ▸ xc))
        (fun cx => KP.mem_irrefl_d kp c ((ao.mem cα).transitive x xc c cx))
    intro b c x bx cx
    rcases ao.compare_eq_l Z.1 (gsub b (ff.input_mem_of_pairMember bx)) (gsub c (ff.input_mem_of_pairMember cx)) with e | lt | gt
    · exact e
    · exact (off lt bx cx).elim
    · exact (off gt cx bx).elim
  obtain ⟨a,ak,ai,_,ma⟩ := ZF.common_cardinal_l I Z kc.1 wk wk mk
  obtain ⟨j,ji⟩ := small
  obtain ⟨k,ki⟩ := ma
  have da := ZF.exists_compositionInjection Z I ji ki
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨g,gf,_⟩ := ZF.exists_constantFunction Z I (source := S) zw
  have sw : M.CardinalLessOrEqual I S ω := ⟨g,gf,fun a b x ax bx =>
    ((ss a).mp (gf.input_mem_of_pairMember ax)).trans (((ss b).mp (gf.input_mem_of_pairMember bx)).symm)⟩
  obtain ⟨p,pi⟩ := sw
  obtain ⟨q,qi⟩ := ai.2
  obtain ⟨t,ti⟩ := ZF.infinite_union_two_l I Z hw ai da (ZF.exists_compositionInjection Z I pi qi) yy
  exact ⟨a,ak,ZF.infinite_union_two_l I Z hw ai da (ZF.exists_compositionInjection Z I ⟨ff,inj⟩ ti) ee⟩

end YesMetaZFC.SetTheory.Ideal
