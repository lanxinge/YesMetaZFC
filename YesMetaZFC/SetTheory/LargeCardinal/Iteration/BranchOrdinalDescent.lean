import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalLimit

section _merged_0_BranchOrdinalCut
/-! # 原序数商的良基初段与最小坏序数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 严格前驱集中每个非空实际子集都有最小元。 -/
set_predicate It_wp_d / it_wp_m (O V x) in M using Z.1 :=
  ⟪∀ A, (∃ a, a ∈ A) → (∀ a ∈ A, a ∈ O ∧ rd_entry0_sat_l(a,x,V)) →
    (∃ a ∈ A, ∀ b ∈ A, ¬ rd_entry0_sat_l(b,a,V))⟫

structure It_ordinal_cut_d (O V W D : M.Domain) : Prop where
  good : ∀ x, M.mem x W ↔ M.mem x O ∧ It_wp_d O V x
  bad : ∀ x, M.mem x D ↔ M.mem x O ∧ ¬ It_wp_d O V x
  nonempty : ∃ x, M.mem x D
  up : ∀ a b, M.mem a D → M.mem b O → Rd_entry_d a b V → M.mem b D
  down : ∀ a, M.mem a D → ∃ b, M.mem b D ∧ Rd_entry_d b a V

private theorem it_cut_min_l {O V A x : M.Domain} (lin : M.IsSetCodedLinearOrder I V O)
    (sub : M.MemberSubset A O) (hx : M.mem x A) (good : It_wp_d O V x) :
    ∃ y, M.mem y A ∧ ∀ a, M.mem a A → ¬ Rd_entry_d a y V := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => V),fun _ => x⟩
  let φ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  obtain_dep ⟨B,spec⟩ := ZF.separation_exists_d Z φ ρ A
  have read a : M.mem a B ↔ M.mem a A ∧ Rd_entry_d a x V :=
    (spec a).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 (ρ.push a) ..)
  by_cases nonempty : ∃ a, M.mem a B
  · obtain_dep ⟨y,hy,least⟩ := good B nonempty (fun a ha =>
      ⟨sub a ((read a).mp ha).1,((read a).mp ha).2⟩)
    obtain_dep ⟨yA,yx⟩ := (read y).mp hy
    refine ⟨y,yA,fun a aA ay => least a ((read a).mpr ⟨aA,?_⟩) ay⟩
    exact lin.2.1.2 a (sub a aA) y (sub y yA) x (sub x hx) ay yx
  · exact ⟨x,hx,fun a aA ax => nonempty ⟨a,(read a).mpr ⟨aA,ax⟩⟩⟩

/-- 由真实坏迹分离出良基初段和无最小元的补段。 -/
theorem It_ordinal_trace_d.cut_l {ω B Q G f q O V : M.Domain} (hw : M.IsOmega ω)
    (trace : It_ordinal_trace_d ω B Q G f) (lim : It_ordinal_limit_d Z B Q G q O V) :
    ∃ W D, It_ordinal_cut_d O V W D := by
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => O),fun _ => O⟩
  let φ : UnarySchema 2 := {code := closedₛ it_wp_m (.bound 2) (.bound 1) .newest}
  have sat x : φ.denote ρ x ↔ It_wp_d O V x := readₛ it_wp_sat_l Z (ρ.push x) ..
  obtain_dep ⟨W,ws⟩ := ZF.separation_exists_d Z φ ρ O
  obtain_dep ⟨D,ds⟩ := ZF.separation_exists_d Z φ.neg ρ O
  have read x : M.mem x D ↔ M.mem x O ∧ ¬ It_wp_d O V x :=
    (ds x).trans (and_congr_right fun _ => not_congr (sat x))
  obtain_dep ⟨A,sub,⟨a,ha⟩,descending⟩ := trace.bad_range_l Z hw lim
  have no : ¬ It_wp_d O V a := fun p => by
    obtain_dep ⟨b,hb,least⟩ := it_cut_min_l Z lim.linear sub ha p
    obtain_dep ⟨c,hc,cb⟩ := descending b hb
    exact least c hc cb
  refine_pack ⟨W,D,fun x => (ws x).trans (and_congr_right fun _ => sat x),read,
    ⟨a,(read a).mpr ⟨sub a ha,no⟩⟩,?_,?_⟩
  · intro a b aD bO ab
    obtain_dep ⟨aO,notA⟩ := (read a).mp aD
    apply (read b).mpr
    refine ⟨bO,fun wb => notA fun S ne subS => wb S ne (fun x hx => ?_)⟩
    obtain_dep ⟨xO,xa⟩ := subS x hx
    exact ⟨xO,lim.linear.2.1.2 x xO a aO b bO xa ab⟩
  · intro a aD
    obtain_dep ⟨_,notA⟩ := (read a).mp aD
    apply Classical.byContradiction
    intro none
    apply notA
    intro S ⟨x,hx⟩ subS
    have xw : It_wp_d O V x := by
      apply Classical.byContradiction
      intro no
      exact none ⟨x,(read x).mpr ⟨(subS x hx).1,no⟩,(subS x hx).2⟩
    exact it_cut_min_l Z lim.linear (fun x hx => (subS x hx).1) hx xw

/-- 在结点 i 有代表、且进入原序数商坏段的序数。 -/
set_predicate It_ob_d / it_ob_m (B Q q D i x) in M using Z.1 :=
  ⟪∃ a ∈ D, it_ov_sat_l(B,Q,q,i,x,a)⟫

set_predicate It_omin_d / it_omin_m (B Q q D i x) in M using Z.1 :=
  ⟪it_ob_sat_l(B,Q,q,D,i,x) ∧ ∀ y ∈ x, ¬ it_ob_sat_l(B,Q,q,D,i,y)⟫

/-- 全部实际结点的最小坏序数构成同一个地面图。选择在各结点的序数内进行。 -/
theorem It_ordinal_cut_d.minima_l {B Q G q O V W D : M.Domain}
    (lim : It_ordinal_limit_d Z B Q G q O V) (cut : It_ordinal_cut_d O V W D) :
    ∃ A F, M.IsSetFunctionFromTo I F B A ∧
      ∀ i x, Rd_entry_d i x F ↔ M.mem i B ∧ It_omin_d B Q q D i x := by
  let ρ : Env M 4 := ⟨fun i => [D,q,Q,B].get i,fun _ => B⟩
  let φ : BinarySchema 4 := {code := closedₛ it_omin_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat i x : φ.denote ρ i x ↔ It_omin_d B Q q D i x := readₛ it_omin_sat_l Z ((ρ.push i).push x) ..
  have ordinal {i x} (bad : It_ob_d B Q q D i x) : M.IsOrdinal x := bad.elim fun _ h => h.2.2.1
  have total i (hi : M.mem i B) : ∃ x, φ.denote ρ i x := by
    obtain_dep ⟨a,ha⟩ := cut.nonempty
    obtain_dep ⟨x,b,xb,ab⟩ := lim.cofinal i hi a ((cut.bad a).mp ha).1
    have hit : It_ob_d B Q q D i x := ⟨b,cut.up a b ha ((lim.carrier b).mpr ⟨i,x,xb⟩) ab,xb⟩
    let ψ : UnarySchema 5 := {code := closedₛ it_ob_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have read y : ψ.denote (ρ.push i) y ↔ It_ob_d B Q q D i y := readₛ it_ob_sat_l Z ((ρ.push i).push y) ..
    obtain_dep ⟨y,_,hy,my⟩ := ZF.ordinal_min_l Z ψ (ρ.push i) (ordinal hit) ((read x).mpr hit)
    exact ⟨y,(sat i y).mpr ⟨(read y).mp hy,fun z hz zr => my z hz ((read z).mpr zr)⟩⟩
  have unique i a b (ha : φ.denote ρ i a) (hb : φ.denote ρ i b) : a = b := by
    obtain_dep ⟨aD,amin⟩ := (sat i a).mp ha
    obtain_dep ⟨bD,bmin⟩ := (sat i b).mp hb
    rcases (ordinal aD).trichotomy Z.1 (ordinal bD) (KP.difference_exists_d (ZF.modelsKP Z))
      (KP.intersection_exists_d (ZF.modelsKP Z) a b) with eq | lt | gt
    · exact Z.1.eq_of_same_members a b eq
    · exact (bmin a lt aD).elim
    · exact (amin b gt bD).elim
  obtain_dep ⟨A,range⟩ := ZF.exists_functionalImage Z φ ρ B total unique
  obtain_dep ⟨F,ff,fs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total (fun i _ => unique i)
    (fun i x hi hx => (range x).mpr ⟨i,hi,hx⟩)
  exact ⟨A,F,ff,fun i x => (fs i x).trans (and_congr_right fun _ => sat i x)⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_BranchOrdinalCut

section _merged_1_BranchOrdinalDescent
/-! # 最小坏序数在原枝上持续出现严格下降 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两个原结点之间的实际严格下降。 -/
set_predicate It_od_drop_d / it_od_drop_m (B G F i j) in M using Z.1 :=
  ⟪i ∈ j ∧ j ∈ B ∧ ∃ x y g t, rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(j,y,F) ∧
    it_map_sat_l(G,i,j,g) ∧ rd_entry0_sat_l(x,t,g) ∧ y ∈ t⟫

set_predicate It_od_next_d / it_od_next_m (B G F i j) in M using Z.1 :=
  ⟪it_od_drop_sat_l(B,G,F,i,j) ∧ ∀ k ∈ j, ¬ it_od_drop_sat_l(B,G,F,i,k)⟫

structure It_bad_progress_d (B Q G q D F N : M.Domain) : Prop where
  minima : ∃ A, M.IsSetFunctionFromTo I F B A
  first : ∀ i x, Rd_entry_d i x F ↔ M.mem i B ∧ It_omin_d B Q q D i x
  limit : ∀ i x, Rd_entry_d i x F → M.IsLimitOrdinal x
  monotone : ∀ i j g x y t, Rd_entry_d i x F → Rd_entry_d j y F → It_map_d G i j g →
    Rd_entry_d x t g → y = t ∨ M.mem y t
  next : M.IsSetFunctionFromTo I N B B
  next_first : ∀ i j, Rd_entry_d i j N ↔ M.mem i B ∧ It_od_next_d B G F i j
  stable : ∀ i j x y g k l, M.mem i j → Rd_entry_d i x F → Rd_entry_d j y F →
    It_map_d G i j g → Rd_entry_d x y g → Rd_entry_d i k N → Rd_entry_d j l N → k = l

/-- 每个结点真正读出下一次严格下降。证明使用同一个坏段中更小一项的代表，
    不对未来的局部下降作外部选择。 -/
theorem It_ordinal_cut_d.progress_l {ω T Q G B q O V W D : M.Domain}
    (hw : M.IsOmega ω) (d : It_diagram_d I ω ω T Q G) (br : It_branch_d ω T B)
    (models : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d I c X R ∧ M.TransitiveSet X)
    (lim : It_ordinal_limit_d Z B Q G q O V) (cut : It_ordinal_cut_d O V W D) :
    ∃ F N, It_bad_progress_d Z B Q G q D F N := by
  obtain_dep ⟨A,F,ff,first⟩ := cut.minima_l Z lim
  obtain_dep ⟨L,ord,ls⟩ := br.order_l (ZF.modelsKP Z) d.order
  have minimum {i y t} (hy : Rd_entry_d i y F) (ht : It_ob_d B Q q D i t) : y = t ∨ M.mem y t := by
    obtain_dep ⟨_,⟨a,aD,ya⟩,least⟩ := (first i y).mp hy
    obtain_dep ⟨b,bD,tb⟩ := ht
    rcases ya.2.1.trichotomy Z.1 tb.2.1 (KP.difference_exists_d (ZF.modelsKP Z))
      (KP.intersection_exists_d (ZF.modelsKP Z) y t) with eq | lt | gt
    · exact .inl (Z.1.eq_of_same_members y t eq)
    · exact .inr lt
    · exact (least t gt ⟨b,bD,tb⟩).elim
  have move {i k x a} (hx : It_ov_d B Q q i x a) (ik : Rd_entry_d i k L) :
      ∃ g y, It_map_d G i k g ∧ Rd_entry_d x y g ∧ It_ov_d B Q q k y a := by
    obtain_dep ⟨hi,hk,it⟩ := (ls i k).mp ik
    obtain_dep ⟨g,hg⟩ := d.map_l Z it
    obtain_dep ⟨c,X,R,hc,m⟩ := d.model_l Z (br.subset i hi)
    obtain_dep ⟨e,Y,S,he,n⟩ := d.model_l Z (br.subset k hk)
    obtain_dep ⟨c',X',R',hc',cp,hx'⟩ := hx.2.2.1
    have ec := d.model_function.2 i c' c hc' hc
    subst c'
    have xX := (kpair_injective_l M cp m.1).1 ▸ hx'
    obtain_dep ⟨y,_,xy⟩ := (d.elementary i k g c X R e Y S hg hc he m n).1.1.2.2 x xX
    exact ⟨g,y,hg,xy,lim.move i k g x y a hk hg xy hx⟩
  have mono i j g x y t (hx : Rd_entry_d i x F) (hy : Rd_entry_d j y F) (hg : It_map_d G i j g)
      (xt : Rd_entry_d x t g) : y = t ∨ M.mem y t := by
    obtain_dep ⟨_,⟨a,aD,xa⟩,_⟩ := (first i x).mp hx
    exact minimum hy ⟨a,aD,lim.move i j g x t a ((first j y).mp hy).1 hg xt xa⟩
  have limits i x (ix : Rd_entry_d i x F) : M.IsLimitOrdinal x := by
    obtain_dep ⟨hi,⟨a,aD,xa⟩,least⟩ := (first i x).mp ix
    obtain_dep ⟨b,bD,ba⟩ := cut.down a aD
    obtain_dep ⟨k,z,zb⟩ := (lim.carrier b).mp ((cut.bad b).mp bD).1
    obtain_dep ⟨j,hj,ij,kj⟩ := ord.directed i k hi zb.1
    obtain_dep ⟨g,t,hg,xt,ta⟩ := move xa ij
    obtain_dep ⟨_,u,_,_,ub⟩ := move zb kj
    have ut := (lim.same j u t b a ub ta).2.mp ba
    obtain_dep ⟨c,hc⟩ := (d.model_domain i).mp (br.subset i hi)
    obtain_dep ⟨e,he⟩ := (d.model_domain j).mp (br.subset j hj)
    obtain_dep ⟨X,R,mc,tr⟩ := models i c hc
    obtain_dep ⟨Y,S,me,tr'⟩ := models j e he
    have map := d.elementary i j g c X R e Y S hg hc he mc.1 me.1
    rcases xa.2.1.classify Z.1 with empty | ⟨p,op,su⟩ | ol
    · have tr := smap_delta_l I Z hw tr tr' mc me map (n := 1) (Formula.forallMem .newest .falsum)
        (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]) (.forallMem _ .falsum)
        ⟨fun _ => x,fun _ => x⟩ ⟨fun _ => t,fun _ => t⟩ (fun _ => xt)
      simp only [Formula.satisfies_forallMem_iff,Formula.satisfies_falsum_iff] at tr
      exact (tr.mp empty u ut).elim
    · have pX := tr x (map.1.1.input_mem_of_pairMember xt) p su.predecessor_mem
      obtain_dep ⟨p',_,pp'⟩ := map.1.1.2.2 p pX
      have tr := smap_delta_l I Z hw tr tr' mc me map (n := 2) (KP.succ0_m .newest (.bound 1))
        (by simp -implicitDefEqProofs) (KP.succ0_delta_l ..)
        ⟨Fin.cases x (fun _ => p),fun _ => p⟩ ⟨Fin.cases t (fun _ => p'),fun _ => p'⟩ (Fin.cases xt (fun _ => pp'))
      simp only [KP.succ0_sat_l Z.1] at tr
      obtain_dep ⟨v,pv⟩ := lim.value i p hi op ⟨c,X,R,hc,mc.1.1,pX⟩
      have pv' := lim.move i j g p p' v hj hg pp' pv
      have vD : M.mem v D := by
        rcases (tr.mp su u).mp ut with lt | eq
        · exact cut.up b v bD ((lim.carrier v).mpr ⟨i,p,pv⟩) ((lim.same j u p' b v ub pv').2.mpr lt)
        · exact ((lim.same j u p' b v ub pv').1.mpr (Z.1.eq_of_same_members u p' eq)) ▸ bD
      exact (least p su.predecessor_mem ⟨v,vD,pv⟩).elim
    · exact ol
  have future i (hi : M.mem i B) : ∃ j, It_od_drop_d B G F i j := by
    obtain_dep ⟨x,_,ix⟩ := ff.2.2 i hi
    obtain_dep ⟨_,⟨a,aD,xa⟩,_⟩ := (first i x).mp ix
    obtain_dep ⟨b,bD,ba⟩ := cut.down a aD
    obtain_dep ⟨k,z,zb⟩ := (lim.carrier b).mp ((cut.bad b).mp bD).1
    obtain_dep ⟨j,hj,ij,kj⟩ := ord.directed i k hi zb.1
    obtain_dep ⟨g,t,hg,xt,ta⟩ := move xa ij
    obtain_dep ⟨_,u,_,_,ub⟩ := move zb kj
    obtain_dep ⟨y,_,jy⟩ := ff.2.2 j hj
    have ut := (lim.same j u t b a ub ta).2.mp ba
    have yt : M.mem y t := (minimum jy ⟨b,bD,ub⟩).elim (fun e => e.symm ▸ ut) (ta.2.1.transitive u ut y)
    have ij' := d.order.forward i j ((ls i j).mp ij).2.2
    rcases ij' with e | lt
    · subst j
      have et := d.identity i g hg x t xt
      have ey := ff.1.2 i x y ix jy
      subst t y
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) x yt).elim
    · exact_pack ⟨j,lt,hj,x,y,g,t,ix,jy,hg,xt,yt⟩
  let ρ : Env M 3 := ⟨fun i => [F,G,B].get i,fun _ => B⟩
  let φ : BinarySchema 3 := {code := closedₛ it_od_next_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat i j : φ.denote ρ i j ↔ It_od_next_d B G F i j := readₛ it_od_next_sat_l Z ((ρ.push i).push j) ..
  have total i (hi : M.mem i B) : ∃ j, φ.denote ρ i j := by
    obtain_dep ⟨j,hj⟩ := future i hi
    let ψ : UnarySchema 4 := {code := closedₛ it_od_drop_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have read j : ψ.denote (ρ.push i) j ↔ It_od_drop_d B G F i j := readₛ it_od_drop_sat_l Z ((ρ.push i).push j) ..
    obtain_dep ⟨k,_,hk,least⟩ := ZF.ordinal_min_l Z ψ (ρ.push i) (d.order.ordinal.mem (br.subset j hj.2.1)) ((read j).mpr hj)
    exact ⟨k,(sat i k).mpr ⟨(read k).mp hk,fun l lk ld => least l lk ((read l).mpr ld)⟩⟩
  have unique i j k (hj : φ.denote ρ i j) (hk : φ.denote ρ i k) : j = k := by
    obtain_dep ⟨jd,least⟩ := (sat i j).mp hj
    obtain_dep ⟨kd,least'⟩ := (sat i k).mp hk
    rcases (d.order.ordinal.mem (br.subset j jd.2.1)).trichotomy Z.1 (d.order.ordinal.mem (br.subset k kd.2.1))
      (KP.difference_exists_d (ZF.modelsKP Z)) (KP.intersection_exists_d (ZF.modelsKP Z) j k) with eq | lt | gt
    · exact Z.1.eq_of_same_members j k eq
    · exact (least' j lt jd).elim
    · exact (least k gt kd).elim
  obtain_dep ⟨N,nf,ns⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total (fun i _ => unique i)
    (fun i j _ h => ((sat i j).mp h).1.2.1)
  have next i j : Rd_entry_d i j N ↔ M.mem i B ∧ It_od_next_d B G F i j :=
    (ns i j).trans (and_congr_right fun _ => sat i j)
  have drop {i j x y a b} (ix : Rd_entry_d i x F) (jy : Rd_entry_d j y F) (ij : M.mem i j)
      (xa : It_ov_d B Q q i x a) (yb : It_ov_d B Q q j y b) :
      It_od_drop_d B G F i j ↔ Rd_entry_d b a V := by
    constructor
    · rintro ⟨_,hj,x',y',g,t,ix',jy',hg,xt,yt⟩
      have ex := ff.1.2 i x' x ix' ix
      have ey := ff.1.2 j y' y jy' jy
      subst x' y'
      exact (lim.same j y t b a yb (lim.move i j g x t a hj hg xt xa)).2.mpr yt
    · intro ba
      have ij' := br.forward_l d.order xa.1 yb.1 (.inr ij)
      obtain_dep ⟨g,t,hg,xt,ta⟩ := move xa ((ls i j).mpr ⟨xa.1,yb.1,ij'⟩)
      exact_pack ⟨ij,yb.1,x,y,g,t,ix,jy,hg,xt,(lim.same j y t b a yb ta).2.mp ba⟩
  refine_pack ⟨F,N,⟨A,ff⟩,first,limits,mono,nf,next,?_⟩
  intro i j x y g k l ij ix jy hg xy ik jl
  obtain_dep ⟨_,⟨a,_,xa⟩,_⟩ := (first i x).mp ix
  obtain_dep ⟨_,⟨b,_,yb⟩,_⟩ := (first j y).mp jy
  have ab := (lim.same j y y a b (lim.move i j g x y a yb.1 hg xy xa) yb).1.mpr rfl
  obtain_dep ⟨_,kdrop,kmin⟩ := (next i k).mp ik
  obtain_dep ⟨_,ldrop,lmin⟩ := (next j l).mp jl
  obtain_dep ⟨u,_,ku⟩ := ff.2.2 k kdrop.2.1
  obtain_dep ⟨v,_,lv⟩ := ff.2.2 l ldrop.2.1
  obtain_dep ⟨_,⟨aₖ,_,ua⟩,_⟩ := (first k u).mp ku
  obtain_dep ⟨_,⟨aₗ,_,va⟩,_⟩ := (first l v).mp lv
  have ka := (drop ix ku kdrop.1 xa ua).mp kdrop
  have ka' : Rd_entry_d aₖ b V := ab ▸ ka
  have jk : M.mem j k := by
    have no (kj : k = j ∨ M.mem k j) : False := by
      have edge := br.forward_l d.order ua.1 yb.1 kj
      obtain_dep ⟨f,t,hf,ut,ta⟩ := move ua ((ls k j).mpr ⟨ua.1,yb.1,edge⟩)
      have ty := (lim.same j t y aₖ b ta yb).2.mp ka'
      exact (mono k j f u y t ku jy hf ut).elim (fun e => KP.mem_irrefl_d (ZF.modelsKP Z) t (e ▸ ty))
        (fun yt => KP.mem_irrefl_d (ZF.modelsKP Z) t (ta.2.1.transitive y yt t ty))
    rcases (d.order.ordinal.mem (br.subset j yb.1)).trichotomy Z.1 (d.order.ordinal.mem (br.subset k ua.1))
      (KP.difference_exists_d (ZF.modelsKP Z)) (KP.intersection_exists_d (ZF.modelsKP Z) j k) with eq | lt | gt
    · exact (no (.inl (Z.1.eq_of_same_members j k eq).symm)).elim
    · exact lt
    · exact (no (.inr gt)).elim
  have kd := (drop jy ku jk yb ua).mpr ka'
  have il := (d.order.ordinal.mem (br.subset l va.1)).transitive j ldrop.1 i ij
  have la := (drop jy lv ldrop.1 yb va).mp ldrop
  have ld := (drop ix lv il xa va).mpr (ab.symm ▸ la)
  rcases (d.order.ordinal.mem (br.subset k ua.1)).trichotomy Z.1 (d.order.ordinal.mem (br.subset l va.1))
    (KP.difference_exists_d (ZF.modelsKP Z)) (KP.intersection_exists_d (ZF.modelsKP Z) k l) with eq | lt | gt
  · exact Z.1.eq_of_same_members k l eq
  · exact (lmin k lt kd).elim
  · exact (kmin l gt ld).elim

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_BranchOrdinalDescent
