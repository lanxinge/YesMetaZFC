import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalCut

/-! # 最小坏序数在原枝上持续出现严格下降 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨A,F,ff,first⟩ := cut.minima_l Z lim
  obtain ⟨L,ord,ls⟩ := br.order_l (ZF.modelsKP Z) d.order
  have minimum {i y t} (hy : Rd_entry_d i y F) (ht : It_ob_d B Q q D i t) : y = t ∨ M.mem y t := by
    obtain ⟨_,⟨a,aD,ya⟩,least⟩ := (first i y).mp hy
    obtain ⟨b,bD,tb⟩ := ht
    rcases ya.2.1.trichotomy Z.1 tb.2.1 (KP.difference_exists_d (ZF.modelsKP Z))
      (KP.intersection_exists_d (ZF.modelsKP Z) y t) with eq | lt | gt
    · exact .inl (Z.1.eq_of_same_members y t eq)
    · exact .inr lt
    · exact (least t gt ⟨b,bD,tb⟩).elim
  have move {i k x a} (hx : It_ov_d B Q q i x a) (ik : Rd_entry_d i k L) :
      ∃ g y, It_map_d G i k g ∧ Rd_entry_d x y g ∧ It_ov_d B Q q k y a := by
    obtain ⟨hi,hk,it⟩ := (ls i k).mp ik
    obtain ⟨g,hg⟩ := d.map_l Z it
    obtain ⟨c,X,R,hc,m⟩ := d.model_l Z (br.subset i hi)
    obtain ⟨e,Y,S,he,n⟩ := d.model_l Z (br.subset k hk)
    obtain ⟨c',X',R',hc',cp,hx'⟩ := hx.2.2.1
    have ec := d.model_function.2 i c' c hc' hc
    subst c'
    have xX := (kpair_injective_l M cp m.1).1 ▸ hx'
    obtain ⟨y,_,xy⟩ := (d.elementary i k g c X R e Y S hg hc he m n).1.1.2.2 x xX
    exact ⟨g,y,hg,xy,lim.move i k g x y a hk hg xy hx⟩
  have mono i j g x y t (hx : Rd_entry_d i x F) (hy : Rd_entry_d j y F) (hg : It_map_d G i j g)
      (xt : Rd_entry_d x t g) : y = t ∨ M.mem y t := by
    obtain ⟨_,⟨a,aD,xa⟩,_⟩ := (first i x).mp hx
    exact minimum hy ⟨a,aD,lim.move i j g x t a ((first j y).mp hy).1 hg xt xa⟩
  have limits i x (ix : Rd_entry_d i x F) : M.IsLimitOrdinal x := by
    obtain ⟨hi,⟨a,aD,xa⟩,least⟩ := (first i x).mp ix
    obtain ⟨b,bD,ba⟩ := cut.down a aD
    obtain ⟨k,z,zb⟩ := (lim.carrier b).mp ((cut.bad b).mp bD).1
    obtain ⟨j,hj,ij,kj⟩ := ord.directed i k hi zb.1
    obtain ⟨g,t,hg,xt,ta⟩ := move xa ij
    obtain ⟨_,u,_,_,ub⟩ := move zb kj
    have ut := (lim.same j u t b a ub ta).2.mp ba
    obtain ⟨c,hc⟩ := (d.model_domain i).mp (br.subset i hi)
    obtain ⟨e,he⟩ := (d.model_domain j).mp (br.subset j hj)
    obtain ⟨X,R,mc,tr⟩ := models i c hc
    obtain ⟨Y,S,me,tr'⟩ := models j e he
    have map := d.elementary i j g c X R e Y S hg hc he mc.1 me.1
    rcases xa.2.1.classify Z.1 with empty | ⟨p,op,su⟩ | ol
    · have tr := smap_delta_l I Z hw tr tr' mc me map (n := 1) (Formula.forallMem .newest .falsum)
        (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]) (.forallMem _ .falsum)
        ⟨fun _ => x,fun _ => x⟩ ⟨fun _ => t,fun _ => t⟩ (fun _ => xt)
      simp only [Formula.satisfies_forallMem_iff,Formula.satisfies_falsum_iff] at tr
      exact (tr.mp empty u ut).elim
    · have pX := tr x (map.1.1.input_mem_of_pairMember xt) p su.predecessor_mem
      obtain ⟨p',_,pp'⟩ := map.1.1.2.2 p pX
      have tr := smap_delta_l I Z hw tr tr' mc me map (n := 2) (KP.succ0_m .newest (.bound 1))
        (by simp -implicitDefEqProofs) (KP.succ0_delta_l ..)
        ⟨Fin.cases x (fun _ => p),fun _ => p⟩ ⟨Fin.cases t (fun _ => p'),fun _ => p'⟩ (Fin.cases xt (fun _ => pp'))
      simp only [KP.succ0_sat_l Z.1] at tr
      obtain ⟨v,pv⟩ := lim.value i p hi op ⟨c,X,R,hc,mc.1.1,pX⟩
      have pv' := lim.move i j g p p' v hj hg pp' pv
      have vD : M.mem v D := by
        rcases (tr.mp su u).mp ut with lt | eq
        · exact cut.up b v bD ((lim.carrier v).mpr ⟨i,p,pv⟩) ((lim.same j u p' b v ub pv').2.mpr lt)
        · exact ((lim.same j u p' b v ub pv').1.mpr (Z.1.eq_of_same_members u p' eq)) ▸ bD
      exact (least p su.predecessor_mem ⟨v,vD,pv⟩).elim
    · exact ol
  have future i (hi : M.mem i B) : ∃ j, It_od_drop_d B G F i j := by
    obtain ⟨x,_,ix⟩ := ff.2.2 i hi
    obtain ⟨_,⟨a,aD,xa⟩,_⟩ := (first i x).mp ix
    obtain ⟨b,bD,ba⟩ := cut.down a aD
    obtain ⟨k,z,zb⟩ := (lim.carrier b).mp ((cut.bad b).mp bD).1
    obtain ⟨j,hj,ij,kj⟩ := ord.directed i k hi zb.1
    obtain ⟨g,t,hg,xt,ta⟩ := move xa ij
    obtain ⟨_,u,_,_,ub⟩ := move zb kj
    obtain ⟨y,_,jy⟩ := ff.2.2 j hj
    have ut := (lim.same j u t b a ub ta).2.mp ba
    have yt : M.mem y t := (minimum jy ⟨b,bD,ub⟩).elim (fun e => e.symm ▸ ut) (ta.2.1.transitive u ut y)
    have ij' := d.order.forward i j ((ls i j).mp ij).2.2
    rcases ij' with e | lt
    · subst j
      have et := d.identity i g hg x t xt
      have ey := ff.1.2 i x y ix jy
      subst t y
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) x yt).elim
    · exact ⟨j,lt,hj,x,y,g,t,ix,jy,hg,xt,yt⟩
  let ρ : Env M 3 := ⟨fun i => [F,G,B].get i,fun _ => B⟩
  let φ : BinarySchema 3 := {code := closedₛ it_od_next_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat i j : φ.denote ρ i j ↔ It_od_next_d B G F i j := readₛ it_od_next_sat_l Z ((ρ.push i).push j) ..
  have total i (hi : M.mem i B) : ∃ j, φ.denote ρ i j := by
    obtain ⟨j,hj⟩ := future i hi
    let ψ : UnarySchema 4 := {code := closedₛ it_od_drop_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have read j : ψ.denote (ρ.push i) j ↔ It_od_drop_d B G F i j := readₛ it_od_drop_sat_l Z ((ρ.push i).push j) ..
    obtain ⟨k,_,hk,least⟩ := ZF.ordinal_min_l Z ψ (ρ.push i) (d.order.ordinal.mem (br.subset j hj.2.1)) ((read j).mpr hj)
    exact ⟨k,(sat i k).mpr ⟨(read k).mp hk,fun l lk ld => least l lk ((read l).mpr ld)⟩⟩
  have unique i j k (hj : φ.denote ρ i j) (hk : φ.denote ρ i k) : j = k := by
    obtain ⟨jd,least⟩ := (sat i j).mp hj
    obtain ⟨kd,least'⟩ := (sat i k).mp hk
    rcases (d.order.ordinal.mem (br.subset j jd.2.1)).trichotomy Z.1 (d.order.ordinal.mem (br.subset k kd.2.1))
      (KP.difference_exists_d (ZF.modelsKP Z)) (KP.intersection_exists_d (ZF.modelsKP Z) j k) with eq | lt | gt
    · exact Z.1.eq_of_same_members j k eq
    · exact (least' j lt jd).elim
    · exact (least k gt kd).elim
  obtain ⟨N,nf,ns⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total (fun i _ => unique i)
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
      obtain ⟨g,t,hg,xt,ta⟩ := move xa ((ls i j).mpr ⟨xa.1,yb.1,ij'⟩)
      exact ⟨ij,yb.1,x,y,g,t,ix,jy,hg,xt,(lim.same j y t b a yb ta).2.mp ba⟩
  refine ⟨F,N,⟨A,ff⟩,first,limits,mono,nf,next,?_⟩
  intro i j x y g k l ij ix jy hg xy ik jl
  obtain ⟨_,⟨a,_,xa⟩,_⟩ := (first i x).mp ix
  obtain ⟨_,⟨b,_,yb⟩,_⟩ := (first j y).mp jy
  have ab := (lim.same j y y a b (lim.move i j g x y a yb.1 hg xy xa) yb).1.mpr rfl
  obtain ⟨_,kdrop,kmin⟩ := (next i k).mp ik
  obtain ⟨_,ldrop,lmin⟩ := (next j l).mp jl
  obtain ⟨u,_,ku⟩ := ff.2.2 k kdrop.2.1
  obtain ⟨v,_,lv⟩ := ff.2.2 l ldrop.2.1
  obtain ⟨_,⟨aₖ,_,ua⟩,_⟩ := (first k u).mp ku
  obtain ⟨_,⟨aₗ,_,va⟩,_⟩ := (first l v).mp lv
  have ka := (drop ix ku kdrop.1 xa ua).mp kdrop
  have ka' : Rd_entry_d aₖ b V := ab ▸ ka
  have jk : M.mem j k := by
    have no (kj : k = j ∨ M.mem k j) : False := by
      have edge := br.forward_l d.order ua.1 yb.1 kj
      obtain ⟨f,t,hf,ut,ta⟩ := move ua ((ls k j).mpr ⟨ua.1,yb.1,edge⟩)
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
