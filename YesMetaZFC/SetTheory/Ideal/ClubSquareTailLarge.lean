import YesMetaZFC.SetTheory.Ideal.ClubSquareTail
import YesMetaZFC.SetTheory.Card.Properties.Regularity

/-! # Shelah 引理 4.4：末尾 ω 块的起点具有大共尾度 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem oc_next_index_l (Z : M.Models KP) {i j} (lim : M.IsLimitOrdinal i) (ji : M.mem j i) :
    ∃ k, M.mem k i ∧ M.SuccessorOf k j ∧ ¬ M.IsLimitOrdinal k := by
  obtain ⟨k,sk⟩ := KP.exists_successor Z j
  obtain ⟨a,ai,ja⟩ := lim.2.2 j ji
  have ko := KP.successor_isOrdinal Z (lim.1.mem ji) sk
  have ki := ordinal_down_l Z ko lim.1 (fun x hx =>
    ((sk x).mp hx).elim ((lim.1.mem ai).transitive j ja x)
      (fun e => (Z.1.eq_of_same_members x j e).symm ▸ ja)) ai
  exact ⟨k,ki,sk,fun l => Oc_acc_d.not_successor_l Z ko sk
    ⟨l.2.1.imp fun _ h => ⟨h,h⟩,fun x hx => (l.2.2 x hx).imp fun _ h => ⟨h.1,h.2,h.1⟩⟩⟩

/-- 由对角交确定 b 以下的截止点，再用该点的例外闭集覆盖整个有界部分。 -/
theorem oc_shelah_omega_large_ready_l (Z : M.Models ZFC) {ω κ ν α b T G R z}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (no : M.IsOrdinal ν) (αν : M.mem α ν) (bα : M.mem b α)
    (sum : M.IsOrdinalAddition I α b ω) (bc : M.IsCofinality I κ b)
    (Tt : Oc_small_ordinals_d I κ ν T)
    (gf : M.IsSetFunctionFromTo I G ν R) (gd : ∀ α F, M.PairMember I α F G → Oc_shelah_series_d I κ z α F)
    (prior : ∀ β, M.mem β α → M.mem β T → M.IsLimitOrdinal β → ∃ E, Oc_shelah_ready_d I ω κ ν T G β E) :
    ∃ E, Oc_shelah_ready_d I ω κ ν T G α E := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let ko := reg.isCardinal.1
  let ao := no.mem αν
  let bo := ao.mem bα
  have bν := no.transitive α αν b bα
  have αl := (ZF.ordinalAddition_isNormalOrdinalFunction h I bo).limit_value (hw.isLimitOrdinal kp) sum
  obtain ⟨q,qc⟩ := bc.hasCofinalSequence
  have dense := (oc_omega_tail_cases_l I h hw qc.isLimitOrdinal).resolve_left (fun ⟨a,ab,_,sum⟩ =>
    KP.mem_irrefl_d kp κ (((oc_add_omega_cf_l I h hw (bo.mem ab) sum).eq bc) ▸ wk))
  obtain ⟨f,W,fc,norm,rr,wc,wt,_,wl,smallcf,_⟩ :=
    oc_shelah_ladder_l I Z hw wk ko no bν bc (fun _ => id) Tt ⟨fun _ => id,fun _ h _ => h⟩ dense
  let ff := fc.isSetFunctionFromTo
  have ffα : M.IsSetFunctionFromTo I f κ α := ⟨ff.1,ff.2.1,
    fun i ik => (ff.2.2 i ik).imp fun y h => ⟨ao.transitive b bα y h.1,h.2⟩⟩
  have ready j β (jb : M.PairMember I j β f) : ∃ E, Oc_shelah_ready_d I ω κ ν T G β E := by
    have bw := (rr β).mpr ⟨j,jb⟩
    balance [prior, ffα.output_mem_of_pairMember, wt, wl]
  obtain ⟨E,Ec,diagonal⟩ := oc_shelah_diagonal_l I Z hw wk reg no αν gf gd ffα ready
  obtain ⟨S,_,aS⟩ := gf.2.2 α αν
  have sf := (gd α S aS).1
  obtain ⟨K,Kc,bound⟩ := oc_shelah_diagonal_bound_l I h hw wk reg sf bc fc
  obtain ⟨P,Pc,pr⟩ := oc_inter_club_l I h hw wk reg Ec Kc
  refine ⟨P,Pc,?_⟩
  intro i ip χ wχ ci H hc C ac
  obtain ⟨ie,ik'⟩ := (pr i).mp ip
  have ik := Pc.1.1 i ip
  obtain ⟨D,id⟩ := (sf.2.1 i).mp ik
  obtain ⟨dir,club⟩ := oc_shelah_omega_direct_l I Z hw wk ko no αν bα sum Tt wχ gf gd hc ac aS id
  obtain ⟨d,db,id'⟩ := ff.2.2 i ik
  obtain ⟨il,below⟩ := bound i D d ik' id id'
  have dν := no.transitive b bν d db
  have dα := ao.transitive b bα d db
  obtain ⟨F,V,res,vr,pc⟩ := ZF.cf_normal_prefix_l I fc norm il id'
  let pf := pc.isSetFunctionFromTo
  have cutW x : M.mem x V ↔ M.mem x W ∧ M.mem x d := by
    refine ⟨fun xv => by
      obtain ⟨j,jx⟩ := (vr x).mp xv
      exact ⟨(rr x).mpr ⟨j,((res.2 j x).mp jx).2⟩,pf.output_mem_of_pairMember jx⟩,?_⟩
    rintro ⟨xw,xd⟩
    obtain ⟨j,jx⟩ := (rr x).mp xw
    have jk := ff.input_mem_of_pairMember jx
    have ji : M.mem j i := (ko.compare_eq_l h.1 jk ik).elim
      (fun e => (KP.mem_irrefl_d kp d (ff.1.2 i x d (e ▸ jx) id' ▸ xd)).elim)
      (fun h => h.resolve_right fun ij => KP.mem_irrefl_d kp d
        ((bo.mem db).transitive x xd d (fc.isIncreasing.2 i ik j jk ij d x id' jx)))
    exact (vr x).mpr ⟨j,(res.2 j x).mpr ⟨ji,jx⟩⟩
  have vclub : Oc_club_d d V := by
    have dco := pc.range_isCofinalSubset h.1 vr
    refine ⟨⟨dco.2.1,?_⟩,fun x hx => (dco.2.2 x).mp hx⟩
    intro x xd acc
    have ax : Oc_acc_d W x := ⟨acc.1.imp fun y h => ⟨h.1,((cutW y).mp h.2).1⟩,
      fun y yx => (acc.2 y yx).imp fun z h => ⟨h.1,h.2.1,((cutW z).mp h.2.2).1⟩⟩
    exact (cutW x).mpr ⟨wc.1.2 x (bo.transitive d db x xd) ax,xd⟩
  have stems {γ} (gv : M.mem γ V) :
      ∃ B, M.PairMember I γ B H ∧ Oc_shelah_good_d I H γ B ∧
        ∀ x, M.mem x B ↔ M.mem x C ∧ M.mem x γ := by
    obtain ⟨j,jg⟩ := (vr γ).mp gv
    obtain ⟨ji,jg⟩ := (res.2 j γ).mp jg
    have gα := ffα.output_mem_of_pairMember jg
    obtain ⟨B,gB⟩ := (hc.2.1 γ).mp (no.transitive α αν γ gα)
    obtain ⟨S',_,gS⟩ := gf.2.2 γ (no.transitive α αν γ gα)
    obtain ⟨D',id'⟩ := ((gd γ S' gS).1.2.1 i).mp ik
    obtain ⟨ag,good⟩ := diagonal i j γ ie ji jg
    obtain ⟨g,direct⟩ := good χ wχ ci H hc B gB
    exact ⟨B,gB,g,oc_shelah_direct_restrict_l ao gα (ag S S' D D' aS gS id id').2 dir
      (direct S' D' gS id')⟩
  have dχ : M.IsCofinality I χ d := by
    obtain ⟨g,gc⟩ := ci.hasCofinalSequence
    obtain ⟨u,uc⟩ := pc.exists_composition h I gc
    balance [cf_regular_length_l, ci.isRegularCardinal]
  have χκ : M.MemberSubset χ κ := by
    rcases ci.minimal (il.hasCofinalOrdinalSequence_self h I) with eq | lt
    · exact eq.symm ▸ ko.transitive i ik
    · exact ko.transitive χ (ko.transitive i ik χ lt)
  have dense' x (xd : M.mem x d) : ∃ y, M.mem y V ∧ M.mem x y ∧ M.IsCofinality I ω y := by
    obtain ⟨v,vV,xv⟩ := vclub.2 x xd
    obtain ⟨j,jv⟩ := (vr v).mp vV
    obtain ⟨ji,jvf⟩ := (res.2 j v).mp jv
    obtain ⟨k,ki,sk,nl⟩ := oc_next_index_l kp il ji
    obtain ⟨y,yd,ky⟩ := pf.2.2 k ki
    have vy := pc.isIncreasing.2 j ji k ki sk.predecessor_mem v y jv ky
    exact ⟨y,(vr y).mpr ⟨k,ky⟩,(pc.isLimitOrdinal.1.mem yd).transitive v vy x xv,
      smallcf k y ((res.2 k y).mp ky).2 nl⟩
  obtain ⟨g,W',gc,gn,gR,gcl,gT,gV,_,_,ge⟩ :=
    oc_shelah_ladder_l I Z hw wk ko no dν dχ χκ Tt vclub.1 dense'
  obtain ⟨B,dB⟩ := (hc.2.1 d).mp dν
  have blend : Oc_shelah_blend_d I ω χ d d T H B := by
    rcases hc.2.2 d B dB with ⟨nt,_⟩ | ⟨_,⟨p,pf,pc',blend⟩ | ⟨ne,_⟩⟩
    · exact (nt (wt d ((rr d).mpr ⟨i,id'⟩))).elim
    · exact oc_omega_floor_limit_eq_l I h hw pc.isLimitOrdinal pf ▸ blend
    · exact (ne ((oc_shelah_exception_limit_l I h hw pc.isLimitOrdinal).mpr dχ)).elim
  have cut := oc_shelah_exception_cut_l I h hw wχ dχ gcl blend
    (fun γ gw => by
      obtain ⟨j,jg⟩ := (gR γ).mp gw
      obtain ⟨A,gA,good,cut⟩ := stems (gV γ gw)
      exact ⟨gT γ gw,ge j γ jg χ wχ (Or.inl rfl),A,gA,cut⟩) hc.1
  have clubB : Oc_club_d d B := by
    refine ⟨⟨fun x xb => ((cut x).mp xb).2,?_⟩,?_⟩
    · intro x xd acc
      have ax : Oc_acc_d C x := ⟨acc.1.imp fun y h => ⟨h.1,((cut y).mp h.2).1⟩,
        fun y yx => (acc.2 y yx).imp fun z h => ⟨h.1,h.2.1,((cut z).mp h.2.2).1⟩⟩
      exact (cut x).mpr ⟨club.1.2 x (ao.transitive d dα x xd) ax,xd⟩
    · intro x xd
      obtain ⟨y,yV,xy⟩ := vclub.2 x xd
      obtain ⟨j,jy⟩ := (vr y).mp yV
      obtain ⟨ji,jy⟩ := (res.2 j y).mp jy
      obtain ⟨S',_,yS⟩ := gf.2.2 y (no.transitive α αν y (ffα.output_mem_of_pairMember jy))
      obtain ⟨D',id'⟩ := ((gd y S' yS).1.2.1 i).mp ik
      have yD := ((diagonal i j y ie ji jy).1 S S' D D' aS yS id id').1
      exact ⟨y,(cut y).mpr ⟨(dir y).mpr ⟨ffα.output_mem_of_pairMember jy,Or.inl ⟨yD,wt y ((cutW y).mp yV).1⟩⟩,
        vclub.1.1 y yV⟩,xy⟩
  have good := oc_shelah_good_l I (bo.mem db) clubB (fun x xd => by
    obtain ⟨y,yv,xy⟩ := vclub.2 x xd
    obtain ⟨A,yA,good,ya⟩ := stems yv
    have yd := vclub.1.1 y yv
    exact ⟨y,A,yd,xy,yA,good,fun t => (ya t).trans
      ⟨fun ⟨tc,ty⟩ => ⟨(cut t).mpr ⟨tc,(bo.mem db).transitive y yd t ty⟩,ty⟩,
        fun ⟨tb,ty⟩ => ⟨((cut t).mp tb).1,ty⟩⟩⟩)
  have Cbound {x} (xc : M.mem x C) (xb : M.mem x b) : x = d ∨ M.mem x d := by
    rcases ((dir x).mp xc).2 with ⟨xd,_⟩ | acc
    · exact Or.inr (below x xd xb)
    · refine (bo.compare_eq_l h.1 xb db).elim Or.inl (fun h => Or.inr (h.resolve_right fun dx => ?_))
      obtain ⟨v,vx,dv,vD⟩ := acc.2 d dx
      exact KP.mem_irrefl_d kp d ((bo.mem db).transitive v (below v vD (bo.transitive x xb v vx)) d dv)
  refine ⟨⟨club,?_⟩,?_⟩
  · intro x xα acc
    have xb : M.mem x b := ((oc_omega_tail_acc_l I h hw αl bα sum xα acc).resolve_left (fun eq => by
      subst x
      obtain ⟨y,yb,dy,yc⟩ := acc.2 d db
      exact (Cbound yc yb).elim (fun e => KP.mem_irrefl_d kp d (e ▸ dy))
        (fun yd => KP.mem_irrefl_d kp d ((bo.mem db).transitive y yd d dy))))
    have xd := Cbound (club.1.2 x xα acc) xb
    rcases xd with rfl | xd
    · exact ⟨B,dB,clubB,cut⟩
    · have ax : Oc_acc_d B x :=
        ⟨acc.1.imp fun y h => ⟨h.1,(cut y).mpr ⟨h.2,(bo.mem db).transitive x xd y h.1⟩⟩,
          fun y yx => (acc.2 y yx).imp fun z h =>
            ⟨h.1,h.2.1,(cut z).mpr ⟨h.2.2,(bo.mem db).transitive x xd z h.1⟩⟩⟩
      obtain ⟨A,xA,cl,r⟩ := good.2 x xd ax
      exact ⟨A,xA,cl,fun y => (r y).trans ⟨fun ⟨yb,yx⟩ => ⟨((cut y).mp yb).1,yx⟩,
        fun ⟨yc,yx⟩ => ⟨(cut y).mpr ⟨yc,(bo.mem db).transitive x xd y yx⟩,yx⟩⟩⟩
  · intro S' D' aS' id'
    have eq := gf.1.2 α S S' aS aS'
    subst S'
    exact sf.1.2 i D D' id id' ▸ dir

end YesMetaZFC.SetTheory.Ideal
