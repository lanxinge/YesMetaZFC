import YesMetaZFC.SetTheory.Ideal.ClubSquareLimit

/-! # Shelah 引理 4.4：带末尾 ω 块时的直接闭集 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 在 b+ω 内严格高于 b 的点都是后继。 -/
theorem oc_omega_tail_successor_l (Z : M.Models ZF) {ω b α x} (hw : M.IsOmega ω)
    (ao : M.IsOrdinal α) (sum : M.IsOrdinalAddition I α b ω) (xα : M.mem x α) (bx : M.mem b x) :
    ∃ a, M.SuccessorOf x a := by
  classical
  let kp := ZF.modelsKP Z
  let wo := hw.isOrdinal kp
  obtain ⟨n,nw,add⟩ := ((ZF.ordinalAddition_mem_iff Z I wo sum).mp xα).resolve_left
    (fun xb => KP.mem_irrefl_d kp b ((ao.mem (ao.transitive x xα b bx)).transitive x xb b bx))
  have ne : ∃ m, M.mem m n := Classical.byContradiction fun h =>
    KP.mem_irrefl_d kp b (((ZF.ordinalAddition_zero_iff Z I (fun x hx => h ⟨x,hx⟩)).mp add) ▸ bx)
  obtain ⟨m,mw,nm⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ne
  obtain ⟨a,_,sa⟩ := (ZF.ordinalAddition_successor_iff Z I (wo.mem mw) nm).mp add
  exact ⟨a,sa⟩

/-- 末尾 ω 块不会引入严格高于起点的新累积点。 -/
theorem oc_omega_tail_acc_l (Z : M.Models ZF) {ω α b C x}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (bα : M.mem b α)
    (sum : M.IsOrdinalAddition I α b ω) (xα : M.mem x α) (acc : Oc_acc_d C x) :
    x = b ∨ M.mem x b := by
  refine (lim.1.compare_eq_l Z.1 xα bα).elim Or.inl (fun h => Or.inr (h.resolve_right fun bx => ?_))
  obtain ⟨y,ys⟩ := oc_omega_tail_successor_l I Z hw lim.1 sum xα bx
  balance [Oc_acc_d.not_successor_l, ZF.modelsKP, lim.1.mem]

/-- 末尾 ω 块对应非例外情形，并保证原始候选集闭且无界。 -/
theorem oc_shelah_omega_direct_l (Z : M.Models ZFC)
    {ω κ ν α b T G R z i χ H C S D}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ko : M.IsOrdinal κ) (no : M.IsOrdinal ν)
    (αν : M.mem α ν) (bα : M.mem b α) (sum : M.IsOrdinalAddition I α b ω)
    (Tt : Oc_small_ordinals_d I κ ν T) (wχ : M.mem ω χ)
    (gf : M.IsSetFunctionFromTo I G ν R) (gd : ∀ α F, M.PairMember I α F G → Oc_shelah_series_d I κ z α F)
    (hc : Oc_shelah_candidate_d I ω χ ν T G i H) (ac : M.PairMember I α C H)
    (aS : M.PairMember I α S G) (iD : M.PairMember I i D S) :
    Oc_shelah_direct_d (M := M) α T D C ∧ Oc_club_d α C := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let ao := no.mem αν
  obtain ⟨a,ak,ds⟩ := ((gd α S aS).1.2.2.1 i D iD).2
  have cfω := oc_add_omega_cf_l I h hw (ao.mem bα) sum
  obtain ⟨f,fc⟩ := cfω.hasCofinalSequence
  let lim := fc.isLimitOrdinal
  have at' := (Tt α).mpr ⟨αν,(oc_short_limit_cf_l I Z ko cfω).mpr wk⟩
  have dir : Oc_shelah_direct_d (M := M) α T D C := by
    rcases hc.2.2 α C ac with ⟨nt,_⟩ | ⟨_,⟨p,pf,cf',_⟩ | ⟨_,S',D',aS',iD',dir⟩⟩
    · exact (nt at').elim
    · have eq := cfω.eq ((oc_shelah_exception_limit_l I h hw lim).mp ⟨p,pf,cf'⟩)
      exact (KP.mem_irrefl_d kp χ (eq ▸ wχ)).elim
    · have e := gf.1.2 α S S' aS aS'
      subst S'
      have e := (gd α S aS).1.1.2 i D D' iD iD'
      exact e.symm ▸ dir
  obtain ⟨C',cd,closed,_⟩ := oc_shelah_direct_l I h no αν ds ak Tt
  have e := h.1.eq_of_same_members C C' (fun x => (dir x).trans (cd x).symm)
  subst C'
  obtain ⟨V,va,vu,δ,dk,ds'⟩ : ∃ U, Oc_short_cofinal_d I κ α U := by
    have short := (oc_short_limit_cf_l I Z ko cfω).mpr wk
    rcases short with empty | ⟨p,s⟩ | ex
    · exact (lim.2.1.elim empty).elim
    · exact (Oc_acc_d.not_successor_l kp ao s ⟨lim.2.1.imp fun _ h => ⟨h,h⟩,
        fun x hx => (lim.2.2 x hx).imp fun _ h => ⟨h.1,h.2,h.1⟩⟩).elim
    · exact ex
  have un := ((gd α S aS).2.1 i D iD).2.2 ⟨V,va,vu,δ,dk,ds'⟩
  refine ⟨dir,closed,fun x xα => ?_⟩
  have hit {p} (pα : M.mem p α) (bp : b = p ∨ M.mem b p) (xp : x = p ∨ M.mem x p) :
      ∃ y, M.mem y C ∧ M.mem x y := by
    obtain ⟨y,yd,py⟩ := un p pα
    have yα := ((gd α S aS).1.2.2.1 i D iD).1 y yd
    have yo := ao.mem yα
    have by' := bp.elim (fun e => e.symm ▸ py) (yo.transitive p py b)
    have xy := xp.elim (fun e => e.symm ▸ py) (yo.transitive p py x)
    have yt := (Tt y).mpr ⟨no.transitive α αν y yα,Or.inr (Or.inl (oc_omega_tail_successor_l I h hw ao sum yα by'))⟩
    exact ⟨y,(dir y).mpr ⟨yα,Or.inl ⟨yd,yt⟩⟩,xy⟩
  exact (ao.compare_eq_l h.1 bα xα).elim
    (fun e => hit xα (Or.inl e) (Or.inl rfl))
    (fun order => order.elim (fun bx => hit xα (Or.inr bx) (Or.inl rfl))
      (fun xb => hit bα (Or.inl rfl) (Or.inr xb)))

/-- 起点为零或本身已有小共尾度归纳证书时，末尾 ω 块的累积点由起点以下的证书决定。 -/
theorem oc_shelah_omega_small_ready_l (Z : M.Models ZFC) {ω κ ν α b T G R z}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (no : M.IsOrdinal ν) (αν : M.mem α ν) (bα : M.mem b α)
    (sum : M.IsOrdinalAddition I α b ω) (Tt : Oc_small_ordinals_d I κ ν T)
    (gf : M.IsSetFunctionFromTo I G ν R) (gd : ∀ α F, M.PairMember I α F G → Oc_shelah_series_d I κ z α F)
    (before : (∀ x, ¬ M.mem x b) ∨ (M.IsLimitOrdinal b ∧ ∃ E, Oc_shelah_ready_d I ω κ ν T G b E)) :
    ∃ E, Oc_shelah_ready_d I ω κ ν T G α E := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let ko := reg.isCardinal.1
  let ao := no.mem αν
  have αl := (ZF.ordinalAddition_isNormalOrdinalFunction h I (ao.mem bα)).limit_value (hw.isLimitOrdinal kp) sum
  obtain ⟨S,_,aS⟩ := gf.2.2 α αν
  have sf := (gd α S aS).1
  have clean {i χ H C} (ik : M.mem i κ) (wχ : M.mem ω χ)
      (hc : Oc_shelah_candidate_d I ω χ ν T G i H) (ac : M.PairMember I α C H) :
      ∃ D, M.PairMember I i D S ∧ Oc_shelah_direct_d (M := M) α T D C ∧ Oc_club_d α C := by
    obtain ⟨D,id⟩ := (sf.2.1 i).mp ik
    exact ⟨D,id,oc_shelah_omega_direct_l I Z hw wk ko no αν bα sum Tt wχ gf gd hc ac aS id⟩
  have same {i C D} (id : M.PairMember I i D S) (dir : Oc_shelah_direct_d (M := M) α T D C)
      (F U) (aF : M.PairMember I α F G) (iU : M.PairMember I i U F) : Oc_shelah_direct_d (M := M) α T U C := by
    have e := gf.1.2 α S F aS aF
    subst F
    exact sf.1.2 i D U id iU ▸ dir
  rcases before with empty | ⟨bl,E,ready⟩
  · refine ⟨κ,oc_self_club_l reg.isLimitOrdinal,?_⟩
    intro i ik χ wχ ci H hc C ac
    obtain ⟨D,id,dir,club⟩ := clean ik wχ hc ac
    exact ⟨⟨club,fun x xα a => ((oc_omega_tail_acc_l I h hw αl bα sum xα a).elim
      (fun e => (a.1.elim fun y h => empty y (e ▸ h.1)))
      (empty x)).elim⟩,same id dir⟩
  · have bν := no.transitive α αν b bα
    obtain ⟨F,_,bF⟩ := gf.2.2 b bν
    obtain ⟨Q,Qc,align⟩ := oc_filtration_agree_l I h hw wk reg (ao.transitive b bα) sf (gd b F bF).1
    obtain ⟨V,Vc,vr⟩ := oc_inter_club_l I h hw wk reg ready.1 Qc
    refine ⟨V,Vc,?_⟩
    intro i iv χ wχ ci H hc C ac
    obtain ⟨ie,iq⟩ := (vr i).mp iv
    have ik := Vc.1.1 i iv
    obtain ⟨D,id,dir,club⟩ := clean ik wχ hc ac
    obtain ⟨U,iu⟩ := ((gd b F bF).1.2.1 i).mp ik
    obtain ⟨B,bB⟩ := (hc.2.1 b).mp bν
    obtain ⟨g,db⟩ := ready.2 i ie χ wχ ci H hc B bB
    have cut := oc_shelah_direct_restrict_l ao bα (align i D U iq id iu) dir (db F U bF iu)
    refine ⟨⟨club,?_⟩,same id dir⟩
    intro x xα acc
    rcases oc_omega_tail_acc_l I h hw αl bα sum xα acc with rfl | xb
    · exact ⟨B,bB,g.1,cut⟩
    · have ax : Oc_acc_d B x := ⟨acc.1.imp fun y h => ⟨h.1,(cut y).mpr ⟨h.2,(ao.mem bα).transitive x xb y h.1⟩⟩,
        fun y yx => (acc.2 y yx).imp fun z h =>
          ⟨h.1,h.2.1,(cut z).mpr ⟨h.2.2,(ao.mem bα).transitive x xb z h.1⟩⟩⟩
      obtain ⟨A,xA,club',read⟩ := g.2 x xb ax
      exact ⟨A,xA,club',fun y => (read y).trans ⟨fun ⟨yb,yx⟩ => ⟨((cut y).mp yb).1,yx⟩,
        fun ⟨yc,yx⟩ => ⟨(cut y).mpr ⟨yc,(ao.mem bα).transitive x xb y yx⟩,yx⟩⟩⟩

end YesMetaZFC.SetTheory.Ideal
