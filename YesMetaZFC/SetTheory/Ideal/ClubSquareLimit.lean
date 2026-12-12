import YesMetaZFC.SetTheory.Ideal.ClubSquareAlign

/-! # Shelah 引理 4.4 的连续列归纳步 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 对正规共尾列上每个适用归纳假设的点同时对齐，再证明直接闭集和例外闭集同值。 -/
theorem oc_shelah_no_tail_ready_l (Z : M.Models ZFC) {ω κ ν α η T G R z}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (no : M.IsOrdinal ν) (αν : M.mem α ν) (cf : M.IsCofinality I η α)
    (hk : M.mem η κ) (Tt : Oc_small_ordinals_d I κ ν T)
    (gf : M.IsSetFunctionFromTo I G ν R) (gd : ∀ α F, M.PairMember I α F G → Oc_shelah_series_d I κ z α F)
    (dense : ∀ x, M.mem x α → ∃ y, M.mem y α ∧ M.mem x y ∧ M.IsCofinality I ω y)
    (prior : ∀ β, M.mem β α → M.mem β T → M.IsLimitOrdinal β → ∃ E, Oc_shelah_ready_d I ω κ ν T G β E) :
    ∃ E, Oc_shelah_ready_d I ω κ ν T G α E := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let ao := no.mem αν
  let ko := reg.isCardinal.1
  obtain ⟨f,W,fc,norm,rr,wc,wt,_,wl,_,other⟩ :=
    oc_shelah_ladder_l I Z hw wk ko no αν cf (ko.transitive η hk) Tt ⟨fun _ => id,fun _ h _ => h⟩ dense
  let ff := fc.isSetFunctionFromTo
  have ready j β (jb : M.PairMember I j β f) : ∃ E, Oc_shelah_ready_d I ω κ ν T G β E := by
    have bw := (rr β).mpr ⟨j,jb⟩
    balance [prior, ff.output_mem_of_pairMember, wt, wl]
  obtain ⟨E,Ec,align⟩ := oc_shelah_alignment_l I Z hw wk reg no αν hk gf gd ff ready
  refine ⟨E,Ec,?_⟩
  intro i ie χ wχ ci H hc C ac
  obtain ⟨S,_,aS⟩ := gf.2.2 α αν
  have sf := (gd α S aS).1
  have ik := Ec.1.1 i ie
  obtain ⟨D,iD⟩ := (sf.2.1 i).mp ik
  obtain ⟨_,a,ak,ds⟩ := sf.2.2.1 i D iD
  obtain ⟨U,direct,closed,ut⟩ := oc_shelah_direct_l I h no αν ds ak Tt
  have same {β} (bw : M.mem β W) :
      ∃ B, M.PairMember I β B H ∧ Oc_shelah_good_d I H β B ∧
        ∀ x, M.mem x B ↔ M.mem x U ∧ M.mem x β := by
    obtain ⟨j,jb⟩ := (rr β).mp bw
    have bα := ff.output_mem_of_pairMember jb
    have bν := no.transitive α αν β bα
    obtain ⟨B,bB⟩ := (hc.2.1 β).mp bν
    obtain ⟨S',_,bS⟩ := gf.2.2 β bν
    obtain ⟨D',id⟩ := ((gd β S' bS).1.2.1 i).mp ik
    obtain ⟨eq,good⟩ := align i j β ie jb
    obtain ⟨g,dir⟩ := good χ wχ ci H hc B bB
    exact ⟨B,bB,g,oc_shelah_direct_restrict_l ao bα (eq S S' D D' aS bS iD id).2 direct (dir S' D' bS id)⟩
  have clubU : Oc_club_d α U := ⟨closed,fun x xa => by
    obtain ⟨β,bw,xb⟩ := wc.2 x xa
    obtain ⟨j,jb⟩ := (rr β).mp bw
    obtain ⟨S',_,bS⟩ := gf.2.2 β (no.transitive α αν β (wc.1.1 β bw))
    obtain ⟨D',id⟩ := ((gd β S' bS).1.2.1 i).mp ik
    exact ⟨β,(direct β).mpr ⟨wc.1.1 β bw,Or.inl ⟨((align i j β ie jb).1 S S' D D' aS bS iD id).1,wt β bw⟩⟩,xb⟩⟩
  have eq : C = U := by
    rcases hc.2.2 α C ac with ⟨not',empty⟩ | ⟨at',⟨b,bf,cf',blend⟩ | ⟨_,S',D',aS',id,dir⟩⟩
    · exact (not' ((Tt α).mpr ⟨αν,(oc_short_limit_cf_l I Z ko cf).mpr hk⟩)).elim
    · have ba := oc_omega_floor_limit_eq_l I h hw fc.isLimitOrdinal bf
      subst b
      have e := cf'.eq cf
      have es β (bw : M.mem β W) : M.mem β T ∧ ¬ Oc_shelah_exception_d I ω χ β ∧
          ∃ B, M.PairMember I β B H ∧ M.MemberSubset B β := by
        obtain ⟨j,jb⟩ := (rr β).mp bw
        obtain ⟨B,bB,good,_⟩ := same bw
        exact ⟨wt β bw,other j β jb χ wχ (Or.inl e),B,bB,good.1.1.1⟩
      have mono β γ B B' (bw : M.mem β W) (gw : M.mem γ W) (bg : M.mem β γ)
          (bB : M.PairMember I β B H) (gB' : M.PairMember I γ B' H) : M.MemberSubset B B' := by
        obtain ⟨X,bX,_,xb⟩ := same bw
        obtain ⟨Y,gY,_,yg⟩ := same gw
        have e := hc.1.2 β B X bB bX
        have e' := hc.1.2 γ B' Y gB' gY
        subst X Y
        exact fun x hx => (yg x).mpr ⟨((xb x).mp hx).1,(ao.mem (wc.1.1 γ gw)).transitive β bg x ((xb x).mp hx).2⟩
      have union := oc_shelah_blend_union_l I h hw wχ cf' wc blend es mono
      apply h.1.eq_of_same_members C U
      intro x
      refine (union x).trans ⟨?_,?_⟩
      · rintro ⟨xa,n | ⟨β,bw,B,bB,xb⟩⟩
        · exact (n xa).elim
        · obtain ⟨Y,bY,_,view⟩ := same bw
          exact ((view x).mp (hc.1.2 β B Y bB bY ▸ xb)).1
      · intro xu
        have xa := closed.1 x xu
        obtain ⟨β,bw,xb⟩ := wc.2 x xa
        obtain ⟨B,bB,_,view⟩ := same bw
        exact ⟨xa,Or.inr ⟨β,bw,B,bB,(view x).mpr ⟨xu,xb⟩⟩⟩
    · have e := gf.1.2 α S S' aS aS'
      subst S'
      have e := sf.1.2 i D D' iD id
      subst D'
      exact h.1.eq_of_same_members C U (fun x => (dir x).trans (direct x).symm)
  subst C
  refine ⟨oc_shelah_good_l I ao clubU (fun x xa => ?_),?_⟩
  · obtain ⟨β,bw,xb⟩ := wc.2 x xa
    obtain ⟨B,bB,good,view⟩ := same bw
    exact ⟨β,B,wc.1.1 β bw,xb,bB,good,view⟩
  · intro S' D' aS' id
    have e := gf.1.2 α S S' aS aS'
    subst S'
    have e := sf.1.2 i D D' iD id
    exact e ▸ direct

end YesMetaZFC.SetTheory.Ideal
