import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! # 不可数共尾度处的共同累积点 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Oc_alternate_d / oc_alternate_m (C D x y) in M :=
  ⟪y ∈ D ∧ ∃ t ∈ C, x ∈ t ∧ t ∈ y⟫

/-- 若序数的共尾度不可数，交替走过两个无界集得到的并仍在该序数内。 -/
theorem oc_common_acc_l (Z : M.Models ZF) {ω κ γ C D x}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (cf : M.IsCofinality I κ γ)
    (cγ : M.MemberSubset C γ) (dγ : M.MemberSubset D γ)
    (cu : Oc_unbounded_d γ C) (du : Oc_unbounded_d γ D) (xγ : M.mem x γ) :
    ∃ b, M.mem b γ ∧ M.mem x b ∧ Oc_acc_d C b ∧ Oc_acc_d D b := by
  let kp := ZF.modelsKP Z
  obtain ⟨s,hs⟩ := cf.hasCofinalSequence
  let go := hs.isLimitOrdinal.1
  let φ : BinarySchema 2 := {code := closedₛ (oc_alternate_m (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push D
  have sat x y : φ.denote ρ x y ↔ Oc_alternate_d (M := M) C D x y := readₛ oc_alternate_sat_l ..
  obtain ⟨F,ff,fr⟩ := zf_least_in_ordinal_l Z φ ρ go (fun x xγ => by
    obtain ⟨t,tc,xt⟩ := cu x xγ
    obtain ⟨y,yd,ty⟩ := du t (cγ t tc)
    exact ⟨y,dγ y yd,(sat x y).mpr ⟨yd,t,tc,xt,ty⟩⟩)
  obtain ⟨G,gf,gr⟩ := fn0_to_interp_l I Z ff
  obtain ⟨x₀,x₀γ,xx₀⟩ := hs.isLimitOrdinal.2.2 x xγ
  obtain ⟨f,hf,start,next⟩ := ZFC.iterate_l I Z hw gf x₀γ
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I hf.1 hf.2.1
  obtain ⟨b,bu⟩ := KP.exists_union kp R
  obtain ⟨a,aγ,upper⟩ := (cf.range_bounded_of_domain_mem Z I wk hf rr).exists_bound
  have ro t (tr : M.mem t R) : M.mem t γ :=
    ((rr t).mp tr).elim fun _ ft => hf.output_mem_of_pairMember ft
  have bo := Structure.IsOrdinal.of_union kp bu (fun t tr => go.mem (ro t tr))
  have bγ := ordinal_down_l kp bo go (fun t ht => by
    obtain ⟨v,vr,tv⟩ := (bu t).mp ht
    exact (upper v vr).elim (fun eq => eq ▸ tv) (fun va => (go.mem aγ).transitive v va t tv)) aγ
  obtain ⟨z,ze,zw⟩ := hw.1.1
  have xb := (bu x).mpr ⟨x₀,(rr x₀).mpr ⟨z,start z ze⟩,xx₀⟩
  have advance {t} (tr : M.mem t R) :
      ∃ v w, M.mem v C ∧ M.mem w D ∧ M.mem t v ∧ M.mem v w ∧ M.mem w R := by
    obtain ⟨n,nt⟩ := (rr t).mp tr
    obtain ⟨m,mn,mw⟩ := hw.1.2 n (hf.input_mem_of_pairMember nt)
    obtain ⟨w,_,mw'⟩ := hf.2.2 m mw
    obtain ⟨wd,v,vc,tv,vw⟩ := (sat t w).mp (fr t w ((gr t w).mp (next n m t w mn nt mw'))).2.2
    exact ⟨v,w,vc,wd,tv,vw,(rr w).mpr ⟨m,mw'⟩⟩
  have inside {w} (wr : M.mem w R) : M.mem w b := by
    obtain ⟨v,y,_,_,wv,vy,yr⟩ := advance wr
    exact (bu w).mpr ⟨y,yr,(go.mem (ro y yr)).transitive v vy w wv⟩
  have both t (tb : M.mem t b) :
      (∃ a, M.mem a b ∧ M.mem t a ∧ M.mem a C) ∧
      (∃ a, M.mem a b ∧ M.mem t a ∧ M.mem a D) := by
    obtain ⟨a,ar,ta⟩ := (bu t).mp tb
    obtain ⟨v,w,vc,wd,av,vw,wr⟩ := advance ar
    have wb := inside wr
    have vb := bo.transitive w wb v vw
    have tv := (bo.mem vb).transitive a av t ta
    exact ⟨⟨v,vb,tv,vc⟩,w,wb,(bo.mem wb).transitive v vw t tv,wd⟩
  exact ⟨b,bγ,xb,⟨(both x xb).1.imp fun _ h => ⟨h.1,h.2.2⟩,fun t tb => (both t tb).1⟩,
    (both x xb).2.imp (fun _ h => ⟨h.1,h.2.2⟩),fun t tb => (both t tb).2⟩

end YesMetaZFC.SetTheory.Ideal
