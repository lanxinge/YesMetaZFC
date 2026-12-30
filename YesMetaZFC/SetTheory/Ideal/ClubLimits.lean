import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! # 不可数共尾度处的共同累积点 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

variable {n : Nat} (φ : BinarySchema n) in
private set_predicate Oc_progress_d / oc_progress_m (ρ:assign[n] b) in M using φ :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(b) ∧
    ∀ t ∈ b, ∃ v ∈ b, t ∈ v ∧ ∃ w ∈ b, binary_pred_sat_l(ρ,v,w)⟫

/-- 在不可数共尾度处迭代任一可定义的严格向上关系。
有一个 club 的每个点 b 都在其下无界多处见证该关系，且两端同在 b 以下。
不要求底序数正则，也无需选择一族迭代。 -/
theoremₛ oc_progress_club_l (Z : M.Models ZF) {ω κ γ}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (cf : M.IsCofinality I κ γ)
    {n} (φ : BinarySchema n) (ρ : Env M n)
    (total : ∀ x, M.mem x γ → ∃ y, M.mem y γ ∧ φ.denote ρ x y)
    (up : ∀ x y, M.mem y γ → φ.denote ρ x y → M.mem x y) :
    ∃ C, Oc_club_d γ C ∧ ∀ b, M.mem b C → M.IsLimitOrdinal b ∧
      ∀ t, M.mem t b → ∃ v, M.mem v b ∧ M.mem t v ∧ ∃ w, M.mem w b ∧ φ.denote ρ v w := by
  let kp := ZF.modelsKP Z
  obtainₛ s from cf.hasCofinalSequence
  let go := hs.isLimitOrdinal.1
  obtainₛ C,read := ⟪b ∈ γ | Oc_progress_d[φ](ρ,b)⟫
  refine ⟨C,⟨⟨fun _ h => ((read _).mp h).1,?_⟩,?_⟩,fun _ h => ((read _).mp h).2⟩
  · intro b bg acc
    have ob := go.mem bg
    refine (read b).mpr ⟨bg,acc.limit_l ob,?_⟩
    intro t tb
    haveₛ⟨x,xb,tx,xc⟩ := acc.2 _ tb
    haveₛ⟨v,vx,tv,w,wx,step⟩ := ((read x).mp xc).2.2 t tx
    exact ⟨v,ob.transitive _ xb _ vx,tv,w,ob.transitive _ xb _ wx,step⟩
  intro x xγ
  haveₛ⟨F,ff,fr⟩ := zf_least_in_ordinal_l Z φ ρ go total
  obtain ⟨G,gf,gr⟩ := fn0_to_interp_l I Z ff
  obtain ⟨x₀,x₀γ,xx₀⟩ := hs.isLimitOrdinal.2.2 x xγ
  obtain ⟨f,hf,start,next⟩ := ZFC.iterate_l I Z hw gf x₀γ
  letₛ b := ⟪⋃(ranₛ(f) as R)⟫ with bu
  obtain ⟨a,aγ,upper⟩ := (cf.range_bounded_of_domain_mem Z I wk hf hR).exists_bound
  have ro t (tr : M.mem t R) : M.mem t γ :=
    ((hR t).mp tr).elim fun _ ft => hf.output_mem_of_pairMember ft
  have bo := Structure.IsOrdinal.of_union kp bu (fun t tr => go.mem (ro t tr))
  have bγ := ordinal_down_l kp bo go (fun t ht => by
    obtain ⟨v,vr,tv⟩ := (bu t).mp ht
    exact (upper v vr).elim (fun eq => eq ▸ tv) (fun va => (go.mem aγ).transitive v va t tv)) aγ
  obtain ⟨z,ze,zw⟩ := hw.1.1
  have xb := (bu x).mpr ⟨x₀,(hR x₀).mpr ⟨z,start z ze⟩,xx₀⟩
  have advance {t} (tr : M.mem t R) :
      ∃ w, M.mem w R ∧ M.mem t w ∧ φ.denote ρ t w := by
    haveₛ⟨i,it⟩ := (hR t).mp tr
    haveₛ⟨m,mi,mw⟩ := hw.1.2 i (by chaseₛ)
    chaseₛ [hf] at m as ⟨w,wγ,mw'⟩
    have step := (fr t w ((gr t w).mp (fillₛ next via []))).2.2
    exact ⟨w,(hR w).mpr ⟨m,mw'⟩,up _ _ wγ step,step⟩
  have inside {w} (wr : M.mem w R) : M.mem w b := by
    haveₛ⟨y,yr,wy,_⟩ := advance wr
    exact (bu w).mpr ⟨y,yr,wy⟩
  refine ⟨b,(read b).mpr ⟨bγ,⟨bo,⟨x,xb⟩,?_⟩,?_⟩,xb⟩
  · intro t tb
    haveₛ⟨v,vr,tv⟩ := (bu t).mp tb
    exact ⟨v,inside vr,tv⟩
  intro t tb
  haveₛ⟨v,vr,tv⟩ := (bu t).mp tb
  haveₛ⟨w,wr,_,step⟩ := advance vr
  exact ⟨v,inside vr,tv,w,inside wr,step⟩

private set_predicate Oc_alternate_d / oc_alternate_m (C D x y) in M :=
  ⟪y ∈ D ∧ ∃ t ∈ C, x ∈ t ∧ t ∈ y⟫

/-- 若序数的共尾度不可数，交替走过两个无界集得到的并仍在该序数内。 -/
theoremₛ oc_common_acc_l (Z : M.Models ZF) {ω κ γ C D x}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (cf : M.IsCofinality I κ γ)
    (cγ : M.MemberSubset C γ) (dγ : M.MemberSubset D γ)
    (cu : Oc_unbounded_d γ C) (du : Oc_unbounded_d γ D) (xγ : M.mem x γ) :
    ∃ b, M.mem b γ ∧ M.mem x b ∧ Oc_acc_d C b ∧ Oc_acc_d D b := by
  obtainₛ s from cf.hasCofinalSequence
  let go := hs.isLimitOrdinal.1
  let φ : BinarySchema 2 := {code := closedₛ set! (y x D C) ⟪⌜oc_alternate_m⌝ₚ(C, D, x, y)⟫}
  let ρ := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push D
  have sat x y : φ.denote ρ x y ↔ Oc_alternate_d (M := M) C D x y := readₛ oc_alternate_sat_l ..
  haveₛ⟨S,club,points⟩ := oc_progress_club_l I Z hw wk cf φ ρ (fun a ag => by
    haveₛ⟨t,tc,at'⟩ := cu a ag
    haveₛ⟨y,yd,ty⟩ := du t (cγ t tc)
    exact ⟨y,dγ y yd,(sat a y).mpr ⟨yd,t,tc,at',ty⟩⟩) (fun a y yg step => by
      haveₛ⟨_,t,_,at',ty⟩ := (sat a y).mp step
      exact (go.mem yg).transitive _ ty _ at')
  haveₛ⟨b,bs,xb⟩ := club.2 x xγ
  haveₛ⟨lim,steps⟩ := points b bs
  have both t (tb : M.mem t b) :
      (∃ a, M.mem a b ∧ M.mem t a ∧ M.mem a C) ∧
      (∃ a, M.mem a b ∧ M.mem t a ∧ M.mem a D) := by
    haveₛ⟨a,ab,ta,w,wb,step⟩ := steps t tb
    haveₛ⟨wd,v,vc,av,vw⟩ := (sat _ _).mp step
    have bo := lim.1
    have vb := bo.transitive w wb v vw
    have tv := (bo.mem vb).transitive a av t ta
    exact ⟨⟨v,vb,tv,vc⟩,w,wb,(bo.mem wb).transitive v vw t tv,wd⟩
  exact ⟨b,club.1.1 _ bs,xb,⟨(both x xb).1.imp fun _ h => ⟨h.1,h.2.2⟩,fun t tb => (both t tb).1⟩,
    (both x xb).2.imp (fun _ h => ⟨h.1,h.2.2⟩),fun t tb => (both t tb).2⟩

end YesMetaZFC.SetTheory.Ideal
