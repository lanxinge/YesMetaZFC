import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinShell
import YesMetaZFC.Model.Forcing.Distributive.NoNewCountable

/-! # 目标壳俱乐部进入实际平稳迹选择 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

set_predicate Co_shell_intersect_d / co_shell_intersect_m (X H Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ X ∧ x ∈ H⟫

/-- 把壳层上的俱乐部拉回任意包含该壳层的环境。构造实际交壳序列来验证闭性。 -/
theorem co_shell_club_pull_l (CM : M.Models ZFC) {ω H K D : M.Domain}
    (hw : M.IsOmega ω) (HK : M.MemberSubset H K)
    (club : Cc_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω H D) :
    ∃ C, Cc_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω K C ∧
      ∀ X, M.mem X C ↔ M.MemberSubset X K ∧
        M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X ω ∧
        ∃ Y, M.mem Y D ∧ Co_shell_intersect_d X H Y := by
  let Z := ZFC.models_zf_l CM
  let P := ZF.modelsKP Z
  let I := kp_pair_l P
  obtain_dep ⟨C₀,all,read₀⟩ := ZFC.cc_all_l I CM hw K
  let ρ : Env M 2 := ⟨Fin.cases H (fun _ => D),fun _ => H⟩
  let φ : UnarySchema 2 :=
    {code := closedₛ Formula.existsMem (.bound 2) (co_shell_intersect_m (.bound 1) (.bound 2) .newest)}
  obtain_dep ⟨C,read⟩ := ZF.separation_exists_d Z φ ρ C₀
  have spec X : M.mem X C ↔ M.MemberSubset X K ∧ M.CardinalLessOrEqual I X ω ∧
      ∃ Y, M.mem Y D ∧ Co_shell_intersect_d X H Y := by
    rw [read X,read₀ X, and_assoc]
    exact and_congr_right (fun _ => and_congr_right fun _ =>
      (Formula.satisfies_existsMem_iff (ρ.push X) (.bound 2) _).trans
        (exists_congr fun Y => and_congr_right fun _ =>
          co_shell_intersect_sat_l ((ρ.push X).push Y) (.bound 1) (.bound 2) .newest))
  refine ⟨C,⟨fun X h => ⟨((spec X).mp h).1,((spec X).mp h).2.1⟩,?_,?_⟩,spec⟩
  · intro A AK aω
    obtain_dep ⟨Y,hY⟩ := KP.intersection_exists_d P A H
    obtain_dep ⟨f,inj⟩ := aω
    obtain_dep ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I (fun x h => ((hY x).mp h).1)
    obtain_dep ⟨B,bD,yB⟩ := club.unbounded Y (fun x h => ((hY x).mp h).2)
      (ZF.exists_compositionInjection Z I inc inj)
    obtain_dep ⟨X,hX⟩ := KP.exists_unionOfTwo P A B
    have ⟨bH,bω⟩ := club.members B bD
    have xK : M.MemberSubset X K := fun x h => ((hX x).mp h).elim (AK x) (fun h => HK x (bH x h))
    have meet : Co_shell_intersect_d X H B := fun x =>
      ⟨fun h => ⟨(hX x).mpr (.inr h),bH x h⟩,fun ⟨h,hH⟩ =>
        ((hX x).mp h).elim (fun ha => yB x ((hY x).mpr ⟨ha,hH⟩)) id⟩
    exact ⟨X,(spec X).mpr ⟨xK,ZF.countable_union_two_l I Z hw ⟨f,inj⟩ bω hX,B,bD,meet⟩,
      fun x h => (hX x).mpr (.inl h)⟩
  · intro f X ff inc un
    let σ : Env M 2 := ⟨Fin.cases f (fun _ => H),fun _ => H⟩
    let ψ : BinarySchema 2 :=
      {code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
        (co_shell_intersect_m .newest (.bound 4) (.bound 1)))}
    have sat a Y : ψ.denote σ a Y ↔ ∃ s, Rd_entry_d a s f ∧ Co_shell_intersect_d s H Y := by
      apply (BinarySchema.read_open _ _ σ a Y).trans
      exact (Formula.satisfies_exists_iff _ _).trans (exists_congr fun s =>
        (Formula.satisfies_conj_iff _ _ _).trans (and_congr
          (rd_entry0_sat_l Z.1 _ _ _ _) (co_shell_intersect_sat_l _ _ _ _)))
    obtain_dep ⟨g,fg,edges⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ σ (source := ω) (target := D)
      (fun n hn => by
        obtain_dep ⟨s,sC,ns⟩ := ff.2.2 n hn
        obtain_dep ⟨Y,_,hY⟩ := ((spec s).mp sC).2.2
        exact ⟨Y,(sat n Y).mpr ⟨s,ns,hY⟩⟩)
      (fun n _ A B a b => by
        obtain_dep ⟨s,ns,sa⟩ := (sat n A).mp a
        obtain_dep ⟨t,nt,tb⟩ := (sat n B).mp b
        have eq := ff.1.2 n s t ns nt
        exact Z.1.eq_of_same_members _ _ fun x => (sa x).trans ((eq ▸ tb : Co_shell_intersect_d s H B) x).symm)
      (fun n Y hn a => by
        obtain_dep ⟨s,ns,ys⟩ := (sat n Y).mp a
        obtain_dep ⟨B,bD,bs⟩ := ((spec s).mp (ff.output_mem_of_pairMember ns)).2.2
        exact (Z.1.eq_of_same_members B Y (fun x => (bs x).trans (ys x).symm)) ▸ bD)
    have readG {n Y} (h : Rd_entry_d n Y g) := (sat n Y).mp ((edges n Y).mp h).2
    have gi : Cc_increasing_d I g := fun n m Y W nm ny mw x xy => by
      obtain_dep ⟨s,ns,ys⟩ := readG ny
      obtain_dep ⟨t,mt,wt⟩ := readG mw
      obtain_dep ⟨xs,xH⟩ := (ys x).mp xy
      exact (wt x).mpr ⟨inc n m s t nm ns mt x xs,xH⟩
    obtain_dep ⟨Y,hy⟩ := KP.intersection_exists_d P X H
    have gu : Cc_union_d I g Y := fun x => ⟨fun hx => by
      obtain_dep ⟨xX,xH⟩ := (hy x).mp hx
      obtain_dep ⟨n,s,ns,xs⟩ := (un x).mp xX
      have hn := ff.input_mem_of_pairMember ns
      obtain_dep ⟨W,_,nw⟩ := fg.2.2 n hn
      obtain_dep ⟨t,nt,wt⟩ := readG nw
      exact ⟨n,W,nw,(wt x).mpr ⟨ff.1.2 n s t ns nt ▸ xs,xH⟩⟩,
      fun ⟨n,W,nw,xw⟩ => by
        obtain_dep ⟨s,ns,ws⟩ := readG nw
        exact (hy x).mpr ⟨(un x).mpr ⟨n,s,ns,((ws x).mp xw).1⟩,((ws x).mp xw).2⟩⟩
    have ff₀ : M.IsSetFunctionFromTo I f ω C₀ :=
      ⟨ff.1,ff.2.1,fun n hn => (ff.2.2 n hn).imp fun s ⟨sC,ns⟩ => by
        obtain_dep ⟨sK,sω,_⟩ := (spec s).mp sC
        exact ⟨(read₀ s).mpr ⟨sK,sω⟩,ns⟩⟩
    obtain ⟨xK,xω⟩ := all.members X (all.closed f X ff₀ inc un)
    exact (spec X).mpr ⟨xK,xω,Y,club.closed g Y fg gi gu,hy⟩

/-- 可数分配坍缩中，原俱乐部的检查名仍给出实际俱乐部。
    任意递增序列都整体回拉，随后比较两边的并。 -/
theorem co_shell_club_ground_l (Z : M.Models ZF) {B R z ω b H C : M.Domain}
    (O : Cond_order_d M B R z) (hw : M.IsOmega ω) (dist : Distributive_d (M := M) B R z ω)
    {G : M.Domain → Prop} (g : Generic_d M B R z G) (bg : G b)
    (club : Cc_club_d (kp_pair_l (ZF.modelsKP Z)) ω H C)
    (e : M.Domain → (extension_l M Z B R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ev : ∀ a s, Check_d M b a s → Qval_d M B R z G s (e a)) :
    Cc_club_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e ω) (e H) (e C) := by
  let F := extension_l M Z B R z G
  let ZF₀ := preserves_zf_l O Z g
  let I := kp_pair_l (ZF.modelsKP Z)
  have mem {x y} : F.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei ef
  have sub {x y} : F.MemberSubset (e x) (e y) ↔ M.MemberSubset x y := image_subset_iff_l e ei ef
  refine ⟨fun X xc => ?_,fun X xH xω => ?_,fun f Y ff inc un => ?_⟩
  · obtain ⟨X,xC,rfl⟩ := (ef C X).mp xc
    obtain_dep ⟨xH,f,fn⟩ := club.members X xC
    exact ⟨sub.mpr xH,e f,image_injection_l e ei ef fn⟩
  · obtain_dep ⟨A,aH,aω,rfl⟩ := no_new_countable_l O Z g hw dist bg e ev ef xH xω
    obtain_dep ⟨X,xc,ax⟩ := club.unbounded A aH aω
    exact ⟨e X,mem.mpr xc,sub.mpr ax⟩
  · obtain ⟨f,fn,rfl⟩ := no_new_functions_l O Z g dist bg e ev ef ff
    have inc₀ : Cc_increasing_d I f := fun n m X Y nm nx my =>
      sub.mp (inc (e n) (e m) (e X) (e Y) (mem.mpr nm)
        (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZF₀.1 n X f |>.mp nx)
        (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZF₀.1 m Y f |>.mp my))
    obtain_dep ⟨A,ha⟩ := SetTheory.ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
    obtain ⟨Y₀,hy⟩ := KP.exists_union (ZF.modelsKP Z) A
    have un₀ : Cc_union_d I f Y₀ := fun x =>
      (hy x).trans ⟨fun ⟨W,wa,xw⟩ => let ⟨n,nw⟩ := (ha W).mp wa; ⟨n,W,nw,xw⟩,
        fun ⟨n,W,nw,xw⟩ => ⟨W,(ha W).mpr ⟨n,nw⟩,xw⟩⟩
    have eq : Y = e Y₀ := ZF₀.1.eq_of_same_members _ _ fun x => by
      constructor
      · intro xy
        obtain_dep ⟨n,W,nw,xw⟩ := (un x).mp xy
        obtain_dep ⟨a,A,an,rfl,rfl⟩ := (image_entries_l e ef fn.1.1 n W).mp nw
        obtain ⟨y,ya,rfl⟩ := (ef A x).mp xw
        exact mem.mpr ((un₀ y).mpr ⟨a,A,an,ya⟩)
      · intro xy
        obtain ⟨y,yy,rfl⟩ := (ef Y₀ x).mp xy
        obtain_dep ⟨n,W,nw,yw⟩ := (un₀ y).mp yy
        exact (un (e y)).mpr ⟨e n,e W,
          (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZF₀.1 n W f).mp nw,mem.mpr yw⟩
    exact eq.symm ▸ (mem.mpr (club.closed f Y₀ fn inc₀ un₀))

/-- 外层选壳俱乐部同时确保交壳承接目标内部公式、包含指定行名，
    并对旧壳中每个对象保留其 Woodin 逐点像。 -/
theorem co_woodin_shell_selection_club_l {ω δ L A R B V N S F i δ' H H' K D τ : M.Domain}
    (CM : M.Models ZFC) (hw : M.IsOmega ω) (tr : M.TransitiveSet A)
    (strong : Wd_closed_strength_d (ZFC.models_zf_l CM) ω δ L A R B V N S F i δ')
    (image : Rd_entry_d H H' i) (HK : M.MemberSubset H' K) (τH : M.mem τ H')
    (d : Cc_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω H' D) :
    ∃ C, Cc_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω K C ∧
      ∀ X, M.mem X C → ∃ Y, M.mem Y D ∧ Co_shell_intersect_d X H' Y ∧ M.mem τ Y ∧
        ∀ x, M.mem x X → M.mem x H → ∃ y, M.mem y Y ∧ Rd_entry_d x y i := by
  let Z := ZFC.models_zf_l CM
  let P := ZF.modelsKP Z
  let I := kp_pair_l P
  obtain_dep ⟨_,_,src,dst,map,_,_⟩ := strong.models
  have hA := map.1.1.input_mem_of_pairMember image
  obtain_dep ⟨C₀,c₀,read₀⟩ := co_shell_club_pull_l CM hw HK d
  obtain_dep ⟨u,hu⟩ := KP.exists_empty P
  obtain_dep ⟨T,hT⟩ := KP.exists_insert P u τ
  have tK : M.MemberSubset T K := fun x hx =>
    ((hT x).mp hx).elim (fun h => (hu x h).elim) (fun e => e.symm ▸ HK τ τH)
  have uω : M.CardinalLessOrEqual I u ω :=
    ZF.exists_inclusionInjection Z I (fun x hx => (hu x hx).elim)
  obtain_dep ⟨C₁,c₁,r₁⟩ := cc_club_above_l I Z hw c₀ tK (ZF.countable_insert_l I Z hw uω hT)
  let ρ : Env M 1 := ⟨fun _ => i,fun _ => i⟩
  let φ : UnarySchema 3 := {code := closedₛ rd_entry0_m (.bound 2) .newest (.bound 3)}
  have read x y : φ.denote ((ρ.push x).push x) y ↔ Rd_entry_d x y i :=
    readₛ rd_entry0_sat_l Z.1 _ (.bound 2) .newest (.bound 3)
  obtain_dep ⟨C,c,r⟩ := ZFC.bw_club_l I CM hw c₁ φ ρ
  refine ⟨C,c,fun X XC => ?_⟩
  obtain ⟨x₀,seed⟩ := (r₁ X).mp (r X XC).1
  obtain_dep ⟨Y,yD,readY⟩ := ((read₀ X).mp x₀).2.2
  refine ⟨Y,yD,readY,(readY τ).mpr ⟨seed τ ((hT τ).mpr (.inr rfl)),τH⟩,?_⟩
  intro x xX xH
  have yH {y} (h : Rd_entry_d x y i) : M.mem y H' :=
    (map.member_l I Z hw src dst h image).mp xH
  obtain_dep ⟨y,_,xy⟩ := map.1.1.2.2 x (tr H hA x xH)
  obtain_dep ⟨z,zX,xz⟩ := (r X XC).2 x x xX xX ⟨y,HK y (yH xy),(read x y).mpr xy⟩
  have ent := (read x z).mp xz
  exact ⟨z,(readY z).mpr ⟨zX,yH ent⟩,ent⟩

end YesMetaZFC.SetTheory.Pmax
