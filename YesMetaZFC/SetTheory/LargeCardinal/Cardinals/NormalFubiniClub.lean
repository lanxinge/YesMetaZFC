import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalFubini
import YesMetaZFC.SetTheory.Ideal.ClubFilterIntersection
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # 闭无界滤子的有限幂

固定前缀的上界后，只须对少于 κ 个截面取交。再沿上界作对角交，
就能用同一个闭无界集控制所有递增列的末坐标。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k

variable (Z₀ : M.Models ZF) in
private set_predicate Nm_club_column_d / nm_club_column_m (κ n R B γ C) in M using Z₀, Z₀.1 :=
  ⟪Oc_club_d(κ,C) ∧ ∃ δ ∈ κ, γ ∈ δ ∧ ∀ s ∈ B, esp_fn(n,δ,s) →
    ∀ a ∈ C, ∃ t ∈ R, Nm_append_d(n,s,a,t)⟫

/-- 同时满足所有值小于 δ 的 n 元前缀的截面要求。 -/
private theorem nm_club_column_l {ω κ F n R B γ : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (club : Oc_club_filter_d κ F) (hn : M.mem n ω) (hγ : M.mem γ κ)
    (rows : ∀ s, M.mem s B → Nm_section_d z κ n R F s) :
    ∃ C, M.mem C F ∧ Nm_club_column_d z κ n R B γ C := by
  obtain_dep ⟨δ, dκ, gd⟩ := reg.isLimitOrdinal.2.2 γ hγ
  let ρ : Env M 2 := ⟨Fin.cases n (fun _ => δ), fun _ => n⟩
  let φ : UnarySchema 2 := ⟨closedₛ fn0_m (.bound 1) (.bound 2) .newest⟩
  obtain_dep ⟨T, sep⟩ := ZF.separation_exists_d z φ ρ B
  have row s : M.mem s T ↔ M.mem s B ∧ Fn0_d n δ s :=
    (sep s).trans (and_congr_right fun _ => readₛ fn0_sat_l z.1 ..)
  obtain_dep ⟨W, space⟩ := ZF.fseq_space_exists_l I z hw δ
  obtain_dep ⟨μ, μκ, inf, dμ, _⟩ := ZF.common_cardinal_l I z reg.isCardinal.1 wκ dκ dκ
  obtain_dep ⟨g, hg⟩ := ZF.fseq_bound_l I z hw inf dμ space
  have sub : M.MemberSubset T W := fun s hs =>
    (space s).mpr ⟨n, hn, fn0_function_l k ((row s).mp hs).2⟩
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection z I sub
  let η : Env M 3 := ⟨fun i => [κ,n,R].get i, fun _ => κ⟩
  let ψ : BinarySchema 3 := ⟨closedₛ nm_fiber_m (.bound 2) (.bound 3) (.bound 1) (.bound 4) .newest⟩
  have sat s D : ψ.denote η s D ↔ Nm_fiber_d z κ n s R D := readₛ nm_fiber_sat_l z ..
  obtain_dep ⟨P, fp, fibers⟩ := ZFC.uniformize_formula_l I Z ψ η (X := T) (Y := F) (by
    intro s hs
    obtain_dep ⟨D, df, fiber⟩ := rows s ((row s).mp hs).1
    exact ⟨D, df, (sat s D).mpr fiber⟩)
  obtain_dep ⟨C, hC, meet⟩ := oc_filter_indexed_inter_l Z hw wκ reg μκ
    (ZF.exists_compositionInjection z I hf hg) club (fn0_of_function_l k fp)
  refine ⟨C, (club C).mpr ⟨hC.1.1, C, hC, fun _ h => h⟩, hC, δ, dκ, gd, ?_⟩
  intro s sb fs a ac
  obtain_dep ⟨D, _, sd⟩ := fp.2.2 s ((row s).mpr ⟨sb, fs⟩)
  obtain_dep ⟨_, t, app, tr⟩ := ((sat s D).mp (fibers s D sd) a).mp (meet s D sd a ac)
  exact ⟨t, tr, app⟩

/-- 非空前缀以末值为界，空前缀可任取界。 -/
private theorem nm_prefix_bound_l (K : M.Models KP) {ω n H s o : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (fs : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l K) s n) :
    ∃ b, (b = o ∨ ∃ i, Rd_entry_d i b s) ∧ ∀ δ, M.IsOrdinal δ → M.mem b δ → Fn0_d n δ s := by
  rcases omega_cases_l K hw hn with empty | ⟨j, _, succ⟩
  · exact ⟨o, .inl rfl, fun _ _ _ => fs.retarget_l fun i _ ix => (empty i (fs.bound_l ix).1).elim⟩
  obtain_dep ⟨b, _, jb⟩ := fs.2.1 j succ.predecessor_mem
  refine ⟨b, .inr ⟨j, jb⟩, fun δ od bd => fs.retarget_l fun i x ix => ?_⟩
  have hi := (fs.bound_l ix).1
  rcases (succ i).mp hi with ij | eq
  · balance [od.transitive, inc.2, succ.predecessor_mem]
  · have e := K.1.eq_of_same_members i j eq
    subst i
    exact ((fn0_function_l K fs).1.2 j x b ix jb).symm ▸ bd

/-- 对任意内部有限元数，在 club 上齐次等价于末坐标的 club 截面在 club 上齐次。 -/
theorem nm_club_fubini_l {ω κ F n m R B : M.Domain} (hw : M.IsOmega ω)
    (wκ : M.mem ω κ) (reg : M.IsRegularCardinal I κ) (club : Oc_club_filter_d κ F)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n)
    (sections : ∀ s, M.mem s B ↔ Fn0_d n κ s ∧ Nm_section_d z κ n R F s) :
    Nm_large_d z m R F ↔ Nm_large_d z n B F := by
  have on := hw.members_areOrdinals k n hn
  have oκ := reg.isCardinal.1
  obtain_dep ⟨o, _, ow⟩ := hw.1.1
  have ok := oκ.transitive ω wκ o ow
  have large {C} (hC : Oc_club_d κ C) := (club C).mpr ⟨hC.1.1, C, hC, fun _ h => h⟩
  constructor
  · rintro ⟨H, hf, pos⟩
    obtain_dep ⟨_, J, hJ, jh⟩ := (club H).mp hf
    refine ⟨J, large hJ, fun s fs inc => (sections s).mpr
      ⟨fs.mono_target_l hJ.1.1, ?_⟩⟩
    obtain_dep ⟨b, hb, bound⟩ := nm_prefix_bound_l k (o := o) hw hn fs inc
    have bk := hb.elim (fun e => e.symm ▸ ok) (fun ⟨_, ib⟩ => hJ.1.1 b (fs.bound_l ib).2)
    obtain_dep ⟨L, hL, tail⟩ := oc_tail_club_l k reg.isLimitOrdinal bk
    obtain_dep ⟨C, hC, meet⟩ := oc_inter_club_l I z hw wκ reg hJ hL
    obtain_dep ⟨D, fiber⟩ := nm_fiber_exists_l z (κ := κ) (n := n) (s := s) (R := R)
    refine ⟨D, (club D).mpr ⟨fun a ha => ((fiber a).mp ha).1, C, hC, ?_⟩, fiber⟩
    intro a ac
    obtain ⟨aj, al⟩ := (meet a).mp ac
    obtain ⟨ak, ba⟩ := (tail a).mp al
    have fa := bound a (oκ.mem ak) ba
    obtain_dep ⟨t, app, ft, it⟩ := nm_append_l z on hm fs inc aj (oκ.mem ak)
      (fun _ _ ix => (fa.bound_l ix).2)
    exact (fiber a).mpr ⟨ak, t, app, pos t (ft.mono_target_l jh) it⟩
  · rintro ⟨H, hf, pos⟩
    obtain_dep ⟨_, J, hJ, jh⟩ := (club H).mp hf
    let ρ : Env M 4 := ⟨fun i => [κ,n,R,B].get i, fun _ => κ⟩
    let φ : BinarySchema 4 := ⟨closedₛ nm_club_column_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 1) .newest⟩
    have sat γ C : φ.denote ρ γ C ↔ Nm_club_column_d z κ n R B γ C :=
      readₛ nm_club_column_sat_l z ..
    obtain_dep ⟨P, fp, cols⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := κ) (Y := F) (by
      intro γ gκ
      obtain_dep ⟨C, cf, col⟩ := nm_club_column_l Z hw wκ reg club hn gκ
        (fun s hs => ((sections s).mp hs).2)
      exact ⟨C, cf, (sat γ C).mpr col⟩)
    obtain_dep ⟨D, hD, diag⟩ := oc_diagonal_club_l I z hw wκ reg (fn0_of_function_l k fp)
      (fun γ C gc => ((sat γ C).mp (cols γ C gc)).1)
    obtain_dep ⟨L, hL, tail⟩ := oc_tail_club_l k reg.isLimitOrdinal ok
    obtain_dep ⟨E, hE, cut⟩ := oc_inter_club_l I z hw wκ reg hD hL
    obtain_dep ⟨A, hA, meet⟩ := oc_inter_club_l I z hw wκ reg hJ hE
    refine ⟨A, large hA, fun t ft it => ?_⟩
    obtain_dep ⟨s, a, fs, inc, ha, above, app⟩ := nm_append_read_l z on hm ft it
    have sb := pos s (fs.mono_target_l (fun x hx => jh x ((meet x).mp hx).1)) inc
    obtain ⟨ad, al⟩ := (cut a).mp ((meet a).mp ha).2
    obtain ⟨ak, oa⟩ := (tail a).mp al
    obtain_dep ⟨γ, hγ, bound⟩ := nm_prefix_bound_l k (o := o) hw hn fs inc
    have ga := hγ.elim (fun e => e.symm ▸ oa) (fun ⟨i, ig⟩ => above i γ ig)
    obtain_dep ⟨C, _, gc⟩ := fp.2.2 γ (oκ.transitive a ak γ ga)
    obtain_dep ⟨_, δ, dk, gd, col⟩ := (sat γ C).mp (cols γ C gc)
    obtain_dep ⟨u, ur, au⟩ := col s sb (bound δ (oκ.mem dk) gd) a (((diag a).mp ad).2 γ C ga gc)
    exact (app.unique_l z au).symm ▸ ur

end YesMetaZFC.SetTheory.LargeCardinal
