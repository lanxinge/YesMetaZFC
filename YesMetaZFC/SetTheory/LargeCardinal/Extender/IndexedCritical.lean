import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure

/-! # 连续统闭性给实际活动边的临界点下界 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两侧的隶属结构传递，且自然数逐点固定，故任意源内自然数子集逐点固定。 -/
theorem ec_subset_omega_fixed_l {ω c d X R Y S j b : M.Domain}
    (hw : M.IsOmega ω) (hx : M.TransitiveSet X) (hy : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (wx : M.mem ω X) (bx : M.mem b X) (sub : M.MemberSubset b ω) : Rd_entry_d b b j := by
  obtain_dep ⟨b',_,bb⟩ := map.1.1.2.2 b bx
  have wb := map.omega_l I Z hw hx hy mx my wx
  have b'w := (map.subset_l Z hw hx hy mx my bb wb).mp sub
  have fixed := map.natural_l Z hw hx hy mx my wx
  have eq := Z.1.eq_of_same_members b' b (fun n => ⟨
    fun h => (Smap_d.member_l I Z hw mx my map (fixed n (b'w n h)) bb).mpr h,
    fun h => (Smap_d.member_l I Z hw mx my map (fixed n (sub n h)) bb).mp h⟩)
  exact eq ▸ bb

theorem Ec_closed_d.real_l {ω τ κ K c X R P b : M.Domain}
    (closed : Ec_closed_d τ X) (source : Ep_source_d I ω κ K X R)
    (mx : Smem_d I c X R) (power : M.IsPowerSetOf P ω)
    (size : M.CardinalLessOrEqual I P τ) (sub : M.MemberSubset b ω) : M.mem b X := by
  obtain_dep ⟨a,ai⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨e,ei⟩ := ZF.exists_inclusionInjection Z I (fun n hn =>
    (power n).mpr ((source.omega.isOrdinal (ZF.modelsKP Z)).transitive.memberSubset hn))
  obtain_dep ⟨h,hi⟩ := ZF.exists_compositionInjection Z I ai ei
  obtain_dep ⟨g,gi⟩ := size
  exact closed.small_set_l Z source.omega source.omega_mem source.transitive mx source.theory
    (ZF.exists_compositionInjection Z I hi gi) (fun n hn => source.transitive ω source.omega_mem n (sub n hn))

private theorem ec_real_family_image_l {ω c d X R Y S j D D' : M.Domain}
    (hw : M.IsOmega ω) (hx : M.TransitiveSet X) (hy : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (wx : M.mem ω X) (im : Rd_entry_d D D' j)
    (sub : ∀ b, M.mem b D → M.MemberSubset b ω) :
    ∀ b, M.mem b D' → M.MemberSubset b ω := by
  let φ : Formula 1 2 := Formula.forallMem (.bound 0) (Formula.subset .newest (.bound 2))
  let ξ : Env M 2 := ⟨Fin.cases D (fun _ => ω),fun _ => D⟩
  let η : Env M 2 := ⟨Fin.cases D' (fun _ => ω),fun _ => D'⟩
  have sat (ε : Env M 2) : Formula.satisfies ε φ ↔
      ∀ b, M.mem b (ε.bound 0) → M.MemberSubset b (ε.bound 1) := by
    simp only [schema_read, φ,Formula.satisfies_forallMem_iff,Formula.satisfies_subset_iff]
    rfl
  have w := map.omega_l I Z hw hx hy mx my wx
  exact (sat η).mp ((smap_delta_l I Z hw hx hy mx my map φ (by decide) (.forallMem _ (.atom ..))
    ξ η (Fin.cases im (fun _ => w))).mp ((sat ξ).mpr sub))

/-- 定义域可能是一整个实数集；每一个实数已在施加源中，故原嵌入固定整套指标。 -/
theorem ec_real_family_fixed_l {ω τ κ K c X R d Y S j P D : M.Domain}
    (source : Ep_source_d I ω κ K X R) (closed : Ec_closed_d τ X)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (hy : M.TransitiveSet Y)
    (map : Smap_d I ω c d X Y j) (power : M.IsPowerSetOf P ω)
    (size : M.CardinalLessOrEqual I P τ) (hD : M.mem D X)
    (sub : ∀ b, M.mem b D → M.MemberSubset b ω) : Rd_entry_d D D j := by
  obtain_dep ⟨D',_,im⟩ := map.1.1.2.2 D hD
  have hw := source.omega
  have hx := source.transitive
  have wX := source.omega_mem
  have sub' := ec_real_family_image_l Z hw hx hy mx my map wX im sub
  have fix {b} (s : M.MemberSubset b ω) := ec_subset_omega_fixed_l Z hw hx hy mx my map wX
    (closed.real_l Z source mx power size s) s
  have e := Z.1.eq_of_same_members D' D (fun b =>
    ⟨fun h => (Smap_d.member_l I Z hw mx my map (fix (sub' b h)) im).mpr h,
      fun h => (Smap_d.member_l I Z hw mx my map (fix (sub b h)) im).mp h⟩)
  exact e ▸ im

/-- 如果临界点的基数至多为连续统，源闭性会把一个从全部实数到临界点的满射放入源。
    目标在旧临界点的原像仍为旧实数，原来对应的序数却逐点固定，因而矛盾。 -/
theorem ec_critical_size_l (CM : M.Models ZFC) {ω τ κ k K c d X R Y S j P : M.Domain}
    (source : Ep_source_d I ω κ K X R)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S)
    (hy : M.TransitiveSet Y) (map : Smap_d I ω c d X Y j)
    (crit : Wd_crit_d I X j κ k) (wκ : M.mem ω κ)
    (closed : Ec_closed_d τ X) (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P) :
    ¬ M.CardinalLessOrEqual I κ τ := by
  let hKP := ZF.modelsKP Z
  have hw := source.omega
  have tr := source.transitive
  have wx := source.omega_mem
  rintro ⟨t,ti⟩
  obtain_dep ⟨u,ui⟩ := card.2
  obtain_dep ⟨v,vi⟩ := ZF.exists_compositionInjection Z I ti ui.1
  obtain_dep ⟨f,ff,onto⟩ := ZF.injection_retract_l I Z vi (fun _ h => h) wκ
  obtain_dep ⟨g,gi⟩ := card.2.symm Z I
  have size : M.CardinalLessOrEqual I P τ := ⟨g,gi.1⟩
  have reals b (hb : M.mem b P) : M.mem b X :=
    closed.real_l Z source mx power size ((power b).mp hb)
  have pX := closed.small_set_l Z hw wx tr mx source.theory size reals
  have fx := closed.small_graph_l Z CM hw wx tr mx source.theory
    (source.algebra_l hKP).pair size (fn0_of_function_l hKP ff) reals
    (fun b a ba => tr κ crit.source a (ff.output_mem_of_pairMember ba))
  obtain_dep ⟨P',_,pp⟩ := map.1.1.2.2 P pX
  obtain_dep ⟨f',_,im⟩ := map.1.1.2.2 f fx
  have all := map.function_l Z hw tr hy mx my pp crit.image im
  have ff' := fn0_function_l hKP (all.mp (fn0_of_function_l hKP ff))
  have κk : M.mem κ k := by
    have incl := map.ordinal_le_l Z hw tr hy mx my crit.image crit.ordinal
    exact Structure.IsOrdinal.mem_of_properSubset Z.1 crit.ordinal crit.ordinal_image
      ⟨incl,fun h => crit.moved (Z.1.eq_of_same_members κ k h)⟩ (KP.difference_exists_d hKP κ k)
  let φ : Formula 1 3 := Formula.forallMem (.bound 1)
    (Formula.existsMem (.bound 3) (rd_entry0_m .newest (.bound 1) (.bound 2)))
  let ξ : Env M 3 := ⟨Fin.cases f (Fin.cases κ (fun _ => P)),fun _ => f⟩
  let η : Env M 3 := ⟨Fin.cases f' (Fin.cases k (fun _ => P')),fun _ => f'⟩
  have sat (ε : Env M 3) : Formula.satisfies ε φ ↔
      ∀ a, M.mem a (ε.bound 1) → ∃ b, M.mem b (ε.bound 2) ∧ Rd_entry_d b a (ε.bound 0) := by
    simp only [schema_read, φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have surj := (sat η).mp ((smap_delta_l I Z hw tr hy mx my map φ (by decide)
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) ξ η
    (Fin.cases im (Fin.cases crit.image (fun _ => pp)))).mp
    ((sat ξ).mpr (fun a ha => by
      obtain_dep ⟨b,hb,ab⟩ := vi.1.2.2 a ha
      exact ⟨b,hb,onto a b ab⟩)))
  obtain_dep ⟨b,bP,bκ⟩ := surj κ κk
  have bp : M.mem b P := (power b).mpr
    (ec_real_family_image_l Z hw tr hy mx my map wx pp (fun q hq => (power q).mp hq) b bP)
  have bj := ec_subset_omega_fixed_l Z hw tr hy mx my map wx (reals b bp) ((power b).mp bp)
  obtain_dep ⟨a,ha,ba⟩ := ff.2.2 b bp
  have aj := crit.fixed a ha
  have ba' := (map.entry_l Z hw tr hy mx my bj aj im).mp ba
  exact KP.mem_irrefl_d hKP κ (ff'.1.2 b a κ ba' bκ ▸ ha)

/-- 连续统长度的真实后继闭性由前驱的闭性自行提供临界点预算。 -/
theorem It_ultra_d.continuum_closed_l (CM : M.Models ZFC)
    {ω τ κ K X R K' Y R' L F c d N S j P : M.Domain}
    (source : Ep_source_d I ω κ K X R) (owner : Ep_source_d I ω κ K' Y R')
    (agree : Ea_agree_d ω κ X Y) (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P)
    (closed : Ec_closed_d τ X) (owner_closed : Ec_closed_d τ Y)
    (branches : Sc_branch_d ω Y) (hierarchy : Sc_hierarchy_d X) (xp : Sc_power_d X)
    (op : Sc_power_d Y) (oc : Sc_cover_d Y)
    (regular : Sc_regular_d Y L) (sizes : Sc_rank_size_d I Y L) (hL : M.IsLimitOrdinal L)
    (loc : It_local_d I ω Y R' κ L F) (strength : Ex_strength_d I ω κ L Y F)
    (hm : Smem_d I c X R) (hn : Smem_d I d N S) (ultra : It_ultra_d I ω κ L F c d j) :
    Ec_closed_d τ N ∧ ∀ x, M.IsOrdinal x → M.CardinalLessOrEqual I x τ → Rd_entry_d x x j := by
  obtain_dep ⟨Q,hQ,subsets⟩ := op K' owner.finite.mem_l
  have reverse : Ea_agree_d ω κ Y X := fun n D A hn hd sub => (agree n D A hn hd sub).symm
  have family := (loc.measures_l Z owner.omega (owner.read_source_l Z) owner.code owner.theory
    (sf_finite_power_l Z owner.omega owner.transitive owner.code owner.theory
      (owner.finite_l (ZF.modelsKP Z)) hQ subsets)).transfer_l reverse
  have ⟨_,_,_,_,pre⟩ := (it_local_mem_l I owner.code).mp loc
  simp only [ex_short_m,ex_pre_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at pre
  have hN := ultra.transitive_l Z hn.1
  have hj := ultra.elementary_l Z hm.1 hn.1
  obtain_dep ⟨k,_,κk⟩ := hj.1.1.2.2 κ source.cardinal_mem
  have crit := ultra.critical_l Z source family owner agree loc pre.1.2.2.2.2.1 hm hn κk
  have large := ec_critical_size_l Z CM source hm hn hN hj crit pre.1.2.2.1 closed power card
  have lower x (ox : M.IsOrdinal x) (small : M.CardinalLessOrEqual I x τ) : M.mem x κ := by
    let kp := ZF.modelsKP Z
    rcases ox.trichotomy Z.1 crit.ordinal (KP.difference_exists_d kp) (KP.intersection_exists_d kp x κ) with eq | lt | gt
    · exact (large (Z.1.eq_of_same_members x κ eq ▸ small)).elim
    · exact lt
    · obtain_dep ⟨f,ff⟩ := small
      obtain_dep ⟨g,gg⟩ := ZF.exists_inclusionInjection Z I (ox.transitive.memberSubset gt)
      exact (large (ZF.exists_compositionInjection Z I gg ff)).elim
  obtain_dep ⟨f,ff⟩ := ZF.exists_identityBijection Z I τ
  have τκ := lower τ card.1.1 ⟨f,ff.1⟩
  exact ⟨ultra.indexed_closed_l Z CM source owner agree τκ closed owner_closed branches hierarchy xp
    op oc regular sizes hL loc strength hm hn, fun x ox small => crit.fixed x (lower x ox small)⟩

/-- 小基数序数进入闭源。若有遗漏，最小遗漏的全部前驱已在源中，
    对该实际前驱集应用闭性即得矛盾。 -/
theorem Ec_closed_d.small_ordinal_mem_l {ω τ κ K c X R a : M.Domain}
    (closed : Ec_closed_d τ X) (source : Ep_source_d I ω κ K X R) (model : Smem_d I c X R)
    (oa : M.IsOrdinal a) (size : M.CardinalLessOrEqual I a τ) : M.mem a X := by
  classical
  let kp := ZF.modelsKP Z
  apply Classical.byContradiction
  intro missing
  obtain_dep ⟨b,ob,su⟩ := KP.ordinal_successor_l kp oa
  let ρ : Env M 1 := ⟨fun _ => X,fun _ => X⟩
  let φ : UnarySchema 1 := {code := closedₛ .neg (.mem .newest (.bound 1))}
  obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d Z φ ρ b
  have read x : M.mem x C ↔ M.mem x b ∧ ¬ M.mem x X := by
    apply (sep x).trans
    simp only [schema_read, φ,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨x,xC,min⟩ := ob.wellOrder.least C (fun x hx => ((read x).mp hx).1)
    ⟨a,(read a).mpr ⟨su.predecessor_mem,missing⟩⟩
  obtain_dep ⟨xb,nx⟩ := (read x).mp xC
  have ox := ob.mem xb
  have sub : M.MemberSubset x a := ((su x).mp xb).elim oa.transitive.memberSubset (fun eq y hy => (eq y).mp hy)
  have low y (yx : M.mem y x) : M.mem y X := by
    apply Classical.byContradiction
    intro ny
    have yb := ob.transitive x xb y yx
    have yC := (read y).mpr ⟨yb,ny⟩
    exact (min y yC).elim (fun eq => ox.wellOrder.linear.irrefl y yx ((eq y).mp yx))
      (fun xy => KP.mem_irrefl_d kp x (ox.transitive y yx x xy))
  obtain_dep ⟨e,ee⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨f,ff⟩ := size
  exact nx (closed.small_set_l Z source.omega source.omega_mem source.transitive model source.theory
    (ZF.exists_compositionInjection Z I ee ff) low)

end YesMetaZFC.SetTheory.LargeCardinal
