import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Ord.Arithmetic.FixedPoint

/-! # 可定义正规序数函数的共同不动点

复合的连续性由实际像集的并给出。在两函数的复合前加上左平移，可把
从零开始的迭代用于任意给定下界。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Definitional
universe u
variable {M : Structure.{u}}

namespace Definitional.Project.BinarySchema

noncomputable def ordinalCompose {n} (outer inner : BinarySchema n) : BinarySchema n where
  code := closedₛ .existsE (.conj
    (Formula.related inner (TermVector.boundParameters n 3) (.bound 2) .newest)
    (Formula.related outer (TermVector.boundParameters n 3) .newest (.bound 1)))

theorem ordinalCompose_read_l {n} (f g : BinarySchema n) (ρ : Env M n) (x z : M.Domain) :
    (f.ordinalCompose g).denote ρ x z ↔ ∃ y, g.denote ρ x y ∧ f.denote ρ y z := by
  simp only [schema_read, ordinalCompose, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_related_iff, TermVector.evalEnv_boundParameters_three, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_zero_push, Definitional.Term.eval_newest]

end Definitional.Project.BinarySchema

namespace ZF

/-- 两个可定义正规序数函数的复合仍正规。 -/
theorem normal_comp_l (Z : M.Models ZF) {n} (ρ : Env M n) (f g : BinarySchema n)
    (hf : M.IsNormalOrdinalFunction (f.denote ρ)) (hg : M.IsNormalOrdinalFunction (g.denote ρ)) :
    M.IsNormalOrdinalFunction ((f.ordinalCompose g).denote ρ) := by
  have read x z := f.ordinalCompose_read_l g ρ x z
  have total x (ox : M.IsOrdinal x) : ∃ z, (f.ordinalCompose g).denote ρ x z ∧
      ∀ w, (f.ordinalCompose g).denote ρ x w → w = z := by
    obtain_dep ⟨y, gy, gu⟩ := hg.1.1 x ox
    obtain_dep ⟨z, fz, fu⟩ := hf.1.1 y (hg.1.2 x y ox gy)
    refine ⟨z, (read x z).mpr ⟨y, gy, fz⟩, fun w hw => ?_⟩
    obtain_dep ⟨v, gv, fw⟩ := (read x w).mp hw
    exact fu w (gu v gv ▸ fw)
  refine ⟨⟨total, ?_⟩, ?_, ?_⟩
  · intro x z ox xz
    obtain_dep ⟨y, gy, fz⟩ := (read x z).mp xz
    exact hf.1.2 y z (hg.1.2 x y ox gy) fz
  · intro i j oi oj ij x z ix jz
    obtain_dep ⟨a, ga, fx⟩ := (read i x).mp ix
    obtain_dep ⟨b, gb, fz⟩ := (read j z).mp jz
    exact hf.2.1 a b (hg.1.2 i a oi ga) (hg.1.2 j b oj gb)
      (hg.2.1 i j oi oj ij a b ga gb) x z fx fz
  · intro δ z h
    have ⟨lim, dz⟩ := h
    obtain_dep ⟨y, gy, fz⟩ := (read δ z).mp dz
    obtain_dep ⟨C, hc⟩ := exists_functionalImageOn Z (f.ordinalCompose g) ρ δ
      (fun i hi => (total i (lim.1.mem hi)).imp fun _ h => h.1)
      (fun i hi a b ha hb => by
        obtain_dep ⟨_, _, eq⟩ := total i (lim.1.mem hi)
        exact (eq a ha).trans (eq b hb).symm)
    obtain_dep ⟨B, un⟩ := KP.exists_union (ZF.modelsKP Z) C
    have range a : M.mem a C ↔ ∃ i, M.mem i δ ∧ ∃ t, g.denote ρ i t ∧ f.denote ρ t a :=
      (hc a).trans (exists_congr fun i => and_congr_right fun _ => read i a)
    have eq := Structure.IsNormalOrdinalFunction.compose_limit_union_eq Z.1 hf hg lim gy fz range un
    exact ⟨C, hc, eq ▸ un⟩

/-- 两个可定义正规序数函数在任意给定序数之上都有共同的非零极限不动点。 -/
theorem normal_common_fixed_above_l (Z : M.Models ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (I : 𝒞.Interpretation M)
    {n} (ρ : Env M n) (f g : BinarySchema n)
    (hf : M.IsNormalOrdinalFunction (f.denote ρ)) (hg : M.IsNormalOrdinalFunction (g.denote ρ))
    {a : M.Domain} (oa : M.IsOrdinal a) :
    ∃ δ, M.mem a δ ∧ M.IsLimitOrdinal δ ∧ f.denote ρ δ δ ∧ g.denote ρ δ δ := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨b, bs⟩ := KP.exists_successor k a
  have ob := KP.successor_isOrdinal k oa bs
  let η := ρ.push b
  let lift (p : BinarySchema n) : BinarySchema (n+1) :=
    ⟨closedₛ Formula.related p (TermVector.boundParameters n 3) (.bound 1) .newest⟩
  have same (p : BinarySchema n) : (lift p).denote η = p.denote ρ := by
    funext x y
    apply propext
    simp only [lift, η, schema_read, Formula.satisfies_related_iff, TermVector.evalEnv_boundParameters_three,
      Term.eval_bound_one_push, Term.eval_bound_zero_push, Definitional.Term.eval_newest]
  let f' := lift f
  let g' := lift g
  let s : BinarySchema (n+1) := ⟨closedₛ Formula.isOrdinalAddition 𝒞 .newest (.bound 2) (.bound 1)⟩
  have read_s x y : s.denote η x y ↔ M.IsOrdinalAddition I y b x := by
    simp only [s, η, schema_read, Formula.satisfies_isOrdinalAddition_iff I Z.1,
      Term.eval_bound_two_push, Term.eval_bound_one_push, Term.eval_bound_zero_push, Definitional.Term.eval_newest]
  have ns : M.IsNormalOrdinalFunction (s.denote η) := by
    have e : s.denote η = fun x y => M.IsOrdinalAddition I y b x :=
      funext fun x => funext fun y => propext (read_s x y)
    rw [e]
    exact ordinalAddition_isNormalOrdinalFunction Z I ob
  have nf : M.IsNormalOrdinalFunction (f'.denote η) := same f ▸ hf
  have ng : M.IsNormalOrdinalFunction (g'.denote η) := same g ▸ hg
  let H := f'.ordinalCompose (g'.ordinalCompose s)
  have nh := normal_comp_l Z η f' (g'.ordinalCompose s) nf (normal_comp_l Z η g' s ng ns)
  have read x z : H.denote η x z ↔ ∃ u v, s.denote η x u ∧ g'.denote η u v ∧ f'.denote η v z := by
    rw [BinarySchema.ordinalCompose_read_l]
    exact ⟨fun ⟨v, gs, vf⟩ => ((g'.ordinalCompose_read_l s η x v).mp gs).elim fun u hu => ⟨u, v, hu.1, hu.2, vf⟩,
      fun ⟨u, v, su, gv, fv⟩ => ⟨v, (g'.ordinalCompose_read_l s η x v).mpr ⟨u, su, gv⟩, fv⟩⟩
  have sub {x y : M.Domain} (oy : M.IsOrdinal y) (le : x = y ∨ M.mem x y) : M.MemberSubset x y :=
    le.elim (fun e _ h => e ▸ h) (oy.transitive x)
  have above x z (ox : M.IsOrdinal x) (xz : H.denote η x z) : M.mem a z := by
    obtain_dep ⟨u, v, su, gv, fv⟩ := (read x z).mp xz
    have ou := ns.1.2 x u ox su
    have ov := ng.1.2 u v ou gv
    have oz := nf.1.2 v z ov fv
    exact sub oz (normalValuesDominateInputs Z η f' nf v ov z fv) a
      (sub ov (normalValuesDominateInputs Z η g' ng u ou v gv) a
        (ordinalAddition_left_member_mem_value Z I ob ox bs.predecessor_mem ((read_s x u).mp su)))
  obtain_dep ⟨ω, hw⟩ := exists_omega Z
  have start x (zero : ∀ y, ¬ M.mem y x) z (xz : H.denote η x z) : M.mem x z := by
    have ox := Structure.IsOrdinal.of_no_members zero
    exact (nh.1.2 x z ox xz).empty_mem_of_nonempty k ⟨a, above x z ox xz⟩ zero
  obtain_dep ⟨δ, _, lim, hh⟩ := normalFunction_exists_limitFixedPoint Z I η H nh hw start
  obtain_dep ⟨u, v, su, gv, fv⟩ := (read δ δ).mp hh
  have ou := ns.1.2 δ u lim.1 su
  have ov := ng.1.2 u v ou gv
  have du := sub ou (normalValuesDominateInputs Z η s ns δ lim.1 u su)
  have uv := sub ov (normalValuesDominateInputs Z η g' ng u ou v gv)
  have vd := sub lim.1 (normalValuesDominateInputs Z η f' nf v ov δ fv)
  have eu := Z.1.eq_of_same_members u δ fun x => ⟨fun h => vd x (uv x h), du x⟩
  have ev := Z.1.eq_of_same_members v δ fun x => ⟨vd x, fun h => uv x (du x h)⟩
  subst u v
  exact ⟨δ, above δ δ lim.1 hh, lim, same f ▸ fv, same g ▸ gv⟩

/-- 可在任意下界之上选取两个正规函数的不动点，且共同不动点在该点下共尾。 -/
theorem normal_common_fixed_limit_l (Z : M.Models ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (I : 𝒞.Interpretation M)
    {n} (ρ : Env M n) (f g : BinarySchema n)
    (hf : M.IsNormalOrdinalFunction (f.denote ρ)) (hg : M.IsNormalOrdinalFunction (g.denote ρ))
    {a : M.Domain} (oa : M.IsOrdinal a) :
    ∃ δ, M.mem a δ ∧ M.IsLimitOrdinal δ ∧ f.denote ρ δ δ ∧ g.denote ρ δ δ ∧
      ∀ x, M.mem x δ → ∃ y, M.mem y δ ∧ M.mem x y ∧ f.denote ρ y y ∧ g.denote ρ y y := by
  let k := ZF.modelsKP Z
  let η := ρ.push a
  let S : BinarySchema (n+1) := ⟨closedₛ .conj (.mem (.bound 1) .newest) (.conj (.mem (.bound 2) .newest)
    (.conj (Formula.related f (TermVector.boundParameters n 3) .newest .newest)
      (Formula.related g (TermVector.boundParameters n 3) .newest .newest)))⟩
  have spec x y : S.denote η x y ↔ M.mem x y ∧ M.mem a y ∧ f.denote ρ y y ∧ g.denote ρ y y := by
    simp only [S, η, schema_read, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_related_iff, TermVector.evalEnv_boundParameters_three, Term.eval_bound_two_push,
      Term.eval_bound_one_push, Term.eval_bound_zero_push, Definitional.Term.eval_newest]
  let p : BinarySchema (n+1) := ⟨closedₛ .conj (.conj (Formula.isOrdinal .newest)
    (Formula.related S (TermVector.boundParameters (n+1) 2) (.bound 1) .newest))
    (Formula.forallMem .newest (.neg (Formula.related S (TermVector.boundParameters (n+1) 3) (.bound 2) .newest)))⟩
  have read x y : p.denote η x y ↔ (M.IsOrdinal y ∧ S.denote η x y) ∧
      ∀ z, M.mem z y → ¬ S.denote η x z := by
    simp only [p, schema_read, Formula.satisfies_conj_iff, Formula.satisfies_isOrdinal_iff,
      Formula.satisfies_related_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
      TermVector.evalEnv_boundParameters_two, TermVector.evalEnv_boundParameters_three, Term.eval_bound_two_push,
      Term.eval_bound_one_push, Term.eval_bound_zero_push, Definitional.Term.eval_newest]
  have exists_next x (ox : M.IsOrdinal x) : ∃ y, M.IsOrdinal y ∧ S.denote η x y := by
    rcases KP.ordinal_trichotomy_l k oa ox with rfl | ax | xa
    · obtain_dep ⟨y, ly, lim, fy, gy⟩ := normal_common_fixed_above_l Z I ρ f g hf hg ox
      exact ⟨y, lim.1, (spec _ _).mpr ⟨ly, ly, fy, gy⟩⟩
    · obtain_dep ⟨y, xy, lim, fy, gy⟩ := normal_common_fixed_above_l Z I ρ f g hf hg ox
      exact ⟨y, lim.1, (spec _ _).mpr ⟨xy, lim.1.transitive x xy a ax, fy, gy⟩⟩
    · obtain_dep ⟨y, ay, lim, fy, gy⟩ := normal_common_fixed_above_l Z I ρ f g hf hg oa
      exact ⟨y, lim.1, (spec _ _).mpr ⟨lim.1.transitive a ay x xa, ay, fy, gy⟩⟩
  have hp : M.IsOrdinalClassFunction (p.denote η) := by
    refine ⟨?_, fun x y _ d => ((read x y).mp d).1.1⟩
    intro x ox
    obtain_dep ⟨y, oy, hy⟩ := exists_next x ox
    obtain_dep ⟨b, bs⟩ := KP.exists_successor k y
    let φ : UnarySchema (n+2) := ⟨closedₛ Formula.related S
      (TermVector.boundParameters (n+1) 2) (.bound 1) .newest⟩
    have sat z : φ.denote (η.push x) z ↔ S.denote η x z := by
      simp only [φ, schema_read, Formula.satisfies_related_iff, TermVector.evalEnv_boundParameters_two,
        Term.eval_bound_one_push, Term.eval_bound_zero_push, Definitional.Term.eval_newest]
    obtain_dep ⟨C, hc⟩ := separation_exists_d Z φ (η.push x) b
    have mem z := (hc z).trans (and_congr_right fun _ => sat z)
    obtain_dep ⟨z, hz, least⟩ := KP.mem_minimal_exists_d k ⟨y, (mem y).mpr ⟨bs.predecessor_mem, hy⟩⟩
    have ⟨zb, zs⟩ := (mem z).mp hz
    have ob := KP.successor_isOrdinal k oy bs
    have oz := ob.mem zb
    have min z' (zz : M.mem z' z) (sz : S.denote η x z') : False :=
      least z' ((mem z').mpr ⟨ob.transitive z zb z' zz, sz⟩) zz
    refine ⟨z, (read x z).mpr ⟨⟨oz, zs⟩, min⟩, fun w hw => ?_⟩
    have ⟨⟨ow, ws⟩, wm⟩ := (read x w).mp hw
    rcases KP.ordinal_trichotomy_l k ow oz with eq | lt | gt
    · exact eq
    · exact (min w lt ws).elim
    · exact (wm z gt zs).elim
  obtain_dep ⟨ω, hw⟩ := exists_omega Z
  have lw := hw.isLimitOrdinal k
  obtain_dep ⟨δ, hd, _⟩ := ordinalIteration_existsUnique Z I η p hp.1 lw.1
  have od := ordinalIteration_isOrdinal Z I η p hp lw.1 hd
  obtain_dep ⟨R, ran, un⟩ := (ordinalIteration_limit_iff Z I η p hp.1 lw).mp hd
  let Iter := M.IsOrdinalIteration I (p.denote η)
  have step i x (hi : M.mem i ω) (hx : Iter i x) : ∃ j y, M.mem j ω ∧ Iter j y ∧ p.denote η x y := by
    obtain_dep ⟨j, sj, hj⟩ := hw.1.2 i hi
    obtain_dep ⟨y, xy, _⟩ := hp.1 x (ordinalIteration_isOrdinal Z I η p hp (lw.1.mem hi) hx)
    exact ⟨j, y, hj, (ordinalIteration_successor_iff Z I η p hp (lw.1.mem hi) sj).mpr ⟨x, hx, xy⟩, xy⟩
  have bump i x (hi : M.mem i ω) (hx : Iter i x) :
      ∃ y, M.mem y δ ∧ M.mem x y ∧ M.mem a y ∧ f.denote ρ y y ∧ g.denote ρ y y := by
    obtain_dep ⟨j, y, hj, hy, xy⟩ := step i x hi hx
    obtain_dep ⟨l, z, hl, hz, yz⟩ := step j y hj hy
    have ⟨xy', ay, fy, gy⟩ := (spec x y).mp ((read x y).mp xy).1.2
    have yz' := ((spec y z).mp ((read y z).mp yz).1.2).1
    exact ⟨y, (un y).mpr ⟨z, (ran z).mpr ⟨l, hl, hz⟩, yz'⟩, xy', ay, fy, gy⟩
  have cofinal x (hx : M.mem x δ) : ∃ y, M.mem y δ ∧ M.mem x y ∧ f.denote ρ y y ∧ g.denote ρ y y := by
    obtain_dep ⟨v, vr, xv⟩ := (un x).mp hx
    obtain_dep ⟨i, hi, iv⟩ := (ran v).mp vr
    obtain_dep ⟨y, yd, vy, _, fy, gy⟩ := bump i v hi iv
    exact ⟨y, yd, (od.mem yd).transitive v vy x xv, fy, gy⟩
  obtain_dep ⟨i, hi⟩ := lw.2.1
  obtain_dep ⟨x, ix, _⟩ := ordinalIteration_existsUnique Z I η p hp.1 (lw.1.mem hi)
  obtain_dep ⟨y, yd, _, ay, _, _⟩ := bump i x hi ix
  have lim : M.IsLimitOrdinal δ := ⟨od, ⟨y, yd⟩, fun x hx => (cofinal x hx).imp fun _ v => ⟨v.1, v.2.1⟩⟩
  have closes (h : BinarySchema n) (nh : M.IsNormalOrdinalFunction (h.denote ρ))
      (fixed : ∀ y, M.mem y δ → ∃ z, M.mem z δ ∧ M.mem y z ∧ h.denote ρ z z) :
      h.denote ρ δ δ := by
    obtain_dep ⟨b, hb, _⟩ := nh.1.1 δ od
    obtain_dep ⟨C, hc, ub⟩ := nh.2.2 δ b ⟨lim, hb⟩
    have sub : M.MemberSubset b δ := by
      intro x xb
      obtain_dep ⟨r, rc, xr⟩ := (ub x).mp xb
      obtain_dep ⟨i, id, ir⟩ := (hc r).mp rc
      obtain_dep ⟨z, zd, iz, hz⟩ := fixed i id
      have rz := nh.2.1 i z (od.mem id) (od.mem zd) iz r z ir hz
      exact od.transitive z zd x ((od.mem zd).transitive r rz x xr)
    rcases normalValuesDominateInputs Z ρ h nh δ od b hb with eq | lt
    · exact eq.symm ▸ hb
    · exact (KP.mem_irrefl_d k δ (sub δ lt)).elim
  exact ⟨δ, od.transitive y yd a ay, lim,
    closes f hf (fun i hi => (cofinal i hi).imp fun _ t => ⟨t.1, t.2.1, t.2.2.1⟩),
    closes g hg (fun i hi => (cofinal i hi).imp fun _ t => ⟨t.1, t.2.1, t.2.2.2⟩), cofinal⟩

end ZF
end YesMetaZFC.SetTheory
