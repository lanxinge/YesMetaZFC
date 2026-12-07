import YesMetaZFC.SetTheory.Pmax.Condition.HistoryLimit
import YesMetaZFC.SetTheory.Pmax.Condition.CriticalClub
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs

/-! # 实际单模型迭代的临界点列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 严格递增的序数列在每个索引处都至少达到该索引。 -/
theorem co_critical_index_l {α F i a : M.Domain}
    (inc : M.IsIncreasingOrdinalSequence I F α) (ia : Rd_entry_d i a F) : ¬ M.mem a i := by
  have kp := ZF.modelsKP Z
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.existsMem .newest (rd_entry0_m (.bound 1) .newest (.bound 2))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  obtain_dep ⟨B,cut⟩ := KP.separation_exists_d kp φ ρ α
  have bad x : M.mem x B ↔ M.mem x α ∧ ∃ y, M.mem y x ∧ Rd_entry_d x y F := by
    refine (cut x).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  intro ai
  have iα := (inc.1.1.2.2 i).mpr ⟨a,ia⟩
  obtain_dep ⟨j,jB,min⟩ := KP.mem_minimal_exists_d kp ⟨i,(bad i).mpr ⟨iα,a,ai,ia⟩⟩
  obtain_dep ⟨jα,b,bj,jb⟩ := (bad j).mp jB
  have bα := inc.1.1.1.transitive j jα b bj
  obtain_dep ⟨c,bc⟩ := (inc.1.1.2.2 b).mp bα
  exact min b ((bad b).mpr ⟨bα,c,inc.2 b bα j jα bj c b bc jb,bc⟩) bj

/-- 严格递增的连续序数列在它的非零极限闭点上取该点本身。 -/
theorem co_critical_fixed_of_closed_l {α F i : M.Domain}
    (inc : M.IsIncreasingOrdinalSequence I F α) (cont : M.IsContinuousOrdinalSequence I F α)
    (iα : M.mem i α) (lim : M.IsLimitOrdinal i)
    (closed : ∀ k a, M.mem k i → Rd_entry_d k a F → M.mem a i) : Rd_entry_d i i F := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨a,ia⟩ := (inc.1.1.2.2 i).mp iα
  obtain_dep ⟨U,C,cut,range,union⟩ := cont.2 i iα a ⟨lim,ia⟩
  have sub : M.MemberSubset a i := by
    intro x xa
    obtain_dep ⟨b,bC,xb⟩ := (union x).mp xa
    obtain_dep ⟨k,kb⟩ := (range b).mp bC
    obtain_dep ⟨ki,kbF⟩ := (cut.2 k b).mp kb
    exact lim.1.transitive b (closed k b ki kbF) x xb
  rcases (inc.1.2 i iα a ia).trichotomy Z.1 lim.1 (KP.difference_exists_d K)
      (KP.intersection_exists_d K a i) with same | ai | il
  · exact Z.1.eq_of_same_members a i same ▸ ia
  · exact (co_critical_index_l Z inc ia ai).elim
  · exact (KP.mem_irrefl_d K i (sub i il)).elim

/-- 根临界点经各条实际根箭头的像可一次收集，图的每项均带精确读法。 -/
theorem co_critical_trace_l {ω α T Q G z c X R κ : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (zc : Rd_entry_d z c Q)
    (src : Smdl_d I c X R) (κX : M.mem κ X) (zero : ∀ x, ¬ M.mem x z) :
    ∃ F, M.IsSequenceOfLength I F α ∧
      ∀ i a, Rd_entry_d i a F ↔ M.mem i α ∧ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ a p := by
  let ρ : Env M 3 := ⟨fun i => [G,z,κ].get i,fun _ => G⟩
  let φ : BinarySchema 3 := { code := closedₛ .existsE (.conj
    (it_map_m (.bound 3) (.bound 4) (.bound 2) .newest) (rd_entry0_m (.bound 5) (.bound 1) .newest)) }
  have sat i a : φ.denote ρ i a ↔ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ a p := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      it_map_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  have total i (iα : M.mem i α) : ∃ a, φ.denote ρ i a := by
    obtain_dep ⟨p,zp⟩ := diag.map_l Z (diag.order.root_l Z zero i iα)
    obtain_dep ⟨d,Y,S,id,dst⟩ := diag.model_l Z iα
    obtain_dep ⟨a,_,ka⟩ := (diag.elementary z i p c X R d Y S zp zc id src dst).1.1.2.2 κ κX
    exact ⟨a,(sat i a).mpr ⟨p,zp,ka⟩⟩
  have unique i (iα : M.mem i α) a b (ha : φ.denote ρ i a) (hb : φ.denote ρ i b) : a = b := by
    obtain_dep ⟨p,zp,ka⟩ := (sat i a).mp ha
    obtain_dep ⟨q,zq,kb⟩ := (sat i b).mp hb
    have e := diag.map_unique_l Z zq zp
    subst q
    obtain_dep ⟨d,Y,S,id,dst⟩ := diag.model_l Z iα
    exact (diag.elementary z i p c X R d Y S zp zc id src dst).1.1.1.2 κ a b ka kb
  obtain ⟨Y,hY⟩ := ZF.exists_functionalImage Z φ ρ α total (fun i a b ha hb => by
    obtain_dep ⟨p,hp,_⟩ := (sat i a).mp ha
    exact unique i (diag.order.bound z i (diag.map_bound_l Z hp)).2 a b ha hb)
  obtain_dep ⟨F,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total unique
    (fun i a hi ha => (hY a).mpr ⟨i,hi,ha⟩)
  exact ⟨F,⟨diag.order.ordinal,fn.1,fn.2.1⟩,fun i a => (read i a).trans (and_congr_right fun _ => sat i a)⟩

/-- 相邻后继的临界点严格增长，经其余实际初等箭头保持。 -/
theorem co_critical_increasing_l {ω α T Q G z c X R κ F : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zc : Rd_entry_d z c Q) (src : Smem_d I c X R) (tr : M.TransitiveSet X) (oκ : M.IsOrdinal κ)
    (seq : M.IsSequenceOfLength I F α)
    (read : ∀ i a, Rd_entry_d i a F ↔ M.mem i α ∧ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ a p)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (jump : ∀ i j g a b, M.SuccessorOf j i → It_map_d G i j g → Rd_entry_d i a F →
      Rd_entry_d j b F → Rd_entry_d a b g → M.mem a b) : M.IsIncreasingOrdinalSequence I F α := by
  have kp := ZF.modelsKP Z
  have oα := diag.order.ordinal
  have ord i a (ia : Rd_entry_d i a F) : M.IsOrdinal a := by
    obtain_dep ⟨iα,p,zp,κa⟩ := (read i a).mp ia
    obtain_dep ⟨e,U,L,ie,ut,si⟩ := stage i iα
    exact (diag.elementary z i p c X R e U L zp zc ie src.1 si.1).ordinal_l Z hw tr ut src si κa oκ
  have edge i j f a b (ij : It_map_d G i j f) (ia : Rd_entry_d i a F) (jb : Rd_entry_d j b F) :
      Rd_entry_d a b f ∧ M.MemberSubset a b := by
    obtain_dep ⟨iα,p,zp,κa⟩ := (read i a).mp ia
    obtain_dep ⟨jα,q,zq,κb⟩ := (read j b).mp jb
    obtain_dep ⟨e,U,L,ie,ut,si⟩ := stage i iα
    obtain_dep ⟨d,V,S,jd,vt,sj⟩ := stage j jα
    have jm := diag.elementary z i p c X R e U L zp zc ie src.1 si.1
    have tail := diag.elementary i j f e U L d V S ij ie jd si.1 sj.1
    obtain_dep ⟨b',_,ab'⟩ := tail.1.1.2.2 a (jm.1.1.output_mem_of_pairMember κa)
    have jn := diag.elementary z j q c X R d V S zq zc jd src.1 sj.1
    have eq := jn.1.1.1.2 κ b' b (diag.comp z i j p f q zp ij zq κ a b' κa ab') κb
    have ab : Rd_entry_d a b f := eq ▸ ab'
    exact ⟨ab,tail.ordinal_le_l Z hw ut vt si sj ab (ord i a ia)⟩
  refine ⟨⟨seq,fun i _ a ia => ord i a ia⟩,?_⟩
  intro i iα j jα ij a b ia jb
  obtain_dep ⟨k,ok,sk⟩ := KP.ordinal_successor_l kp (oα.mem iα)
  have le : k = j ∨ M.mem k j := by
    rcases ok.trichotomy Z.1 (oα.mem jα) (KP.difference_exists_d kp) (KP.intersection_exists_d kp k j) with eq | lt | gt
    · exact .inl (Z.1.eq_of_same_members k j eq)
    · exact .inr lt
    · rcases (sk j).mp gt with ji | eq
      · exact (KP.mem_irrefl_d kp j ((oα.mem jα).transitive i ij j ji)).elim
      · exact (KP.mem_irrefl_d kp i (Z.1.eq_of_same_members j i eq ▸ ij)).elim
  have kα := le.elim (fun eq => eq.symm ▸ jα) (oα.transitive j jα k)
  obtain_dep ⟨d,kd⟩ := (seq.2.2 k).mp kα
  obtain_dep ⟨f,if'⟩ := diag.map_l Z (linear i k kα sk.predecessor_mem)
  have ad := jump i k f a d sk if' ia kd (edge i k f a d if' ia kd).1
  rcases le with eq | kj
  · subst k
    exact seq.2.1.2 j d b kd jb ▸ ad
  · obtain_dep ⟨g,kg⟩ := diag.map_l Z (linear k j jα kj)
    exact (edge k j g d b kg kd jb).2 a ad

/-- 在一个实际传递极限中，旧临界点以下的固定性沿全部极限腿保持。
    任一低于末临界点的元素经满覆盖回到某一行，因此极限没有额外前驱。 -/
theorem co_critical_limit_l {ω α T Q G z c X R κ F d Y S P b r : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zc : Rd_entry_d z c Q) (src : Smdl_d I c X R)
    (seq : M.IsOrdinalValuedSequence I F α)
    (read : ∀ i a, Rd_entry_d i a F ↔ M.mem i α ∧ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ a p)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (fix : ∀ i j f a x, It_map_d G i j f → Rd_entry_d i a F → M.mem x a → Rd_entry_d x x f)
    (cone : It_cone_d I ω α Q G d Y S P) (target : Smem_d I d Y S) (trans : M.TransitiveSet Y)
    (zr : Rd_entry_d z r P) (κb : Rd_entry_d κ b r) :
    (∀ i f a x, Rd_entry_d i f P → Rd_entry_d i a F → M.mem x a → Rd_entry_d x x f) ∧
    ∃ C, M.IsRangeOf I C F ∧ M.IsUnionOf b C := by
  have branch := co_linear_full_l Z.1 diag.order linear
  have bound i a (ia : Rd_entry_d i a F) := ((read i a).mp ia).1
  have hold i f a (ip : Rd_entry_d i f P) (ia : Rd_entry_d i a F) :
      ∀ x, M.mem x a → Rd_entry_d x x f := by
    have iα := bound i a ia
    have ot := seq.2 i iα a ia
    obtain_dep ⟨e,U,L,ie,_,si⟩ := stage i iα
    apply It_cone_d.fixed_l Z hw diag branch ie si.1 target trans cone (K := a) ?_ f ip
    intro k kα
    have later : ∃ j, M.mem j α ∧ Rd_entry_d k j T ∧ Rd_entry_d i j T := by
      rcases diag.order.ordinal.wellOrder.linear.compare k kα i iα with eq | ki | ik
      · have e := Z.1.eq_of_same_members k i eq
        exact ⟨i,iα,e.symm ▸ diag.order.refl i iα,diag.order.refl i iα⟩
      · exact ⟨i,iα,linear k i iα ki,diag.order.refl i iα⟩
      · exact ⟨k,kα,diag.order.refl k kα,linear i k kα ik⟩
    obtain_dep ⟨j,jα,kj,ij⟩ := later
    obtain_dep ⟨g,ig⟩ := diag.map_l Z ij
    obtain_dep ⟨e',V,W,je,vt,sj⟩ := stage j jα
    have emb := diag.elementary i j g e U L e' V W ig ie je si.1 sj.1
    refine_pack ⟨j,g,e',V,W,jα,kj,ig,je,sj.1,ot.transitive,fun x hx => ⟨x,fix i j g a x ig ia hx⟩,?_⟩
    intro x y xa xy v
    have xx := fix i j g a x ig ia xa
    have ey := emb.1.1.1.2 x y x xy xx
    subst y
    exact ⟨fun h => ⟨v,((sj.2 v x).mp h).2.2,fix i j g a v ig ia (ot.transitive x xa v ((sj.2 v x).mp h).2.2)⟩,
      fun ⟨w,wx,wv⟩ => by
        have eq := emb.1.1.1.2 w v w wv (fix i j g a w ig ia (ot.transitive x xa w wx))
        subst v
        have xV := emb.1.1.output_mem_of_pairMember xx
        exact (sj.2 w x).mpr ⟨vt x xV w wx,xV,wx⟩⟩
  have rootMap := cone.elementary z r c X R zr zc src
  have bY := rootMap.1.1.output_mem_of_pairMember κb
  have row i f a (ip : Rd_entry_d i f P) (ia : Rd_entry_d i a F) : Rd_entry_d a b f := by
    obtain_dep ⟨_,p,zp,ka⟩ := (read i a).mp ia
    obtain_dep ⟨e,U,L,ie,_,si⟩ := stage i (bound i a ia)
    have zmap := diag.elementary z i p c X R e U L zp zc ie src si.1
    obtain_dep ⟨b',_,ab'⟩ := (cone.elementary i f e U L ip ie si.1).1.1.2.2 a (zmap.1.1.output_mem_of_pairMember ka)
    have eq := rootMap.1.1.1.2 κ b' b (cone.commute z i p r f zp zr ip κ a b' ka ab') κb
    exact eq ▸ ab'
  obtain_dep ⟨C,rng⟩ := ZF.exists_range_of_setFunction Z I seq.1.2.1 seq.1.2.2
  refine ⟨fun i f a x ip ia xa => hold i f a ip ia x xa,C,rng,fun x => ⟨?_,?_⟩⟩
  · intro xb
    obtain_dep ⟨i,f,v,ip,vx⟩ := cone.owner_mem_l trans bY x xb
    have iα := (cone.domain i).mpr ⟨f,ip⟩
    obtain_dep ⟨a,ia⟩ := (seq.1.2.2 i).mp iα
    obtain_dep ⟨e,U,L,ie,_,si⟩ := stage i iα
    have emb := cone.elementary i f e U L ip ie si.1
    have va := ((si.2 v a).mp ((emb.relation_l I Z hw si.1 target.1 vx (row i f a ip ia)).mpr
      ((target.2 x b).mpr ⟨trans b bY x xb,bY,xb⟩))).2.2
    have eq := emb.1.1.1.2 v x v vx (hold i f a ip ia v va)
    exact ⟨a,(rng a).mpr ⟨i,ia⟩,eq.symm ▸ va⟩
  · rintro ⟨a,aC,xa⟩
    obtain_dep ⟨i,ia⟩ := (rng a).mp aC
    obtain_dep ⟨f,ip⟩ := (cone.domain i).mp (bound i a ia)
    obtain_dep ⟨e,U,L,ie,ut,si⟩ := stage i (bound i a ia)
    have emb := cone.elementary i f e U L ip ie si.1
    have ab := row i f a ip ia
    have aU := emb.1.1.input_mem_of_pairMember ab
    exact ((target.2 x b).mp ((emb.relation_l I Z hw si.1 target.1 (hold i f a ip ia x xa) ab).mp
      ((si.2 x a).mpr ⟨ut a aU x xa,aU,xa⟩))).2.2

/-- 可数传递行中的临界点低于背景的 ω₁，直接用其包含映射与该行的枚举见证。 -/
theorem co_critical_countable_l {ω Ω X a : M.Domain} (hΩ : M.IsHartogsNumber I Ω ω)
    (trans : M.TransitiveSet X) (count : M.CardinalLessOrEqual I X ω)
    (oa : M.IsOrdinal a) (aX : M.mem a X) : M.mem a Ω := by
  obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I (trans a aX)
  obtain_dep ⟨g,hg⟩ := count
  exact (hΩ.2 a oa).mpr (ZF.exists_compositionInjection Z I hf hg)

/-- 长度 ω₁ 的严格递增实际临界列必共尾。极限腿读出的并因此恰为背景 ω₁。 -/
theorem co_critical_omega_l {ω Ω F b C : M.Domain} (hΩ : M.IsHartogsNumber I Ω ω)
    (lim : M.IsLimitOrdinal Ω) (inc : M.IsIncreasingOrdinalSequence I F Ω)
    (bound : ∀ i a, Rd_entry_d i a F → M.mem a Ω) (rng : M.IsRangeOf I C F)
    (un : M.IsUnionOf b C) : b = Ω ∧ M.IsCofinalOrdinalSequence I F Ω Ω := by
  classical
  have fs := inc.1.1.2.1
  have dom := inc.1.1.2.2
  have kp := ZF.modelsKP Z
  have injective : M.IsSetInjective I F := by
    intro i j a ia ja
    have iΩ := (dom i).mpr ⟨a,ia⟩
    have jΩ := (dom j).mpr ⟨a,ja⟩
    rcases hΩ.1.wellOrder.linear.compare i iΩ j jΩ with eq | ij | ji
    · exact Z.1.eq_of_same_members i j eq
    · exact (KP.mem_irrefl_d kp a (inc.2 i iΩ j jΩ ij a a ia ja)).elim
    · exact (KP.mem_irrefl_d kp a (inc.2 j jΩ i iΩ ji a a ja ia)).elim
  have equ : b = Ω := by
    apply Z.1.eq_of_same_members b Ω
    intro x
    constructor
    · rintro xb
      obtain_dep ⟨a,aC,xa⟩ := (un x).mp xb
      obtain_dep ⟨i,ia⟩ := (rng a).mp aC
      exact hΩ.1.transitive a (bound i a ia) x xa
    · intro xΩ
      apply Classical.byContradiction
      intro xb
      obtain_dep ⟨y,yΩ,xy⟩ := lim.2.2 x xΩ
      have bij : M.IsSetInjectionFromTo I F Ω y := ⟨⟨fs,dom,fun i iΩ => by
        obtain_dep ⟨a,ia⟩ := (dom i).mp iΩ
        have aΩ := bound i a ia
        refine ⟨a,?_,ia⟩
        rcases hΩ.1.wellOrder.linear.compare a aΩ x xΩ with eq | ax | xa
        · have e := Z.1.eq_of_same_members a x eq
          exact e.symm ▸ xy
        · exact (hΩ.1.mem yΩ).transitive x xy a ax
        · exact (xb ((un x).mpr ⟨a,(rng a).mpr ⟨i,ia⟩,xa⟩)).elim⟩,injective⟩
      obtain_dep ⟨g,hg⟩ := (hΩ.2 y (hΩ.1.mem yΩ)).mp yΩ
      exact KP.mem_irrefl_d kp Ω ((hΩ.2 Ω hΩ.1).mpr (ZF.exists_compositionInjection Z I bij hg))
  exact ⟨equ,lim,inc,⟨hΩ.1,inc.1,C,rng,equ ▸ un⟩,fun i _ a => bound i a⟩

end YesMetaZFC.SetTheory.Pmax
