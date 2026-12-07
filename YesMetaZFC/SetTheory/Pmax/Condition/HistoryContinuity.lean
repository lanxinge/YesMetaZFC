import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCritical
import YesMetaZFC.SetTheory.Pmax.Condition.RowParameters

/-! # 沿实际单模型历史的临界点固定性与连续性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在一份给定的实际历史上，从相邻后继的种子固定性推到所有箭头。
    归纳域是背景内部序数，不需要外部良基性。每个极限用原图的满覆盖恢复锥。 -/
theorem co_history_critical_continuous_l {ω α T Q G z c X R κ F : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (src : Smdl_d I c X R)
    (inc : M.IsIncreasingOrdinalSequence I F α)
    (read : ∀ i a, Rd_entry_d i a F ↔ M.mem i α ∧ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ a p)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (limits : Il_input_limits_d Z α Q G)
    (succFixed : ∀ i j f a x, M.SuccessorOf j i → It_map_d G i j f → Rd_entry_d i a F →
      M.mem x a → Rd_entry_d x x f) :
    (∀ i j f a x, It_map_d G i j f → Rd_entry_d i a F → M.mem x a → Rd_entry_d x x f) ∧
      M.IsContinuousOrdinalSequence I F α := by
  have kp := ZF.modelsKP Z
  have dom := inc.1.1.2.2
  have fn := inc.1.1.2.1
  have oα := diag.order.ordinal
  let fixed := fun j => ∀ i f a x, It_map_d G i j f → Rd_entry_d i a F → M.mem x a → Rd_entry_d x x f
  have limitStep {j b : M.Domain} (jα : M.mem j α) (lim : M.IsLimitOrdinal j) (jb : Rd_entry_d j b F)
      (prior : ∀ k, M.mem k j → fixed k) :
      (∀ i f a x, M.mem i j → It_map_d G i j f → Rd_entry_d i a F → M.mem x a → Rd_entry_d x x f) ∧
      ∃ U C, M.IsRestrictionOf I U F j ∧ M.IsRangeOf I C U ∧ M.IsUnionOf b C := by
    have inside := oα.transitive j jα
    obtain_dep ⟨T',order,sub,orderRead⟩ := il_order_prefix_l Z diag.order lim.1 inside
    obtain_dep ⟨Q',G',pre,_,_,models,arrows⟩ := il_diagram_prefix_l Z diag inside order sub orderRead
    have lin i k (kj : M.mem k j) (ik : M.mem i k) := (orderRead i k).mpr ⟨linear i k (inside k kj) ik,kj⟩
    have old k (kj : M.mem k j) : ∃ d Y S, Rd_entry_d k d Q' ∧ M.TransitiveSet Y ∧ Smem_d I d Y S := by
      obtain_dep ⟨d,Y,S,kd,tr,model⟩ := stage k (inside k kj)
      exact_pack ⟨d,Y,S,(models k d).mpr ⟨kj,kd⟩,tr,model⟩
    obtain_dep ⟨d,Y,S,jd,trans,target⟩ := stage j jα
    obtain_dep ⟨P,cone,legs⟩ := il_input_limit_l Z diag linear limits jα lim jd target.1
      (fun i e he => ((models i e).mp he).2) (fun i k f hf => ((arrows i k f).mp hf).2)
    have zj := lim.1.empty_mem_of_nonempty kp lim.2.1 zero
    obtain_dep ⟨r,zr⟩ := (cone.domain z).mp zj
    obtain_dep ⟨_,g,zg,κb⟩ := (read j b).mp jb
    have eq := diag.map_unique_l Z zg ((legs z r).mp zr).2
    obtain_dep ⟨U,cut⟩ := ZF.exists_restriction Z I F j
    have us : M.IsOrdinalValuedSequence I U j := by
      refine ⟨⟨lim.1,⟨cut.1,fun i a b ia ib => fn.2 i a b ((cut.2 i a).mp ia).2 ((cut.2 i b).mp ib).2⟩,?_⟩,?_⟩
      · intro i
        exact ⟨fun ij => ((dom i).mp (inside i ij)).imp fun a ia => (cut.2 i a).mpr ⟨ij,ia⟩,
          fun ⟨a,ia⟩ => ((cut.2 i a).mp ia).1⟩
      · intro i ij a ia
        exact inc.1.2 i (inside i ij) a ((cut.2 i a).mp ia).2
    have ur i a : Rd_entry_d i a U ↔ M.mem i j ∧ ∃ p, It_map_d G' z i p ∧ Rd_entry_d κ a p := by
      constructor
      · intro ia
        obtain_dep ⟨ij,if'⟩ := (cut.2 i a).mp ia
        obtain_dep ⟨_,p,zp,κa⟩ := (read i a).mp if'
        exact ⟨ij,p,(arrows z i p).mpr ⟨ij,zp⟩,κa⟩
      · rintro ⟨ij,p,zp,κa⟩
        exact (cut.2 i a).mpr ⟨ij,(read i a).mpr ⟨inside i ij,p,((arrows z i p).mp zp).2,κa⟩⟩
    obtain_dep ⟨keep,C,rng,un⟩ := co_critical_limit_l Z hw pre lin ((models z c).mpr ⟨zj,zc⟩)
      src us ur old (fun i k f a x hf ia xa => by
        obtain_dep ⟨kj,hf'⟩ := (arrows i k f).mp hf
        exact prior k kj i f a x hf' ((cut.2 i a).mp ia).2 xa) cone target trans zr (eq ▸ κb)
    exact_pack ⟨fun i f a x lt ij ia xa => keep i f a x ((legs i f).mpr ⟨lt,ij⟩) ((cut.2 i a).mpr ⟨lt,ia⟩) xa,
      U,C,cut,rng,un⟩
  let ρ : Env M 2 := ⟨fun i => [G,F].get i,fun _ => G⟩
  let φ : UnarySchema 2 := {code := closedₛ .forallE (.forallE (.forallE (.forallE
      (.imp (it_map_m (.bound 5) (.bound 3) (.bound 4) (.bound 2))
        (.imp (rd_entry0_m (.bound 3) (.bound 1) (.bound 6))
          (.imp (.mem .newest (.bound 1)) (rd_entry0_m .newest .newest (.bound 2))))))))}
  have sat j : φ.denote ρ j ↔ fixed j := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff,it_map_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  have all (j : M.Domain) : fixed j := by
    apply (sat j).mp (ZF.mem_ind_l M Z I φ ρ ?_ j)
    intro j ih
    apply (sat j).mpr
    intro i f a x ij ia xa
    have e := diag.map_bound_l Z ij
    obtain ⟨iα,jα⟩ := diag.order.bound i j e
    rcases diag.order.forward i j e with he | lt
    · subst i
      obtain_dep ⟨d,Y,S,jd,trans,target⟩ := stage j jα
      obtain_dep ⟨_,p,zp,κa⟩ := (read j a).mp ia
      have aY := (diag.elementary z j p c X R d Y S zp zc jd src target.1).1.1.output_mem_of_pairMember κa
      obtain_dep ⟨y,_,xy⟩ := (diag.elementary j j f d Y S d Y S ij jd jd target.1 target.1).1.1.2.2 x (trans a aY x xa)
      exact (diag.identity j f ij x y xy).symm ▸ xy
    · rcases (oα.mem jα).classify Z.1 with empty | ⟨k,_,sk⟩ | lim
      · exact (empty i lt).elim
      · rcases (sk i).mp lt with ik | eq
        · have kj := sk.predecessor_mem
          have kα := oα.transitive j jα k kj
          obtain_dep ⟨b,kb⟩ := (dom k).mp kα
          have xb := (inc.1.2 k kα b kb).transitive a (inc.2 i iα k kα ik a b ia kb) x xa
          obtain_dep ⟨g,ig⟩ := diag.map_l Z (linear i k kα ik)
          obtain_dep ⟨h,kh⟩ := diag.map_l Z (linear k j jα kj)
          exact diag.comp i k j g h f ig kh ij x x x ((sat k).mp (ih k kj) i g a x ig ia xa)
            (succFixed k j h b x sk kh kb xb)
        · have e := Z.1.eq_of_same_members i k eq
          subst i
          exact succFixed k j f a x sk ij ia xa
      · obtain_dep ⟨b,jb⟩ := (dom j).mp jα
        exact (limitStep jα lim jb (fun k kj => (sat k).mp (ih k kj))).1 i f a x lt ij ia xa
  exact ⟨fun i j f a x ij ia xa => all j i f a x ij ia xa,inc.1,fun j jα b ⟨lim,jb⟩ =>
    (limitStep jα lim jb (fun k _ => all k)).2⟩

/-- 从给定传递历史的原后继证书恢复实际滤子及临界点变化。 -/
theorem co_history_successor_data_l {ω α T Q G z c X R κ J P H F i k g a : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (zc : Rd_entry_d z c Q) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (steps : Il_input_successors_d Z ω α Q G z κ J H)
    (read : ∀ i a, Rd_entry_d i a F ↔ M.mem i α ∧ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ a p)
    (sk : M.SuccessorOf k i) (ig : It_map_d G i k g) (ia : Rd_entry_d i a F) :
    ∃ p W U b, It_map_d G z i p ∧ Rd_entry_d P W p ∧ Rd_entry_d k U H ∧
      Rd_entry_d k b F ∧ Rd_entry_d a b g ∧ M.mem a b ∧
      (∀ x, M.mem x a → Rd_entry_d x x g) ∧ M.MemberSubset U W ∧
      ∀ A y, M.mem A W → Rd_entry_d A y g → (M.mem a y ↔ M.mem A U) := by
  obtain_dep ⟨iα,p,zp,κa⟩ := (read i a).mp ia
  have kα := (diag.order.bound i k (diag.map_bound_l Z ig)).2
  obtain_dep ⟨d,Y,S,id,trY,sy⟩ := stage i iα
  obtain_dep ⟨e,V,L,ke,trV,sv⟩ := stage k kα
  obtain_dep ⟨x,K,W,kx,jK,pW,row⟩ := root.image_l Z hw trY sy
    (diag.elementary z i p c X R d Y S zp zc id root.model.1 sy.1)
  have eq := (diag.elementary z i p c X R d Y S zp zc id root.model.1 sy.1).1.1.1.2 κ x a kx κa
  subst x
  obtain_dep ⟨U,ku,step⟩ := steps.2 k i kα sk
  obtain_dep ⟨b,ab,lt,fix,sub,seed⟩ := co_succ_seed_l Z hw trY sy row.kp row.kappa_mem row.power_mem
    row.ideal_mem row.limit row.theory row.power row.bounded row.ideal row.normal trV sv
    (step p a K d Y S e V L g zp κa jK id sy.1 ke sv.1 ig)
  obtain_dep ⟨q,zq⟩ := diag.map_l Z (diag.order.trans z i k (diag.map_bound_l Z zp) (diag.map_bound_l Z ig))
  have κb := diag.comp z i k p g q zp ig zq κ a b κa ab
  exact_pack ⟨p,W,U,b,zp,pW,ku,(read k b).mpr ⟨kα,q,zq,κb⟩,ab,lt,fix,sub,seed⟩

/-- 真实传递历史的临界点表严格递增且连续，每条原箭头固定其源临界点以下的序数。 -/
theorem co_history_geometry_l {ω α T Q G z c X R κ J P H : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G) :
    ∃ F, M.IsIncreasingOrdinalSequence I F α ∧
      (∀ i a, Rd_entry_d i a F ↔ M.mem i α ∧ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ a p) ∧
      (∀ i j f a x, It_map_d G i j f → Rd_entry_d i a F → M.mem x a → Rd_entry_d x x f) ∧
      M.IsContinuousOrdinalSequence I F α := by
  obtain_dep ⟨F,seq,read⟩ := co_critical_trace_l Z diag zc root.model.1 root.kappa_mem zero
  have succ i k g a (sk : M.SuccessorOf k i) (ig : It_map_d G i k g) (ia : Rd_entry_d i a F) :=
    co_history_successor_data_l Z hw diag zc root stage steps read sk ig ia
  have inc := co_critical_increasing_l Z hw diag linear zc root.model root.transitive root.limit.1 seq read stage
    (fun i k g a b sk ig ia _ ab => by
      obtain_dep ⟨_,_,_,u,_,_,_,_,au,lt,_,_⟩ := succ i k g a sk ig ia
      have ⟨iα,kα⟩ := diag.order.bound i k (diag.map_bound_l Z ig)
      obtain_dep ⟨d,Y,S,id,_,sy⟩ := stage i iα
      obtain_dep ⟨e,V,L,ke,_,sv⟩ := stage k kα
      exact ((diag.elementary i k g d Y S e V L ig id ke sy.1 sv.1).1.1.1.2 a u b au ab) ▸ lt)
  obtain_dep ⟨fix,cont⟩ := co_history_critical_continuous_l Z hw diag linear zero zc root.model.1 inc read stage limits
    (fun i k g a x sk ig ia xa => by
      obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := succ i k g a sk ig ia
      exact h x xa)
  exact ⟨F,inc,read,fix,cont⟩

/-- 原临界点表及其尾腿固定性。 -/
theorem co_history_regular_l {ω α T Q G z c X R κ J P H : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G) :
    ∃ F, M.IsIncreasingOrdinalSequence I F α ∧
      (∀ i a, Rd_entry_d i a F ↔ M.mem i α ∧ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ a p) ∧
      ∀ i j f a x, It_map_d G i j f → Rd_entry_d i a F → M.mem x a → Rd_entry_d x x f := by
  obtain_dep ⟨F,inc,read,fix,_⟩ := co_history_geometry_l Z hw diag linear zero zc root stage steps limits
  exact ⟨F,inc,read,fix⟩

/-- 在给定的实际传递历史中，任一后继滤子可由起始于该步源行的末腿读取。
    后继目标的临界点严格更大，所以所有后续箭头都固定用来读取的旧临界点。 -/
theorem co_history_terminal_filter_l {ω α T Q G z c X R κ J P H : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G) :
    ∀ i k l p r a W, M.SuccessorOf k i → It_map_d G z i p → It_map_d G i l r →
      Rd_entry_d i k T → Rd_entry_d k l T → Rd_entry_d κ a p → Rd_entry_d P W p →
      ∃ U, Rd_entry_d k U H ∧ M.MemberSubset U W ∧
        ∀ A y, M.mem A W → Rd_entry_d A y r → (M.mem a y ↔ M.mem A U) := by
  obtain_dep ⟨F,_,read,fix⟩ := co_history_regular_l Z hw diag linear zero zc root stage steps limits
  intro i k l p r a W sk zp ir ik kl κa pW
  obtain_dep ⟨g,ig⟩ := diag.map_l Z ik
  obtain_dep ⟨f,kf⟩ := diag.map_l Z kl
  obtain ⟨iα,kα⟩ := diag.order.bound i k ik
  have lα := (diag.order.bound k l kl).2
  have ia := (read i a).mpr ⟨iα,p,zp,κa⟩
  obtain_dep ⟨p',W',U,b,zp',pW',ku,kb,_,lt,_,sub,seed⟩ := co_history_successor_data_l Z hw diag zc root stage steps read sk ig ia
  have eq := diag.map_unique_l Z zp' zp
  subst p'
  obtain_dep ⟨d,Y,S,id,_,sy⟩ := stage i iα
  obtain_dep ⟨e,V,L,ke,_,sv⟩ := stage k kα
  obtain_dep ⟨h,O,B,lh,_,so⟩ := stage l lα
  have eq := (diag.elementary z i p c X R d Y S zp zc id root.model.1 sy.1).1.1.1.2 P W' W pW' pW
  subst W'
  refine ⟨U,ku,sub,fun A y AW Ay => ?_⟩
  have m := diag.elementary i k g d Y S e V L ig id ke sy.1 sv.1
  have n := diag.elementary k l f e V L h O B kf ke lh sv.1 so.1
  have q := diag.elementary i l r d Y S h O B ir id lh sy.1 so.1
  obtain_dep ⟨v,vV,Av⟩ := m.1.1.2.2 A (q.1.1.input_mem_of_pairMember Ay)
  obtain_dep ⟨y',_,vy'⟩ := n.1.1.2.2 v vV
  have eq := q.1.1.1.2 A y' y (diag.comp i k l g f r ig kf ir A v y' Av vy') Ay
  subst y'
  exact (n.member_l I Z hw sv so (fix k l f b a kf kb lt) vy').symm.trans (seed A v AW Av)

/-- 末腿、末载体和源幂集已在加强模型中时，通过一次有界分离实际取回该步的原滤子。 -/
theorem co_history_filter_inside_l {ω α T Q G z c X R κ J P H i k l p r a W e Y S d D L : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (sk : M.SuccessorOf k i) (zp : It_map_d G z i p) (ir : It_map_d G i l r)
    (ik : Rd_entry_d i k T) (kl : Rd_entry_d k l T) (κa : Rd_entry_d κ a p) (pW : Rd_entry_d P W p)
    (le : Rd_entry_d l e Q) (target : Smdl_d I e Y S)
    (trD : M.TransitiveSet D) (dst : Smem_d I d D L)
    (kD : (smdl_structure_l I (R := L) dst.1.2.1).Models KP)
    (yD : M.mem Y D) (rD : M.mem r D) (aD : M.mem a D) (wD : M.mem W D) :
    ∃ U, Rd_entry_d k U H ∧ M.mem U D := by
  obtain_dep ⟨U,ku,sub,seed⟩ :=
    co_history_terminal_filter_l Z hw diag linear zero zc root stage steps limits i k l p r a W sk zp ir ik kl κa pW
  have iα := (diag.order.bound i k ik).1
  obtain_dep ⟨b,B,V,ib,trB,sb⟩ := stage i iα
  have m := diag.elementary z i p c X R b B V zp zc ib root.model.1 sb.1
  have rmap := diag.elementary i l r b B V e Y S ir ib le sb.1 target
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (.conj (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 4) .newest))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)) }
  let ρ : Env M 3 := ⟨fun j => [Y,r,a].get j,fun _ => a⟩
  have val A : φ.toUnarySchema.denote ρ A ↔ ∃ y, M.mem y Y ∧ Rd_entry_d A y r ∧ M.mem a y := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨C,cD,cut⟩ := il_delta_separate_l Z dst trD kD φ ρ
    (Fin.cases yD (Fin.cases rD (Fin.cases aD (fun j => Fin.elim0 j)))) wD
  have eq : C = U := Z.1.eq_of_same_members C U (fun A => by
    refine ⟨fun AC => ?_,fun AU => ?_⟩
    · obtain_dep ⟨AW,h⟩ := (cut A).mp AC
      obtain_dep ⟨y,_,Ay,ay⟩ := (val A).mp h
      exact (seed A y AW Ay).mp ay
    · have AW := sub A AU
      obtain_dep ⟨y,yY,Ay⟩ := rmap.1.1.2.2 A (trB W (m.1.1.output_mem_of_pairMember pW) A AW)
      exact (cut A).mpr ⟨AW,(val A).mpr ⟨y,yY,Ay,(seed A y AW Ay).mpr AU⟩⟩)
  exact ⟨U,ku,eq ▸ cD⟩

/-- 在含 ω₁ 末行的真实历史中，构造临界点 club，且根临界点的末像精确等于 ω₁。 -/
theorem co_history_omega_height_l {ω Ω α T Q G z c X R κ : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal Ω) (Ωα : M.mem Ω α)
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) (κX : M.mem κ X) (oκ : M.IsOrdinal κ)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (count : ∀ i c X R, M.mem i Ω → Rd_entry_d i c Q → Smem_d I c X R → M.CardinalLessOrEqual I X ω)
    (limits : Il_input_limits_d Z α Q G)
    (succ : ∀ i j g p a b, M.SuccessorOf j i → It_map_d G i j g → It_map_d G z i p →
      Rd_entry_d κ a p → Rd_entry_d a b g → M.mem a b ∧ ∀ x, M.mem x a → Rd_entry_d x x g) :
    ∃ F U C r, M.IsRestrictionOf I U F Ω ∧ M.IsRangeOf I C U ∧ Oc_club_d Ω C ∧
      M.IsCofinalOrdinalSequence I U Ω Ω ∧ M.IsContinuousOrdinalSequence I U Ω ∧
      (∀ i a, Rd_entry_d i a F ↔ M.mem i α ∧ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ a p) ∧
      It_map_d G z Ω r ∧ Rd_entry_d κ Ω r ∧
      ∀ i j f a x, It_map_d G i j f → Rd_entry_d i a F → M.mem x a → Rd_entry_d x x f := by
  obtain_dep ⟨F,modelSeq,read⟩ := co_critical_trace_l Z diag zc src.1 κX zero
  have inc := co_critical_increasing_l Z hw diag linear zc src tr oκ modelSeq read stage
    (fun i j g a b sk ig ia _ ab => by
      obtain_dep ⟨_,p,zp,κa⟩ := (read i a).mp ia
      exact (succ i j g p a b sk ig zp κa ab).1)
  have fn := modelSeq.2.1
  have dom := modelSeq.2.2
  obtain_dep ⟨keep,cont⟩ := co_history_critical_continuous_l Z hw diag linear zero zc src.1 inc read stage
    (limits := limits) (fun i j g a x sk ig ia xa => by
      have ⟨iα,jα⟩ := diag.order.bound i j (diag.map_bound_l Z ig)
      obtain_dep ⟨_,p,zp,κa⟩ := (read i a).mp ia
      obtain_dep ⟨d,Y,S,id,_,si⟩ := stage i iα
      obtain_dep ⟨e,W,L,je,_,sj⟩ := stage j jα
      have aY := (diag.elementary z i p c X R d Y S zp zc id src.1 si.1).1.1.output_mem_of_pairMember κa
      obtain_dep ⟨b,_,ab⟩ := (diag.elementary i j g d Y S e W L ig id je si.1 sj.1).1.1.2.2 a aY
      exact (succ i j g p a b sk ig zp κa ab).2 x xa)
  obtain ⟨b,Ωb⟩ := (dom Ω).mp Ωα
  obtain_dep ⟨U,C,cut,rng,un⟩ := cont.2 Ω Ωα b ⟨lim,Ωb⟩
  have inside := diag.order.ordinal.transitive Ω Ωα
  have uf : M.IsSetFunction I U := ⟨cut.1,fun i a b ia ib => fn.2 i a b ((cut.2 i a).mp ia).2 ((cut.2 i b).mp ib).2⟩
  have ud : M.IsDomainOf I Ω U := fun i =>
    ⟨fun iΩ => ((dom i).mp (inside i iΩ)).imp fun a ia => (cut.2 i a).mpr ⟨iΩ,ia⟩,
      fun ⟨a,ia⟩ => ((cut.2 i a).mp ia).1⟩
  have uord : M.IsOrdinalValuedSequence I U Ω := ⟨⟨lim.1,uf,ud⟩,fun i iΩ a ia =>
    inc.1.2 i (inside i iΩ) a ((cut.2 i a).mp ia).2⟩
  have uinc : M.IsIncreasingOrdinalSequence I U Ω := ⟨uord,fun i iΩ j jΩ ij a b ia jb =>
    inc.2 i (inside i iΩ) j (inside j jΩ) ij a b ((cut.2 i a).mp ia).2 ((cut.2 j b).mp jb).2⟩
  have ucont : M.IsContinuousOrdinalSequence I U Ω := by
    refine ⟨uord,?_⟩
    intro i iΩ a ⟨il,ia⟩
    obtain_dep ⟨V,B,res,rg,un⟩ := cont.2 i (inside i iΩ) a ⟨il,((cut.2 i a).mp ia).2⟩
    refine ⟨V,B,⟨res.1,fun j y => ?_⟩,rg,un⟩
    exact (res.2 j y).trans ⟨fun ⟨ji,jy⟩ => ⟨ji,(cut.2 j y).mpr ⟨lim.1.transitive i iΩ j ji,jy⟩⟩,
      fun ⟨ji,jy⟩ => ⟨ji,((cut.2 j y).mp jy).2⟩⟩
  have bound i a (ia : Rd_entry_d i a U) : M.mem a Ω := by
    obtain ⟨iΩ,ia⟩ := (cut.2 i a).mp ia
    obtain_dep ⟨_,r,zr,κa⟩ := (read i a).mp ia
    obtain_dep ⟨d,Y,S,id,yt,si⟩ := stage i (inside i iΩ)
    have aY := (diag.elementary z i r c X R d Y S zr zc id src.1 si.1).1.1.output_mem_of_pairMember κa
    exact co_critical_countable_l Z hΩ yt (count i d Y S iΩ id si) (inc.1.2 i (inside i iΩ) a ia) aY
  obtain_dep ⟨eq,cof⟩ := co_critical_omega_l Z hΩ lim uinc bound rng un
  obtain_dep ⟨D,rng',club⟩ := co_critical_club_l Z cof ucont
  have DC := Z.1.eq_of_same_members D C fun x => (rng' x).trans (rng x).symm
  obtain_dep ⟨_,p,zp,κb⟩ := (read Ω b).mp Ωb
  exact_pack ⟨F,U,C,p,cut,rng,DC ▸ club,cof,ucont,read,zp,eq ▸ κb,keep⟩

end YesMetaZFC.SetTheory.Pmax
