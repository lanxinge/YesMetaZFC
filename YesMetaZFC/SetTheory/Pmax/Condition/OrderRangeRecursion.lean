import YesMetaZFC.SetTheory.Pmax.Condition.OrderTransport
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryContinuity

/-! # 加强模型内部收集整个末像历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

section
variable (K : M.Models KP)

/-- 第 i 行的值只查阅更早的末像成员。后继用临界点求值，极限取并。 -/
set_predicate Co_range_value_d / co_range_value_m (W Θ z B G i y) in M using K, K.1 :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ y ∈ B) ∨
    (∃ j ∈ i, KP.succ0_sat_l(i,j) ∧ ∃ κ ∈ Θ,
      (∀ x ∈ Θ, x ∈ κ ↔ rd_entry0_sat_l(j,x,G)) ∧
      ∃ f ∈ W, rd_entry0_sat_l(j,f,G) ∧ (∃ A ∈ W, fn0_sat_l(Θ,A,f)) ∧ rd_entry0_sat_l(κ,y,f)) ∨
    (KP.limit0_sat_l(i) ∧ ∃ j ∈ i, rd_entry0_sat_l(j,y,G))⟫

theorem co_range_value_delta_l {n} (W Θ z B G i y : Term n) :
    (co_range_value_m W Θ z B G i y).IsDelta0 :=
  .disj (.conj (.atom ..) (.mem ..)) (.disj
    (.existsMem _ (.conj (KP.succ0_delta_l ..) (.existsMem _
      (.conj (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..)))
        (.existsMem _ (.conj (rd_entry0_delta_l ..)
          (.conj (.existsMem _ (fn0_delta_l ..)) (rd_entry0_delta_l ..))))))))
    (.conj (KP.limit0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..))))

/-- 历史表用 `(i,y)` 记录 y 属于第 i 个末像，所有检查都有界。 -/
set_predicate Co_range_prefix_d / co_range_prefix_m (W Θ z B α G) in M using K, K.1 :=
  ⟪(∀ p ∈ G, ∃ i ∈ α, ∃ y ∈ W, kpair0_sat_l(p,i,y)) ∧
    ∀ i ∈ α, ∀ y ∈ W, rd_entry0_sat_l(i,y,G) ↔ Co_range_value_d(W,Θ,z,B,G,i,y)⟫

theorem co_range_prefix_delta_l {n} (W Θ z B α G : Term n) :
    (co_range_prefix_m W Θ z B α G).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (co_range_value_delta_l ..))))

private theorem co_range_value_congr_l {W Θ z B G H i y : M.Domain}
    (sub : M.MemberSubset Θ W) (yW : M.mem y W)
    (past : ∀ j, M.mem j i → ∀ x, M.mem x W → (Rd_entry_d j x G ↔ Rd_entry_d j x H)) :
    Co_range_value_d W Θ z B G i y ↔ Co_range_value_d W Θ z B H i y :=
  or_congr Iff.rfl (or_congr (exists_congr fun j => and_congr_right fun ji =>
    and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr (forall_congr' fun x => forall_congr' fun xΘ => iff_congr Iff.rfl (past j ji x (sub x xΘ)))
        (exists_congr fun f => and_congr_right fun fW => and_congr (past j ji f fW) Iff.rfl))
    (and_congr_right fun _ => exists_congr fun j => and_congr_right fun ji => past j ji y yW))

end

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

include Z in
/-- 两份用同一根和末载体验证的前缀在其公共阶段逐项相同。 -/
private theorem co_range_prefix_agree_l {W Θ z B α β G H : M.Domain}
    (sub : M.MemberSubset Θ W) (ob : M.IsOrdinal β) (ba : M.MemberSubset β α)
    (g : Co_range_prefix_d W Θ z B β G) (h : Co_range_prefix_d W Θ z B α H) :
    ∀ i, M.mem i β → ∀ y, M.mem y W → (Rd_entry_d i y G ↔ Rd_entry_d i y H) := by
  let ρ : Env M 4 := ⟨fun n => [β,W,G,H].get n,fun _ => z⟩
  let φ : UnarySchema 4 := {
    code := closedₛ .imp (.mem .newest (.bound 1)) (Formula.forallMem (.bound 2)
      (.iff (rd_entry0_m (.bound 1) .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 5)))) }
  have sat i : φ.denote ρ i ↔
      ∀ _ : M.mem i β, ∀ y, M.mem y W → (Rd_entry_d i y G ↔ Rd_entry_d i y H) := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,rd_entry0_sat_l Z.1]
    rfl
  intro i
  apply (sat i).mp (ZF.mem_ind_l M Z I φ ρ ?_ i)
  intro j ih
  apply (sat j).mpr
  intro jβ y yW
  exact (g.2 j jβ y yW).trans
    ((co_range_value_congr_l sub yW (fun t tj =>
      (sat t).mp (ih t tj) (ob.transitive j jβ t tj))).trans (h.2 j (ba j jβ) y yW).symm)

/-- 只要根像、末载体和阶段序数在加强模型中，实际验证过的全部末像历史也在其中。
    每一轮对严格前缀做有界收集，再在同一阶段与末载体的乘积上分离。
    收集对象是关系图，无需加强模型对末载体拥有幂集。 -/
theorem co_range_history_inside_l {W Θ z B α H e E L : M.Domain}
    (ord : M.IsOrdinal α) (sub : M.MemberSubset Θ W)
    (whole : Co_range_prefix_d W Θ z B α H)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (wE : M.mem W E) (θE : M.mem Θ E) (zE : M.mem z E) (bE : M.mem B E) (αE : M.mem α E) :
    M.mem H E := by
  let N := smdl_structure_l I (R := L) srcE.1.2.1
  let w : N.Domain := ⟨W,wE⟩
  let θ : N.Domain := ⟨Θ,θE⟩
  let o : N.Domain := ⟨z,zE⟩
  let b : N.Domain := ⟨B,bE⟩
  let ρ : Env N 4 := ⟨fun i => [w,θ,o,b].get i,fun _ => o⟩
  let ψ : Delta0BinarySchema 4 := {
    code := closedₛ co_range_prefix_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ co_range_prefix_delta_l .. }
  have native (i g : N.Domain) : ψ.toBinarySchema.denote ρ i g ↔ Co_range_prefix_d W Θ z B i.val g.val := by
    apply (BinarySchema.denote_iff ψ.toBinarySchema ρ i g).trans
    apply (smem_delta_image_l I srcE trE ψ.delta0 ((ρ.push i).push g)).trans
    simp only [ψ, schema_read]
    exact co_range_prefix_sat_l kp (image_env_l Subtype.val ((ρ.push i).push g)) ..
  let ξ : Env M 6 := ⟨fun i => [E,α,W,Θ,z,B].get i,fun _ => z⟩
  let χ : UnarySchema 6 := {
    code := closedₛ .imp (KP.ord0_m .newest) (.imp (Formula.subset .newest (.bound 2))
      (.imp (.mem .newest (.bound 1)) (Formula.existsMem (.bound 1)
        (co_range_prefix_m (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest)))) }
  have sat i : χ.denote ξ i ↔ M.IsOrdinal i → M.MemberSubset i α → M.mem i E →
      ∃ g, M.mem g E ∧ Co_range_prefix_d W Θ z B i g := by
    simp only [χ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_existsMem_iff,KP.ord0_sat_l kp,co_range_prefix_sat_l kp]
    rfl
  obtain_dep ⟨P,prod⟩ := rd_fun_exists_l kp .prod α W W
  have pE := il_kp_rudimentary_l Z srcE trE kE .prod α W W αE wE wE P prod
  have mem := smem_member_l I srcE.1 srcE.2
  have collectAll : ∀ i, χ.denote ξ i := ZF.mem_ind_l M Z I χ ξ (fun i ih => (sat i).mpr (by
    intro oi iα iE
    let a : N.Domain := ⟨i,iE⟩
    obtain ⟨U,collect⟩ := KP.collection_exists_d kE ψ ρ a (by
      intro j hj
      have ji := (mem j a).mp hj
      obtain_dep ⟨g,gE,h⟩ := (sat j.val).mp (ih j.val ji) (oi.mem ji)
        (fun x xj => iα x (oi.transitive j.val ji x xj)) j.property
      exact ⟨⟨g,gE⟩,(native j ⟨g,gE⟩).mpr h⟩)
    have gathered j (ji : M.mem j i) : ∃ g, M.mem g U.val ∧ Co_range_prefix_d W Θ z B j g := by
      let j₀ : N.Domain := ⟨j,trE i iE j ji⟩
      obtain_dep ⟨g,gu,h⟩ := collect j₀ ((mem j₀ a).mpr ji)
      exact ⟨g.val,(mem g U).mp gu,(native j₀ g).mp h⟩
    let δ : Delta0UnarySchema 6 := {
      code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
        (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (Formula.existsMem (.bound 8)
          (.conj (co_range_prefix_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 2) .newest)
            (co_range_value_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest (.bound 2) (.bound 1))))))
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _
        (.conj (co_range_prefix_delta_l ..) (co_range_value_delta_l ..))))) }
    let η : Env M 6 := ⟨fun n => [i,W,Θ,z,B,U.val].get n,fun _ => z⟩
    have read p : δ.toUnarySchema.denote η p ↔ ∃ j, M.mem j i ∧ ∃ y, M.mem y W ∧ KPair_d M p j y ∧
        ∃ g, M.mem g U.val ∧ Co_range_prefix_d W Θ z B j g ∧ Co_range_value_d W Θ z B g j y := by
      simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
        kpair0_sat_l Z.1,co_range_prefix_sat_l kp,co_range_value_sat_l kp]
      rfl
    obtain_dep ⟨F,fE,cut⟩ := il_delta_separate_l Z srcE trE kE δ η
      (Fin.cases iE (Fin.cases wE (Fin.cases θE (Fin.cases zE (Fin.cases bE
        (Fin.cases U.property (fun n => Fin.elim0 n))))))) pE
    have val {j g y} (ji : M.mem j i) (yW : M.mem y W) (h : Co_range_prefix_d W Θ z B j g) :
        Co_range_value_d W Θ z B g j y ↔ Rd_entry_d j y H :=
      (co_range_value_congr_l sub yW (co_range_prefix_agree_l Z sub (oi.mem ji)
        (fun t tj => iα t (oi.transitive j ji t tj)) h whole)).trans (whole.2 j (iα j ji) y yW).symm
    have agrees j (ji : M.mem j i) y (yW : M.mem y W) : Rd_entry_d j y F ↔ Rd_entry_d j y H := by
      constructor
      · rintro ⟨p,hp,pF⟩
        obtain_dep ⟨j',j'i,y',y'W,hp',g,_,h,hv⟩ := (read p).mp ((cut p).mp pF).2
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp' hp
        exact (val ji yW h).mp hv
      · intro jy
        obtain_dep ⟨g,gU,h⟩ := gathered j ji
        obtain_dep ⟨p,hp⟩ := (I).total j y
        exact ⟨p,hp,(cut p).mpr ⟨(prod p).mpr ⟨j,y,iα j ji,yW,hp⟩,
          (read p).mpr ⟨j,ji,y,yW,hp,g,gU,h,(val ji yW h).mpr jy⟩⟩⟩
    refine ⟨F,fE,fun p pF => ?_,fun j ji y yW => ?_⟩
    · obtain_dep ⟨j,ji,y,yW,hp,_⟩ := (read p).mp ((cut p).mp pF).2
      exact ⟨j,ji,y,yW,hp⟩
    · exact (agrees j ji y yW).trans ((whole.2 j (iα j ji) y yW).trans
        (co_range_value_congr_l sub yW (fun t tj => agrees t (oi.transitive j ji t tj))).symm)))
  obtain_dep ⟨F,fE,h⟩ := (sat α).mp (collectAll α) ord (fun _ x => x) αE
  have agrees := co_range_prefix_agree_l Z sub ord (fun _ x => x) h whole
  have eq : F = H := Z.1.eq_of_same_members F H fun p => ⟨fun pF => by
    obtain_dep ⟨j,jα,y,yW,jy⟩ := h.1 p pF
    obtain_dep ⟨q,qjy,qH⟩ := (agrees j jα y yW).mp ⟨p,jy,pF⟩
    exact kpair_unique_l M Z.1 qjy jy ▸ qH,fun pH => by
    obtain_dep ⟨j,jα,y,yW,jy⟩ := whole.1 p pH
    obtain_dep ⟨q,qjy,qF⟩ := (agrees j jα y yW).mpr ⟨p,jy,pH⟩
    exact kpair_unique_l M Z.1 qjy jy ▸ qF⟩
  exact eq ▸ fE

/-- 从一份实际传递迭代和原根末箭头，在加强模型内得到全长末像表。 -/
theorem co_strength_range_history_l {ω α T Q G z c X R κ J P H l b W V j Θ e E L : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G) (hα : M.SuccessorOf α l)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (lb : Rd_entry_d l b Q) (trW : M.TransitiveSet W) (last : Smem_d I b W V)
    (zj : It_map_d G z l j) (κΘ : Rd_entry_d κ Θ j)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (wE : M.mem W E) (jE : M.mem j E) :
    M.mem α E ∧ ∃ A, M.mem A E ∧ ∀ i y, Rd_entry_d i y A ↔
      M.mem i α ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f := by
  have lα := hα.predecessor_mem
  have zα := (diag.model_domain z).mpr ⟨c,zc⟩
  have oα := diag.order.ordinal
  have jm := diag.elementary z l j c X R b W V zj zc lb root.model.1 last.1
  have θW := jm.1.1.output_mem_of_pairMember κΘ
  have tailOf {i} (iα : M.mem i α) : ∃ f, It_map_d G i l f := by
    rcases (hα i).mp iα with il | eq
    · exact diag.map_l Z (linear i l lα il)
    · have e := Z.1.eq_of_same_members i l eq
      exact diag.map_l Z (e.symm ▸ diag.order.refl l lα)
  have inLast {i f x y} (iα : M.mem i α) (hf : It_map_d G i l f) (hy : Rd_entry_d x y f) : M.mem y W := by
    obtain_dep ⟨d,D,S,id,sd⟩ := diag.model_l Z iα
    exact (diag.elementary i l f d D S b W V hf id lb sd last.1).1.1.output_mem_of_pairMember hy
  obtain_dep ⟨B,rb⟩ := rd_fun_exists_l kp .range j j j
  obtain_dep ⟨U,prod⟩ := rd_fun_exists_l kp .prod α W W
  let ρ : Env M 4 := ⟨fun q => [α,W,G,l].get q,fun _ => l⟩
  let φ : UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (.existsE (.existsE
        (.conj (it_map_m (.bound 7) (.bound 3) (.bound 8) (.bound 1))
          (rd_entry0_m .newest (.bound 2) (.bound 1))))))) }
  have sat p : φ.denote ρ p ↔ ∃ i, M.mem i α ∧ ∃ y, M.mem y W ∧ KPair_d M p i y ∧
      ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l Z.1,it_map_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨A,cut⟩ := ZF.separation_exists_d Z φ ρ U
  have read i y : Rd_entry_d i y A ↔ M.mem i α ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f := by
    constructor
    · rintro ⟨p,hp,pA⟩
      obtain_dep ⟨i',i'α,y',_,code,hit⟩ := (sat p).mp ((cut p).mp pA).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code hp
      exact ⟨i'α,hit⟩
    · rintro ⟨iα,f,x,hf,xy⟩
      obtain_dep ⟨p,hp⟩ := (I).total i y
      have yW := inLast iα hf xy
      exact ⟨p,hp,(cut p).mpr ⟨(prod p).mpr ⟨i,y,iα,yW,hp⟩,(sat p).mpr ⟨i,iα,y,yW,hp,f,x,hf,xy⟩⟩⟩
  have atTail {i f} (hf : It_map_d G i l f) y : Rd_entry_d i y A ↔ ∃ x, Rd_entry_d x y f := by
    constructor
    · intro h
      obtain_dep ⟨_,g,x,hg,xy⟩ := (read i y).mp h
      exact ⟨x,(diag.map_unique_l Z hg hf) ▸ xy⟩
    · rintro ⟨x,xy⟩
      exact (read i y).mpr ⟨(diag.order.bound i l (diag.map_bound_l Z hf)).1,f,x,hf,xy⟩
  have base y : Rd_entry_d z y A ↔ M.mem y B := (atTail zj y).trans (rb y).symm
  have limit {i} (iα : M.mem i α) (lim : M.IsLimitOrdinal i) y :
      Rd_entry_d i y A ↔ ∃ t, M.mem t i ∧ Rd_entry_d t y A := by
    obtain_dep ⟨d,D,S,id,sd⟩ := diag.model_l Z iα
    obtain_dep ⟨f,hf⟩ := tailOf iα
    exact (atTail hf y).trans ((co_strength_limit_image_l Z diag linear limits iα lim id sd lb last.1 hf y).trans
      (exists_congr fun t => and_congr_right fun ti =>
        (and_iff_right (oα.transitive i iα t ti)).symm.trans (read t y).symm))
  obtain_dep ⟨F,inc,trace,fix⟩ := co_history_regular_l Z hw diag linear zero zc root stage steps limits
  have Θord := inc.1.2 l lα Θ ((trace l Θ).mpr ⟨lα,j,zj,κΘ⟩)
  have successor {i t} (iα : M.mem i α) (si : M.SuccessorOf i t) y :
      Rd_entry_d i y A ↔ ∃ u, M.mem u Θ ∧ (∀ x, M.mem x Θ → (M.mem x u ↔ Rd_entry_d t x A)) ∧
        ∃ f, M.mem f W ∧ Rd_entry_d t f A ∧ (∃ B, M.mem B W ∧ Fn0_d Θ B f) ∧ Rd_entry_d u y f := by
    have ti := si.predecessor_mem
    have tα := oα.transitive i iα t ti
    obtain_dep ⟨d,D,S,td,trD,sd⟩ := stage t tα
    obtain_dep ⟨a,Y,T',ia,trY,sy⟩ := stage i iα
    obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear zero zα tα
    obtain_dep ⟨u,J',P',κu,jJ,pP,row⟩ := root.image_l Z hw trD sd
      (diag.elementary z t p c X R d D S zp zc td root.model.1 sd.1)
    obtain_dep ⟨g,tg⟩ := diag.map_l Z (linear t i iα ti)
    obtain_dep ⟨r,tr⟩ := tailOf tα
    obtain_dep ⟨s,is⟩ := tailOf iα
    have tm := diag.elementary t l r d D S b W V tr td lb sd.1 last.1
    have sm := diag.elementary i l s a Y T' b W V is ia lb sy.1 last.1
    have gm := diag.elementary t i g d D S a Y T' tg td ia sd.1 sy.1
    have comp : It_comp_d g s r := ⟨tm.1.1.1.1,fun x y => ⟨fun xy => by
      obtain_dep ⟨v,vY,xv⟩ := gm.1.1.2.2 x (tm.1.1.input_mem_of_pairMember xy)
      obtain_dep ⟨w,_,vw⟩ := sm.1.1.2.2 v vY
      exact ⟨v,xv,(tm.1.1.1.2 x w y (diag.comp t i l g s r tg is tr x v w xv vw) xy) ▸ vw⟩,
      fun ⟨v,xv,vy⟩ => diag.comp t i l g s r tg is tr x v y xv vy⟩⟩
    have ut := (trace t u).mpr ⟨tα,p,zp,κu⟩
    obtain_dep ⟨U,_,step⟩ := steps.2 i t iα si
    have cert := step p u J' d D S a Y T' g zp κu jJ td sd.1 ia sy.1 tg
    obtain_dep ⟨v,vY,uv⟩ := gm.1.1.2.2 u row.kappa_mem
    obtain_dep ⟨q,zq⟩ := il_root_map_l Z diag linear zero zα iα
    have vi := (trace i v).mpr ⟨iα,q,zq,diag.comp z t i p g q zp tg zq κ u v κu uv⟩
    obtain_dep ⟨v',uv',lt,_,_,_⟩ := co_succ_seed_l Z hw trD sd row.kp row.kappa_mem row.power_mem row.ideal_mem
      row.limit row.theory row.power row.bounded row.ideal row.normal trY sy cert
    have us := fix i l s v u is vi ((gm.1.1.1.2 u v' v uv' uv) ▸ lt)
    obtain_dep ⟨w,_,uw⟩ := tm.1.1.2.2 u row.kappa_mem
    have uΘ : Rd_entry_d u Θ r := (jm.1.1.1.2 κ w Θ (diag.comp z t l p r j zp tr zj κ u w κu uw) κΘ) ▸ uw
    obtain_dep ⟨C,rC⟩ := rd_fun_exists_l kp .range r r r
    obtain_dep ⟨V',sV⟩ := rd_fun_exists_l kp .range s s s
    obtain_dep ⟨ltΘ,initial,eval⟩ := co_strength_image_next_l Z hw row trY sy cert trW last sm us comp uΘ
      (fun x xu => fix t l r u x tr ut xu) rC sV
    have initial' x (xΘ : M.mem x Θ) : M.mem x u ↔ Rd_entry_d t x A :=
      (initial x).trans (((and_iff_left xΘ).trans (rC x)).trans (atTail tr x).symm)
    have funVal : Rd_entry_d i y A ↔ ∃ f, M.mem f W ∧ Rd_entry_d t f A ∧
        (∃ B, M.mem B W ∧ Fn0_d Θ B f) ∧ Rd_entry_d u y f := by
      have tailRange : M.IsRangeOf I V' s := sV
      refine (atTail is y).trans ((tailRange y).symm.trans ((eval y).trans ?_))
      exact ⟨fun ⟨f,fC,⟨fW,B,bW,ff⟩,fy⟩ => ⟨f,fW,(atTail tr f).mpr ((rC f).mp fC),⟨B,bW,ff⟩,fy⟩,
        fun ⟨f,fW,tf,⟨B,bW,ff⟩,fy⟩ => ⟨f,(rC f).mpr ((atTail tr f).mp tf),⟨fW,B,bW,ff⟩,fy⟩⟩
    exact ⟨fun h => ⟨u,ltΘ,initial',(funVal.mp h)⟩,fun ⟨x,xΘ,h,ev⟩ => by
      have eq : x = u := Z.1.eq_of_same_members x u (fun z => ⟨fun zx =>
        (initial' z (Θord.transitive x xΘ z zx)).mpr ((h z (Θord.transitive x xΘ z zx)).mp zx),
        fun zu => (h z (Θord.transitive u ltΘ z zu)).mpr ((initial' z (Θord.transitive u ltΘ z zu)).mp zu)⟩)
      exact funVal.mpr (eq ▸ ev)⟩
  have whole : Co_range_prefix_d W Θ z B α A := by
    refine ⟨fun p pa => ?_,fun i iα y _ => ⟨?_,?_⟩⟩
    · obtain_dep ⟨i,iα,y,yW,hp,_⟩ := (sat p).mp ((cut p).mp pa).2
      exact ⟨i,iα,y,yW,hp⟩
    · intro iy
      rcases (oα.mem iα).classify Z.1 with empty | ⟨t,_,si⟩ | lim
      · have eq := Z.1.eq_of_same_members i z (fun x => iff_of_false (empty x) (zero x))
        exact .inl ⟨eq,(base y).mp (eq ▸ iy)⟩
      · exact .inr (.inl ⟨t,si.predecessor_mem,si,(successor iα si y).mp iy⟩)
      · exact .inr (.inr ⟨lim,(limit iα lim y).mp iy⟩)
    · rintro (⟨rfl,by₀⟩ | ⟨t,_,si,h⟩ | ⟨lim,h⟩)
      · exact (base y).mpr by₀
      · exact (successor iα si y).mpr h
      · exact (limit iα lim y).mpr h
  have θE := trE W wE Θ θW
  have lE : M.mem l E := by
    rcases (oα.mem lα).trichotomy Z.1 Θord (KP.difference_exists_d kp) (KP.intersection_exists_d kp l Θ) with eq | lt | gt
    · exact (Z.1.eq_of_same_members l Θ eq).symm ▸ θE
    · exact trE Θ θE l lt
    · exact (co_critical_index_l Z inc ((trace l Θ).mpr ⟨lα,j,zj,κΘ⟩) gt).elim
  let N := smdl_structure_l I (R := L) srcE.1.2.1
  let l₀ : N.Domain := ⟨l,lE⟩
  obtain_dep ⟨s,hs⟩ := KP.exists_insert kE l₀ l₀
  have mem := smem_member_l I srcE.1 srcE.2
  have ah : M.SuccessorOf s.val l := by
    intro x
    constructor
    · intro xs
      let x₀ : N.Domain := ⟨x,trE s.val s.property x xs⟩
      exact ((hs x₀).mp ((mem x₀ s).mpr xs)).imp ((mem x₀ l₀).mp)
        (fun h => by
          have eq : x = l := congrArg (Subtype.val : N.Domain → M.Domain) h
          subst x
          exact fun _ => Iff.rfl)
    · rintro (xl | eq)
      · let x₀ : N.Domain := ⟨x,trE l lE x xl⟩
        exact (mem x₀ s).mp ((hs x₀).mpr (.inl ((mem x₀ l₀).mpr xl)))
      · exact (Z.1.eq_of_same_members x l eq).symm ▸ (mem l₀ s).mp ((hs l₀).mpr (.inr rfl))
  have αE := (Structure.SuccessorOf.eq Z.1 ah hα) ▸ s.property
  have bE := il_kp_rudimentary_l Z srcE trE kE .range j j j jE jE jE B rb
  exact ⟨αE,A,co_range_history_inside_l Z oα (trW Θ θW) whole trE srcE kE wE
    θE (trE α αE z zα) bE αE,read⟩

/-- 从全长末像表切出给定行，取回该行的原传递载体及到同一末模型的原箭头。 -/
theorem co_strength_range_table_row_l {ω α T Q G i l a Y S b W V f A e E L : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (ia : Rd_entry_d i a Q) (trY : M.TransitiveSet Y) (row : Smem_d I a Y S)
    (lb : Rd_entry_d l b Q) (last : Smem_d I b W V) (is : It_map_d G i l f)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (core : (smdl_structure_l I (R := L) srcE.1.2.1).Models Co_zf_core_d)
    (iE : M.mem i E) (wE : M.mem W E) (aE : M.mem A E)
    (read : ∀ j y, Rd_entry_d j y A ↔ M.mem j α ∧ ∃ g x, It_map_d G j l g ∧ Rd_entry_d x y g) :
    M.mem Y E ∧ M.mem f E := by
  have tail := diag.elementary i l f a Y S b W V is ia lb row.1 last.1
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases i (fun _ => A),fun _ => A⟩
  obtain_dep ⟨C,cE,cut⟩ := il_delta_separate_l Z srcE trE kE φ ρ
    (Fin.cases iE (Fin.cases aE (fun n => Fin.elim0 n))) wE
  have range : M.IsRangeOf I C f := by
    intro y
    have eq : φ.toUnarySchema.denote ρ y ↔ Rd_entry_d i y A := readₛ rd_entry0_sat_l Z.1 ..
    constructor
    · intro yC
      obtain_dep ⟨_,g,x,ig,xy⟩ := (read i y).mp (eq.mp ((cut y).mp yC).2)
      exact ⟨x,(diag.map_unique_l Z ig is) ▸ xy⟩
    · rintro ⟨x,xy⟩
      exact (cut y).mpr ⟨tail.1.1.output_mem_of_pairMember xy,eq.mpr ((read i y).mpr
        ⟨(diag.order.bound i l (diag.map_bound_l Z is)).1,f,x,is,xy⟩)⟩
  obtain_dep ⟨yE,fE,_⟩ := co_strength_range_collapse_l Z hw trY row last tail trE srcE kE
    (Co_zf_core_d.separates_l core) cE range
  exact ⟨yE,fE⟩

/-- 从根末腿及末载体，恢复全长末像表及各阶段的原载体、原末腿和原后继滤子。 -/
theorem co_strength_history_data_inside_l {ω α T Q G z c X R κ J P H l b W V j Θ e E L : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G) (hα : M.SuccessorOf α l)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (lb : Rd_entry_d l b Q) (trW : M.TransitiveSet W) (last : Smem_d I b W V)
    (zj : It_map_d G z l j) (κΘ : Rd_entry_d κ Θ j)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (core : (smdl_structure_l I (R := L) srcE.1.2.1).Models Co_zf_core_d)
    (wE : M.mem W E) (jE : M.mem j E) :
    M.mem α E ∧ ∃ A, M.mem A E ∧
      (∀ i y, Rd_entry_d i y A ↔ M.mem i α ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f) ∧
      (∀ i a Y S f, Rd_entry_d i a Q → M.TransitiveSet Y → Smem_d I a Y S →
        It_map_d G i l f → M.mem Y E ∧ M.mem f E) ∧
      ∀ i k U, M.mem i α → M.SuccessorOf i k → Rd_entry_d i U H → M.mem U E := by
  obtain_dep ⟨αE,A,aE,read⟩ := co_strength_range_history_l Z hw diag hα linear zero zc root
    stage steps limits lb trW last zj κΘ trE srcE kE wE jE
  have recover i a Y S f (ia : Rd_entry_d i a Q) (tr : M.TransitiveSet Y) (row : Smem_d I a Y S)
      (is : It_map_d G i l f) : M.mem Y E ∧ M.mem f E := by
    have iα := (diag.order.bound i l (diag.map_bound_l Z is)).1
    exact co_strength_range_table_row_l Z hw diag ia tr row lb last is trE srcE kE core (trE α αE i iα) wE aE read
  refine_pack ⟨αE,A,aE,read,recover,fun i k U iα sk iu => ?_⟩
  have kα := diag.order.ordinal.transitive i iα k sk.predecessor_mem
  have zα := (diag.model_domain z).mpr ⟨c,zc⟩
  have ik : Rd_entry_d i l T := by
    rcases (hα i).mp iα with il | eq
    · exact linear i l hα.predecessor_mem il
    · exact (Z.1.eq_of_same_members i l eq).symm ▸ diag.order.refl l hα.predecessor_mem
  have ki := linear k i iα sk.predecessor_mem
  obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear zero zα kα
  obtain_dep ⟨r,kr⟩ := diag.map_l Z (diag.order.trans k i l ki ik)
  obtain_dep ⟨a,Y,S,ka,trY,row⟩ := stage k kα
  obtain_dep ⟨u,_,P',κu,_,pP,params⟩ := root.image_l Z hw trY row
    (diag.elementary z k p c X R a Y S zp zc ka root.model.1 row.1)
  obtain_dep ⟨yE,rE⟩ := recover k a Y S r ka trY row kr
  obtain_dep ⟨U',iu',uE⟩ := co_history_filter_inside_l Z hw diag linear zero zc root stage steps limits
    sk zp kr ki ik κu pP lb last.1 trE srcE kE wE rE
    (trE Y yE u params.kappa_mem) (trE Y yE P' params.power_mem)
  exact (steps.1.2 i U' U iu' iu) ▸ uE

end YesMetaZFC.SetTheory.Pmax
