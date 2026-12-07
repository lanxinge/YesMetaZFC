import YesMetaZFC.SetTheory.Pmax.Closure.GenericTerminalRank
import YesMetaZFC.SetTheory.Pmax.Closure.HistoryImage
import YesMetaZFC.SetTheory.Pmax.Condition.OrderAbsolute
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionAbsolute

section _merged_0_GenericConeCompare
/-! # 同一共尾标记上的传递末行比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Co_cone_shared_d / co_cone_shared_m (B C D x y) in M using Z.1 :=
  ⟪∃ i ∈ B, ∃ f, ∃ g, ∃ u, rd_entry0_sat_l(i,f,C) ∧ rd_entry0_sat_l(i,g,D) ∧
    rd_entry0_sat_l(u,x,f) ∧ rd_entry0_sat_l(u,y,g)⟫

private set_predicate Co_cone_fixed_d / co_cone_fixed_m (B C D x) in M using Z.1 :=
  ⟪∀ y, co_cone_shared_sat_l(B,C,D,x,y) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

/-- 共尾标记行中的实际包含与过渡图限制迫使两份传递极限在共同代表上逐点相等。 -/
theorem co_cone_shared_fixed_l
    {ω Ω B T Q F T' Q' F' d X R e Y S C D : M.Domain}
    (hw : M.IsOmega ω) (p : It_diagram_d I ω Ω T Q F) (q : It_diagram_d I ω Ω T' Q' F')
    (pLin : ∀ i j, M.mem j Ω → M.mem i j → Rd_entry_d i j T)
    (qLin : ∀ i j, M.mem j Ω → M.mem i j → Rd_entry_d i j T')
    (cp : It_cone_d I ω Ω Q F d X R C) (cq : It_cone_d I ω Ω Q' F' e Y S D)
    (sx : Smem_d I d X R) (sy : Smem_d I e Y S) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (sub : M.MemberSubset B Ω)
    (cof : ∀ i, M.mem i Ω → ∃ k, M.mem k B ∧ M.mem i k)
    (nested : ∀ i, M.mem i B → ∀ c U L c' V W, Rd_entry_d i c Q → Rd_entry_d i c' Q' →
      Smdl_d I c U L → Smdl_d I c' V W → M.TransitiveSet U ∧ Smem_d I c U L ∧
        Smem_d I c' V W ∧ M.MemberSubset U V)
    (join : ∀ i j, M.mem i B → M.mem j B →
      ∃ k, M.mem k B ∧ ∃ f g f' g', It_map_d F i k f ∧ It_map_d F j k g ∧
        It_map_d F' i k f' ∧ It_map_d F' j k g' ∧
        (∀ x y, Rd_entry_d x y f → Rd_entry_d x y f') ∧ (∀ x y, Rd_entry_d x y g → Rd_entry_d x y g')) :
    M.MemberSubset X Y ∧
    (∀ i, M.mem i B → ∀ f g u x y, Rd_entry_d i f C → Rd_entry_d i g D →
      Rd_entry_d u x f → Rd_entry_d u y g → x = y) ∧
    (∀ x, M.mem x X → ∃ i, M.mem i B ∧ ∃ f a, Rd_entry_d i f C ∧ Rd_entry_d a x f) ∧
    ∀ y, M.mem y Y → ∃ i, M.mem i B ∧ ∃ f a, Rd_entry_d i f D ∧ Rd_entry_d a y f := by
  have shift {T Q F d X R C i k f u v a x : M.Domain}
      (dia : It_diagram_d I ω Ω T Q F) (cone : It_cone_d I ω Ω Q F d X R C)
      (ik : It_map_d F i k f) (iu : Rd_entry_d i u C) (kv : Rd_entry_d k v C)
      (ax : Rd_entry_d a x u) : ∃ b, Rd_entry_d a b f ∧ Rd_entry_d b x v := by
    obtain ⟨iΩ,kΩ⟩ := dia.order.bound i k (dia.map_bound_l Z ik)
    obtain_dep ⟨c,U,L,ic,sm⟩ := dia.model_l Z iΩ
    obtain_dep ⟨e,V,W,ke,sn⟩ := dia.model_l Z kΩ
    have start := cone.elementary i u c U L iu ic sm
    have mid := dia.elementary i k f c U L e V W ik ic ke sm sn
    have end₀ := cone.elementary k v e V W kv ke sn
    obtain_dep ⟨b,bV,ab⟩ := mid.1.1.2.2 a (start.1.1.input_mem_of_pairMember ax)
    obtain_dep ⟨x',_,bx⟩ := end₀.1.1.2.2 b bV
    exact ⟨b,ab,start.1.1.1.2 a x' x (cone.commute i k f u v ik iu kv a b x' ab bx) ax ▸ bx⟩
  have cover {T Q F d X R C : M.Domain}
      (dia : It_diagram_d I ω Ω T Q F)
      (lin : ∀ i j, M.mem j Ω → M.mem i j → Rd_entry_d i j T)
      (cone : It_cone_d I ω Ω Q F d X R C) {x} (hx : M.mem x X) :
      ∃ k, M.mem k B ∧ ∃ u a, Rd_entry_d k u C ∧ Rd_entry_d a x u := by
    obtain_dep ⟨i,u,a,iu,ax⟩ := cone.cover x hx
    obtain_dep ⟨k,kB,ik⟩ := cof i ((cone.domain i).mpr ⟨u,iu⟩)
    obtain_dep ⟨v,kv⟩ := (cone.domain k).mp (sub k kB)
    obtain_dep ⟨f,ifk⟩ := dia.map_l Z (lin i k (sub k kB) ik)
    obtain_dep ⟨b,_,bx⟩ := shift dia cone ifk iu kv ax
    exact_pack ⟨k,kB,v,b,kv,bx⟩
  have align {i k f g u v a x y P₀ Q₀}
      (pf : It_map_d F i k f) (qg : It_map_d F' i k g)
      (agree : ∀ x y, Rd_entry_d x y f → Rd_entry_d x y g)
      (iu : Rd_entry_d i u C) (iv : Rd_entry_d i v D)
      (kp : Rd_entry_d k P₀ C) (kq : Rd_entry_d k Q₀ D)
      (ax : Rd_entry_d a x u) (ay : Rd_entry_d a y v) :
      ∃ b, Rd_entry_d b x P₀ ∧ Rd_entry_d b y Q₀ := by
    obtain_dep ⟨b,ab,bx⟩ := shift p cp pf iu kp ax
    obtain_dep ⟨c,ac,cy⟩ := shift q cq qg iv kq ay
    obtain_dep ⟨d,U,L,id,m⟩ := q.model_l Z ((cq.domain i).mpr ⟨v,iv⟩)
    obtain_dep ⟨e,V,W,ke,n⟩ := q.model_l Z ((cq.domain k).mpr ⟨Q₀,kq⟩)
    have em := q.elementary i k g d U L e V W qg id ke m n
    exact ⟨b,bx,(em.1.1.1.2 a b c (agree a b ab) ac).symm ▸ cy⟩
  let ρ : Env M 3 := ⟨fun i => [D,C,B].get i,fun _ => B⟩
  let φ : UnarySchema 3 := {code := closedₛ co_cone_fixed_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat x : φ.denote ρ x ↔ ∀ y, Co_cone_shared_d B C D x y → x = y :=
    readₛ co_cone_fixed_sat_l Z Z (ρ.push x) ..
  have fixed x : ∀ y, Co_cone_shared_d B C D x y → x = y := by
    apply (sat x).mp (ZF.mem_ind_l M Z I φ ρ ?_ x)
    intro x ih
    apply (sat x).mpr
    rintro y ⟨i,iB,u,v,a,iu,iv,ax,ay⟩
    obtain_dep ⟨b,U,L,ib,m⟩ := q.model_l Z (sub i iB)
    have ym := (cq.elementary i v b U L iv ib m).1.1.output_mem_of_pairMember ay
    obtain_dep ⟨c,V,W,ic,n⟩ := p.model_l Z (sub i iB)
    have xm := (cp.elementary i u c V W iu ic n).1.1.output_mem_of_pairMember ax
    apply Z.1.eq_of_same_members x y
    intro z
    constructor
    · intro zx
      obtain_dep ⟨j,jB,u',a',ju',az⟩ := cover p pLin cp (tx x xm z zx)
      obtain_dep ⟨k,kB,f,g,f',g',ik,jk,ik',_,agree,_⟩ := join i j iB jB
      obtain ⟨P₀,kp⟩ := (cp.domain k).mp (sub k kB)
      obtain ⟨Q₀,kq⟩ := (cq.domain k).mp (sub k kB)
      obtain_dep ⟨a,ax,ay⟩ := align ik ik' agree iu iv kp kq ax ay
      obtain_dep ⟨b,_,bz⟩ := shift p cp jk ju' kp az
      obtain_dep ⟨c,U,L,kc,m⟩ := p.model_l Z (sub k kB)
      obtain_dep ⟨d,V,W,kd,n⟩ := q.model_l Z (sub k kB)
      obtain_dep ⟨_,sm,sn,uv⟩ := nested k kB c U L d V W kc kd m n
      have pm := cp.elementary k P₀ c U L kp kc m
      have qm := cq.elementary k Q₀ d V W kq kd n
      have ba := (Smap_d.member_l I Z hw sm sx pm bz ax).mpr zx
      obtain_dep ⟨w,_,bw⟩ := qm.1.1.2.2 b (uv _ (pm.1.1.input_mem_of_pairMember bz))
      have wy := (Smap_d.member_l I Z hw sn sy qm bw ay).mp ba
      exact ((sat z).mp (ih z zx) w ⟨k,kB,P₀,Q₀,b,kp,kq,bz,bw⟩).symm ▸ wy
    · intro zy
      obtain_dep ⟨j,jB,v',a',jv',az⟩ := cover q qLin cq (ty y ym z zy)
      obtain_dep ⟨k,kB,f,g,f',g',ik,_,ik',jk',agree,_⟩ := join i j iB jB
      obtain ⟨P₀,kp⟩ := (cp.domain k).mp (sub k kB)
      obtain ⟨Q₀,kq⟩ := (cq.domain k).mp (sub k kB)
      obtain_dep ⟨a,ax,ay⟩ := align ik ik' agree iu iv kp kq ax ay
      obtain_dep ⟨b,_,bz⟩ := shift q cq jk' jv' kq az
      obtain_dep ⟨c,U,L,kc,m⟩ := p.model_l Z (sub k kB)
      obtain_dep ⟨d,V,W,kd,n⟩ := q.model_l Z (sub k kB)
      obtain_dep ⟨tr,sm,sn,_⟩ := nested k kB c U L d V W kc kd m n
      have pm := cp.elementary k P₀ c U L kp kc m
      have qm := cq.elementary k Q₀ d V W kq kd n
      have ba := (Smap_d.member_l I Z hw sn sy qm bz ay).mpr zy
      obtain_dep ⟨w,_,bw⟩ := pm.1.1.2.2 b (tr _ (pm.1.1.input_mem_of_pairMember ax) _ ba)
      have wx := (Smap_d.member_l I Z hw sm sx pm bw ax).mp ba
      exact ((sat w).mp (ih w wx) z ⟨k,kB,P₀,Q₀,b,kp,kq,bw,bz⟩) ▸ wx
  refine ⟨?_,fun i iB f g u x y if₀ ig ux uy => fixed x y ⟨i,iB,f,g,u,if₀,ig,ux,uy⟩,
    fun _ => cover p pLin cp,fun _ => cover q qLin cq⟩
  intro x hx
  obtain_dep ⟨k,kB,f,a,kf,ax⟩ := cover p pLin cp hx
  obtain_dep ⟨g,kg⟩ := (cq.domain k).mp (sub k kB)
  obtain_dep ⟨c,U,L,kc,m⟩ := p.model_l Z (sub k kB)
  obtain_dep ⟨d,V,W,kd,n⟩ := q.model_l Z (sub k kB)
  obtain_dep ⟨_,_,_,uv⟩ := nested k kB c U L d V W kc kd m n
  obtain_dep ⟨y,hy,ay⟩ := (cq.elementary k g d V W kg kd n).1.1.2.2 a
    (uv _ ((cp.elementary k f c U L kf kc m).1.1.input_mem_of_pairMember ax))
  exact (fixed x y ⟨k,kB,f,g,a,kf,kg,ax,ay⟩).symm ▸ hy

end YesMetaZFC.SetTheory.Pmax
end _merged_0_GenericConeCompare

section _merged_1_GenericRootCompare
/-! # 同一实际泛型中不同根的末腿交换 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v s
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{s}}
variable (W : N.Models ZF) (ZE : E.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP ZE)

/-- 实际泛型中的根历史及其可读的全部计算数据。 -/
structure Co_generic_root_d (j : N.Domain → E.Domain) (G : N.Domain → Prop) (A : E.Domain)
    {ω Ω z p : N.Domain} (P : Co_pmax_condition_d W ω Ω z p) (T Q F H u Y : E.Domain) : Prop where
  history : Co_trans_history_d ZE (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val) (j Ω) T Q F H
  terminal : Co_generic_terminal_d ZE (j ω) (j Ω) (j z) (j P.c) (j P.k.val) (j P.J.val) Q F H u Y
  parameter : Rd_entry_d (j P.a.val) A u
  archives : ∀ q, ∀ U : Co_pmax_condition_d W ω Ω z q, Co_pmax_lt_d W P U →
    ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v
  prefixes : ∀ q, G q → ∀ U : Co_pmax_condition_d W ω Ω z q, Co_pmax_lt_d W P U →
    ∀ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v →
      ∀ i, E.mem i (j (v 1)) → Co_history_stage_same_d i (j (v 3)) Q (j (v 4)) F (j (v 5)) H
  markers : ∃ C, E.MemberSubset C (j Ω) ∧ (∀ i, E.mem i (j Ω) → ∃ k, E.mem k C ∧ E.mem i k) ∧
    ∀ k, E.mem k C ↔ ∃ q, G q ∧ ∃ U : Co_pmax_condition_d W ω Ω z q,
      Co_pmax_lt_d W P U ∧ j U.k.val = k
  directed : ∀ q r, G q → G r → ∀ U : Co_pmax_condition_d W ω Ω z q,
    ∀ V : Co_pmax_condition_d W ω Ω z r, ∃ s, G s ∧ ∃ S : Co_pmax_condition_d W ω Ω z s,
      Co_pmax_lt_d W U S ∧ Co_pmax_lt_d W V S

/-- 原严格加强的末腿随后经上方根的末腿，逐点得到同一下方根的末腿及末载体包含。 -/
theorem co_generic_root_compare_l (CM : M.Models ZFC)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, M.mem x (e a) ↔ ∃ b, N.mem b a ∧ e b = x)
    (j : N.Domain → E.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, E.mem x (j a) ↔ ∃ b, N.mem b a ∧ j b = x)
    {ω Ω z p q : N.Domain} (wf : WellFounded M.mem)
    (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω)) (ow : E.IsOmega (j ω))
    (hΩ' : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e Ω) (e ω))
    (zero : ∀ a, ¬ N.mem a z)
    (cover : ∀ x, Hmem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e Ω) x → ∃ a, e a = x)
    {G : N.Domain → Prop} {A T₀ Q₀ F₀ H₀ u₀ X T₁ Q₁ F₁ H₁ u₁ Y : E.Domain}
    (P : Co_pmax_condition_d W ω Ω z p) (Q : Co_pmax_condition_d W ω Ω z q)
    (gq : G q) (pq : Co_pmax_lt_d W P Q)
    (hp : Co_generic_root_d W ZE j G A P T₀ Q₀ F₀ H₀ u₀ X)
    (hq : Co_generic_root_d W ZE j G A Q T₁ Q₁ F₁ H₁ u₁ Y)
    {v : Fin 19 → N.Domain} (av : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v) :
    E.MemberSubset X Y ∧ Rd_entry_d (j (v 12)) X u₁ ∧ It_comp_d (j (v 14)) u₁ u₀ ∧
    Rd_entry_d (j (v 14)) u₀ u₁ ∧
    ∃ J L, Rd_entry_d (j P.J.val) J u₀ ∧ Rd_entry_d (j Q.J.val) L u₁ ∧ Co_ns_trace0_d J X L := by
  let Z := ZFC.models_zf_l CM
  let K := ZF.modelsKP W
  have empty x (hx : M.mem x (e z)) : False := by
    obtain_dep ⟨a,ha,_⟩ := (ef z x).mp hx
    exact zero a ha
  have nwf : WellFounded N.mem := Subrelation.wf (fun h => (image_member_l e ei ef).mpr h) (InvImage.wf e wf)
  have lift {a : N.Domain} (S : Co_pmax_condition_d W ω Ω z a) :
      Nonempty (Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e a)) :=
    (co_condition_absolute_l W e ei ef CM wf hw hw' hΩ' cover zero).mp ⟨S⟩
  have moved {a b} (S : Co_pmax_condition_d W ω Ω z a) (U : Co_pmax_condition_d W ω Ω z b)
      (S' : Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e a))
      (U' : Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e b)) :=
    co_strength_absolute_l W CM e ei ef wf hw hw' zero S U S' U'
  have entry := image_entry_iff_l j ji jf (KP.exists_pair K) ZE.1
  have entry' := image_entry_iff_l e ei ef (KP.exists_pair K) Z.1
  have parameters {a} (S : Co_pmax_condition_d W ω Ω z a)
      (S' : Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e a)) :=
    co_condition_coords_image_l W CM e ei ef S S'
  have archive {a b} (S : Co_pmax_condition_d W ω Ω z a) (U : Co_pmax_condition_d W ω Ω z b)
      (su : Co_pmax_lt_d W S U) :
      ∃ w, Cl_chain_archive_d ω z S.c S.k.val S.J.val S.a.val b w := by
    obtain ⟨S'⟩ := lift S
    obtain ⟨U'⟩ := lift U
    obtain_dep ⟨_,sc,_,sk,sJ,sa⟩ := parameters S S'
    obtain_dep ⟨w,aw,_⟩ := cl_strength_archive_l CM wf hw' empty S' U' ((moved S U S' U').mp su)
    have w' : Cl_chain_archive_d (e ω) (e z) (e S.c) (e S.k.val) (e S.J.val) (e S.a.val) (e b) w := by
      simpa only [sc,sk,sJ,sa] using aw
    exact (cl_chain_archive_pull_l (ZF.modelsKP Z) K e ei ef w').imp fun _ h => h.1
  have trans {a b c} (S : Co_pmax_condition_d W ω Ω z a) (U : Co_pmax_condition_d W ω Ω z b)
      (V : Co_pmax_condition_d W ω Ω z c) (su : Co_pmax_lt_d W S U) (uv : Co_pmax_lt_d W U V) :
      Co_pmax_lt_d W S V := by
    obtain ⟨S'⟩ := lift S
    obtain ⟨U'⟩ := lift U
    obtain ⟨V'⟩ := lift V
    exact (moved S V S' V').mpr (co_pmax_lt_trans_l CM wf hw' empty S' U' V'
      ((moved S U S' U').mp su) ((moved U V U' V').mp uv))
  have triple {a b c} (S : Co_pmax_condition_d W ω Ω z a) (U : Co_pmax_condition_d W ω Ω z b)
      (V : Co_pmax_condition_d W ω Ω z c) (su : Co_pmax_lt_d W S U) (uv : Co_pmax_lt_d W U V)
      {v u w : Fin 19 → N.Domain}
      (av : Cl_chain_archive_d ω z S.c S.k.val S.J.val S.a.val b v)
      (au : Cl_chain_archive_d ω z U.c U.k.val U.J.val U.a.val c u)
      (aw : Cl_chain_archive_d ω z S.c S.k.val S.J.val S.a.val c w) :
      (∃ t, It_map_d (j (w 4)) (j U.k.val) (j V.k.val) t ∧
        ∀ x y, Rd_entry_d x y t ↔ E.mem x (j (v 12)) ∧ Rd_entry_d x y (j (u 14))) ∧
      Rd_entry_d (j (v 12)) (j (w 12)) (j (u 14)) := by
    obtain ⟨S'⟩ := lift S
    obtain ⟨U'⟩ := lift U
    obtain ⟨V'⟩ := lift V
    obtain_dep ⟨_,sc,_,sk,sJ,sa⟩ := parameters S S'
    obtain_dep ⟨_,uc,_,uk,uJ,ua⟩ := parameters U U'
    obtain_dep ⟨_,_,_,vk,_,_⟩ := parameters V V'
    obtain_dep ⟨_,srow⟩ := S'.row_l Z wf hw'
    obtain_dep ⟨_,urow⟩ := U'.row_l Z wf hw'
    have mv {b c κ J a₀ : N.Domain} {v : Fin 19 → N.Domain}
        (h : Cl_chain_archive_d ω z c κ J a₀ b v) :=
      (cl_chain_archive_image_l (ZF.modelsKP Z) K e ei ef).mp h
    have sv := (show Cl_chain_archive_d (e ω) (e z) S'.c S'.k.val S'.J.val S'.a.val (e b) _
      from by simpa only [sc,sk,sJ,sa] using mv av)
    have uw := (show Cl_chain_archive_d (e ω) (e z) U'.c U'.k.val U'.J.val U'.a.val (e c) _
      from by simpa only [uc,uk,uJ,ua] using mv au)
    have sw := (show Cl_chain_archive_d (e ω) (e z) S'.c S'.k.val S'.J.val S'.a.val (e c) _
      from by simpa only [sc,sk,sJ,sa] using mv aw)
    obtain_dep ⟨⟨t,ht,restrict⟩,img,_⟩ := cl_chain_archive_join_l CM wf hw' empty S' U' V' srow urow
      ((moved S U S' U').mp su) ((moved U V U' V').mp uv) sv uw sw
    have edge := ht
    obtain_dep ⟨b,_,c,tag,cG⟩ := ht
    obtain ⟨c₀,_,rfl⟩ := (ef (w 4) c).mp cG
    obtain ⟨_,⟨t₀,rfl⟩⟩ := cl_pair_coordinates_l e ef tag
    have kt := (co_history_leg_iff_l W Z e ei ef).mpr (uk.symm ▸ vk.symm ▸ edge)
    refine ⟨⟨j t₀,(co_history_leg_iff_l W ZE j ji jf).mp kt,?_⟩,(entry ..).mp ((entry' ..).mpr img)⟩
    intro x y
    have coords {f : N.Domain} (h : Rd_entry_d x y (j f)) : (∃ a, j a = x) ∧ (∃ b, j b = y) := by
      obtain_dep ⟨b,tag,bf⟩ := h
      obtain ⟨b₀,_,rfl⟩ := (jf f b).mp bf
      exact cl_pair_coordinates_l j jf tag
    have read (a b : N.Domain) : Rd_entry_d (j a) (j b) (j t₀) ↔
        E.mem (j a) (j (v 12)) ∧ Rd_entry_d (j a) (j b) (j (u 14)) :=
      (entry ..).symm.trans ((entry' ..).trans ((restrict (e a) (e b)).trans
        (and_congr ((image_member_l e ei ef).trans (image_member_l j ji jf).symm)
          ((entry' ..).symm.trans (entry ..)))))
    constructor
    · intro h
      obtain_dep ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := coords h
      exact (read a b).mp h
    · rintro ⟨hx,h⟩
      obtain_dep ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := coords h
      exact (read a b).mpr ⟨hx,h⟩
  have marker {a b T L F H u Y}
      (S : Co_pmax_condition_d W ω Ω z a) (V : Co_pmax_condition_d W ω Ω z b)
      (Sg : Co_generic_root_d W ZE j G A S T L F H u Y) (gb : G b) (sv : Co_pmax_lt_d W S V)
      {w : Fin 19 → N.Domain} (aw : Cl_chain_archive_d ω z S.c S.k.val S.J.val S.a.val b w) :
      E.TransitiveSet (j (w 12)) ∧ Smem_d I (j (w 11)) (j (w 12)) (j (w 13)) ∧
      Rd_entry_d (j V.k.val) (j (w 11)) L ∧ It_map_d F (j z) (j V.k.val) (j (w 14)) ∧
      Co_history_stage_same_d (j V.k.val) (j (w 3)) L (j (w 4)) F (j (w 5)) H := by
    obtain_dep ⟨_,srow⟩ := S.row_l W nwf hw
    obtain_dep ⟨_,_,_,_,hh,last,tip,tr,sm,zj,_,_⟩ := cl_chain_archive_read_l W hw S V srow aw
    have read := Sg.prefixes b gb V sv w aw (j V.k.val) ((image_member_l j ji jf).mpr last.predecessor_mem)
    have order := hh.diagram.order.forward _ _ (hh.diagram.map_bound_l W zj)
    exact ⟨image_transitive_l j jf tr,image_smem_l j ji jf K (ZF.modelsKP ZE) sm,
      (read.model _).mp ((entry ..).mp tip),
      (read.arrows _ (order.imp (congrArg j) (image_member_l j ji jf).mpr) _).mp
        ((co_history_leg_iff_l W ZE j ji jf).mp zj),read⟩
  have joint {r s} (U : Co_pmax_condition_d W ω Ω z r) (V : Co_pmax_condition_d W ω Ω z s)
      (gr : G r) (gs : G s) (qr : Co_pmax_lt_d W Q U) (rs : Co_pmax_lt_d W U V) :
      ∃ f g, It_map_d F₀ (j U.k.val) (j V.k.val) f ∧ It_map_d F₁ (j U.k.val) (j V.k.val) g ∧
        ∀ x y, Rd_entry_d x y f → Rd_entry_d x y g := by
    have pr := trans P Q U pq qr
    have ps := trans P U V pr rs
    have qs := trans Q U V qr rs
    obtain_dep ⟨a,aa⟩ := archive P U pr
    obtain_dep ⟨b,bb⟩ := archive Q U qr
    obtain_dep ⟨c,cc⟩ := archive U V rs
    obtain_dep ⟨d,dd⟩ := archive P V ps
    obtain_dep ⟨f,ff⟩ := archive Q V qs
    obtain_dep ⟨⟨g,gg,restrict₀⟩,_⟩ := triple P U V pr rs aa cc dd
    obtain_dep ⟨⟨h,hh,restrict₁⟩,_⟩ := triple Q U V qr rs bb cc ff
    have lt := (image_member_l j ji jf).mpr (co_strength_height_strict_l W U V rs)
    obtain_dep ⟨_,_,_,_,m₀⟩ := marker P V hp gs ps dd
    obtain_dep ⟨_,_,_,_,m₁⟩ := marker Q V hq gs qs ff
    have gr' := (m₀.arrows _ (.inr lt) _).mp gg
    have hr' := (m₁.arrows _ (.inr lt) _).mp hh
    obtain_dep ⟨_,sa,pa,_,_⟩ := marker P U hp gr pr aa
    obtain_dep ⟨tb,sb,qb,qf,_⟩ := marker Q U hq gr qr bb
    obtain_dep ⟨_,own⟩ := triple P Q U pq qr av bb aa
    have em := hq.history.diagram.elementary _ _ _ _ _ _ _ _ _ qf hq.history.first qb
      (image_smem_l j ji jf K (ZF.modelsKP ZE) Q.src).1 sb.1
    have aB := em.1.1.output_mem_of_pairMember own
    obtain_dep ⟨_,sd,pd,_,_⟩ := marker P V hp gs ps dd
    have pg := hp.history.diagram.elementary _ _ _ _ _ _ _ _ _ gr' pa pd sa.1 sd.1
    exact ⟨g,h,gr',hr',fun x y xy =>
      (restrict₁ x y).mpr ⟨tb _ aB _ (pg.1.1.input_mem_of_pairMember xy),(restrict₀ _ _).mp xy |>.2⟩⟩
  obtain_dep ⟨C,CΩ,cof,readC⟩ := hq.markers
  obtain_dep ⟨_,_,_,_,d₀,S₀,P₀,_,_,_,tX,sX,pcone,_,zp,_,_,_,_⟩ := hp.terminal
  obtain_dep ⟨_,_,_,_,d₁,S₁,P₁,_,_,_,tY,sY,qcone,_,zq,_,_,_,_⟩ := hq.terminal
  let psrc := image_smem_l j ji jf K (ZF.modelsKP ZE) P.src
  let qsrc := image_smem_l j ji jf K (ZF.modelsKP ZE) Q.src
  have fq := qcone.elementary _ _ _ _ _ zq hq.history.first qsrc.1
  obtain_dep ⟨_,prow⟩ := P.row_l W nwf hw
  obtain_dep ⟨ownV,_,_,ideal_eq,_⟩ := cl_chain_archive_read_l W hw P Q prow av
  have own : E.mem (j (v 12)) (j Q.D) := (image_member_l j ji jf).mpr (ownV 12)
  obtain_dep ⟨B₀,bY,β⟩ := fq.1.1.2.2 (j (v 12)) own
  have rows {i} (hi : E.mem i C) :
      ∃ c D R d V S f, Rd_entry_d i c Q₀ ∧ Rd_entry_d i d Q₁ ∧
        E.TransitiveSet D ∧ E.TransitiveSet V ∧ Smem_d I c D R ∧ Smem_d I d V S ∧
        It_map_d F₁ (j z) i f ∧ Rd_entry_d (j (v 12)) D f := by
    obtain_dep ⟨r,gr,U,qr,rfl⟩ := (readC i).mp hi
    have pr := trans P Q U pq qr
    obtain_dep ⟨a,aa⟩ := archive P U pr
    obtain_dep ⟨b,bb⟩ := archive Q U qr
    obtain_dep ⟨ta,sa,pa,_,_⟩ := marker P U hp gr pr aa
    obtain_dep ⟨tb,sb,qb,qf,_⟩ := marker Q U hq gr qr bb
    obtain_dep ⟨_,own⟩ := triple P Q U pq qr av bb aa
    exact_pack ⟨_,_,_,_,_,_,_,pa,qb,ta,tb,sa,sb,qf,own⟩
  obtain_dep ⟨incl,fix,pcov,qcov⟩ := co_cone_shared_fixed_l ZE ow hp.history.diagram hq.history.diagram hp.history.linear
    hq.history.linear pcone qcone sX sY tX tY CΩ cof
    (fun i hi c D R d V S ic id m n => by
      obtain_dep ⟨c',D',R',d',V',S',f,pa,qb,ta,tb,sa,sb,qf,own⟩ := rows hi
      have em := hq.history.diagram.elementary _ _ _ _ _ _ _ _ _ qf hq.history.first qb
        qsrc.1 sb.1
      have aB := em.1.1.output_mem_of_pairMember own
      have ec := hp.history.diagram.model_function.2 _ _ _ ic pa
      have ed := hq.history.diagram.model_function.2 _ _ _ id qb
      obtain_dep ⟨hD,hR⟩ := smdl_unique_l I (ec ▸ m) sa.1
      obtain_dep ⟨hV,hS⟩ := smdl_unique_l I (ed ▸ n) sb.1
      exact ⟨hD.symm ▸ ta,ec.symm ▸ hD.symm ▸ hR.symm ▸ sa,
        ed.symm ▸ hV.symm ▸ hS.symm ▸ sb,hD.symm ▸ hV.symm ▸ fun x hx => tb _ aB x hx⟩)
    (fun i k hi hk => by
      obtain_dep ⟨r,gr,U,qr,rfl⟩ := (readC i).mp hi
      obtain_dep ⟨s,gs,V,qs,rfl⟩ := (readC k).mp hk
      obtain_dep ⟨t,gt,W₀,rt,st⟩ := hp.directed r s gr gs U V
      obtain_dep ⟨f,f',hf,hf',ff⟩ := joint U W₀ gr gt qr rt
      obtain_dep ⟨g,g',hg,hg',gg⟩ := joint V W₀ gs gt qs st
      exact_pack ⟨j W₀.k.val,(readC _).mpr ⟨t,gt,W₀,trans Q U W₀ qr rt,rfl⟩,f,g,f',g',hf,hg,hf',hg',ff,gg⟩)
  -- 每个上方共尾标记都把旧载体的像读为对应下方模型；末行也保持这条等式。
  have read_row {i f g} (hi : E.mem i C) (if₀ : Rd_entry_d i f P₀) (ig : Rd_entry_d i g P₁) :
      ∃ c D d V S, Smem_d I d V S ∧ Smap_d I (j ω) c d₀ D X f ∧ Smap_d I (j ω) d d₁ V Y g ∧
        E.MemberSubset D V ∧ Rd_entry_d D B₀ g := by
    obtain_dep ⟨c,D,R,d,V,S,h,ic,id,_,tr,sd,sv,zh,dh⟩ := rows hi
    have em := hq.history.diagram.elementary _ _ _ _ _ _ _ _ _ zh hq.history.first id qsrc.1 sv.1
    have Dv := em.1.1.output_mem_of_pairMember dh
    have cm := qcone.elementary _ _ _ _ _ ig id sv.1
    obtain_dep ⟨B',_,DB⟩ := cm.1.1.2.2 D Dv
    have same := fq.1.1.1.2 _ _ _ (qcone.commute _ _ _ _ _ zh zq ig _ _ _ dh DB) β
    exact_pack ⟨c,D,d,V,S,sv,pcone.elementary _ _ _ _ _ if₀ ic sd.1,cm,tr D Dv,same ▸ DB⟩
  have carrier : B₀ = X := ZE.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro hx
      obtain_dep ⟨i,hi,g,a,ig,ax⟩ := qcov x (tY B₀ bY x hx)
      obtain ⟨f,if₀⟩ := (pcone.domain i).mp (CΩ i hi)
      obtain_dep ⟨c,D,d,V,S,sv,pm,qm,_,DB⟩ := read_row hi if₀ ig
      have aD := (Smap_d.member_l I ZE ow sv sY qm ax DB).mpr hx
      obtain_dep ⟨y,hy,ay⟩ := pm.1.1.2.2 a aD
      exact fix i hi f g a y x if₀ ig ay ax ▸ hy
    · intro hx
      obtain_dep ⟨i,hi,f,a,if₀,ax⟩ := pcov x hx
      obtain_dep ⟨g,ig⟩ := (qcone.domain i).mp (CΩ i hi)
      obtain_dep ⟨c,D,d,V,S,sv,pm,qm,sub,DB⟩ := read_row hi if₀ ig
      have aD := pm.1.1.input_mem_of_pairMember ax
      obtain_dep ⟨y,_,ay⟩ := qm.1.1.2.2 a (sub a aD)
      exact (fix i hi f g a x y if₀ ig ax ay).symm ▸ (Smap_d.member_l I ZE ow sv sY qm ay DB).mp aD
  obtain_dep ⟨r,gr,U,qr,_⟩ := hq.directed q q gq gq Q Q
  have pr := trans P Q U pq qr
  obtain_dep ⟨a,aa⟩ := archive P U pr
  obtain_dep ⟨b,bb⟩ := archive Q U qr
  obtain_dep ⟨_,sv,pv,zv,_⟩ := marker P Q hp gq pq av
  obtain_dep ⟨_,sa,pa,_,mk⟩ := marker P U hp gr pr aa
  obtain_dep ⟨_,sb,qb,zr,_⟩ := marker Q U hq gr qr bb
  obtain_dep ⟨⟨g,gg,restrict⟩,_⟩ := triple P Q U pq qr av bb aa
  have edge := (mk.arrows _ (.inr ((image_member_l j ji jf).mpr (co_strength_height_strict_l W Q U qr))) _).mp gg
  have mark := (readC _).mpr ⟨r,gr,U,qr,rfl⟩
  have kk := CΩ _ mark
  have qi := (hp.history.diagram.model_domain _).mpr ⟨_,pv⟩
  obtain_dep ⟨f,qf⟩ := (pcone.domain _).mp qi
  obtain_dep ⟨h,rh⟩ := (pcone.domain _).mp kk
  obtain_dep ⟨l,rl⟩ := (qcone.domain _).mp kk
  have fp := pcone.elementary _ _ _ _ _ zp hp.history.first psrc.1
  have fv := hp.history.diagram.elementary _ _ _ _ _ _ _ _ _ zv hp.history.first pv psrc.1 sv.1
  have fr := hq.history.diagram.elementary _ _ _ _ _ _ _ _ _ zr hq.history.first qb qsrc.1 sb.1
  have fe := pcone.elementary _ _ _ _ _ rh pa sa.1
  have fn := qcone.elementary _ _ _ _ _ rl qb sb.1
  have comp {x y u} (xy : Rd_entry_d x y (j (v 14))) (yu : Rd_entry_d y u u₁) : Rd_entry_d x u u₀ := by
    have yV := fv.1.1.output_mem_of_pairMember xy
    obtain_dep ⟨s,sB,ys⟩ := fr.1.1.2.2 y (fq.1.1.input_mem_of_pairMember yu)
    have ys' := (restrict y s).mpr ⟨yV,ys⟩
    have gm := hp.history.diagram.elementary _ _ _ _ _ _ _ _ _ edge pv pa sv.1 sa.1
    obtain_dep ⟨x',_,sx'⟩ := fe.1.1.2.2 s (gm.1.1.output_mem_of_pairMember ys')
    obtain_dep ⟨u',_,su'⟩ := fn.1.1.2.2 s sB
    have eq := fq.1.1.1.2 y u' u (qcone.commute _ _ _ _ _ zr zq rl _ _ _ ys su') yu
    have xu := (fix _ mark h l s x' u rh rl sx' (eq ▸ su')) ▸ sx'
    exact pcone.commute _ _ _ _ _ zv zp qf _ _ _ xy (pcone.commute _ _ _ _ _ edge qf rh _ _ _ ys' xu)
  have commute : It_comp_d (j (v 14)) u₁ u₀ := by
    refine ⟨fp.1.1.1.1,fun x u => ⟨?_,fun ⟨y,xy,yu⟩ => comp xy yu⟩⟩
    intro xu
    obtain_dep ⟨y,yV,xy⟩ := fv.1.1.2.2 x (fp.1.1.input_mem_of_pairMember xu)
    obtain_dep ⟨w,_,yw⟩ := fq.1.1.2.2 y (image_transitive_l j jf Q.transitive _ own _ yV)
    exact ⟨y,xy,fp.1.1.1.2 x w u (comp xy yw) xu ▸ yw⟩
  have trQ := image_transitive_l j jf Q.transitive
  have wQ : N.mem ω Q.D := by simpa only [Q.omega_eq] using Q.w.property
  obtain_dep ⟨ι,ιQ,inj⟩ := co_hc_root_count_l W P Q.src Q.transitive Q.kpD wQ pq.1
  have injE := image_injection_l j ji jf (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) inj
  obtain_dep ⟨pfix,fixP,_⟩ := fq.countable_fixed_l ZE ow trQ tY qsrc sY
    ((image_member_l j ji jf).mpr wQ) ((image_member_l j ji jf).mpr (pq.member_l W))
    (image_transitive_l j jf P.transitive) ((image_member_l j ji jf).mpr ιQ) injE
  obtain_dep ⟨u,_,vu⟩ := fq.1.1.2.2 (j (v 14)) ((image_member_l j ji jf).mpr (ownV 14))
  have utyped := (fq.function_l ZE ow trQ tY qsrc sY pfix (carrier ▸ β) vu).mp
    (fn0_of_function_l (ZF.modelsKP ZE) fv.1.1)
  have eq : u = u₀ := utyped.ext_l ZE.1 (fn0_of_function_l (ZF.modelsKP ZE) fp.1.1) (by
    intro a aP
    obtain_dep ⟨b,bV,ab⟩ := fv.1.1.2.2 a aP
    obtain_dep ⟨c,_,bc⟩ := fq.1.1.2.2 b (trQ _ own _ bV)
    exact ⟨c,(fq.entry_l ZE ow trQ tY qsrc sY (fixP a aP) bc vu).mp ab,comp ab bc⟩)
  refine ⟨incl,carrier ▸ β,commute,eq ▸ vu,?_⟩
  obtain_dep ⟨_,_,_,cert,shape⟩ := av
  have jv : Rd_entry_d P.J.val (v 15) (v 14) := shape.2.2.1 ▸
    (show Rd_entry_d (v 8) (v 15) (v 14) from cert.2.2.2.2.2.2.1)
  obtain_dep ⟨J,_,jJ⟩ := fq.1.1.2.2 (j (v 15)) ((image_member_l j ji jf).mpr (ownV 15))
  obtain_dep ⟨L,_,jL⟩ := fq.1.1.2.2 (j Q.J.val) ((image_member_l j ji jf).mpr Q.J.property)
  refine ⟨J,L,comp ((entry ..).mp jv) jJ,jL,?_⟩
  let ρ : Env N 3 := ⟨fun i => [v 15,v 12,v 18].get i,fun _ => v 15⟩
  let η : Env E 3 := image_env_l j ρ
  let σ : Env E 3 := ⟨fun i => [J,X,L].get i,fun _ => J⟩
  let φ := co_ns_trace0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have srcTrace : Co_ns_trace0_d (v 15) (v 12) (v 18) := cert.2.2.2.2.2.2.2.2
  have trE := (delta0_image_l j ji jf (co_ns_trace0_delta_l ..) ρ).mp
    ((co_ns_trace0_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).mpr srcTrace)
  have oldB : Rd_entry_d (j (v 12)) X u₁ := carrier ▸ β
  have oldJ : Rd_entry_d (j (v 18)) L u₁ := ideal_eq.symm ▸ jL
  have img := smap_delta_l I ZE ow trQ tY qsrc sY fq φ
    (co_ns_trace0_m_freeClosed _ _ _ rfl rfl rfl) (co_ns_trace0_delta_l ..) η σ
    (Fin.cases jJ (Fin.cases oldB (Fin.cases oldJ (fun i => Fin.elim0 i))))
  exact (co_ns_trace0_sat_l σ (.bound 0) (.bound 1) (.bound 2)).mp (img.mp trE)

end YesMetaZFC.SetTheory.Pmax
end _merged_1_GenericRootCompare
