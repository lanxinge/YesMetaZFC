import YesMetaZFC.SetTheory.Pmax.Closure.PrefixUnion
import YesMetaZFC.SetTheory.Pmax.Closure.HistoryImage
import YesMetaZFC.SetTheory.Pmax.Closure.GenericParameter
import YesMetaZFC.SetTheory.Pmax.Closure.GenericRootCompare
import YesMetaZFC.SetTheory.Pmax.Closure.DenseHeight
import YesMetaZFC.SetTheory.Pmax.Closure.ExtensionHC

/-! # 原泛型下方的实际共尾历史并 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Model.Forcing.Internal
universe u v s
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{s}}
variable (CM : M.Models ZFC) (W : N.Models ZF) (ZE : E.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "L" => ZF.modelsKP W
local_alias "D₀" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l L
local_alias "I₀" => kp_pair_l D₀

/-- 对原条件及原加强逐点刻画的两个集合偏序具有同一载体和关系。 -/
theorem co_generic_poset_eq_l {ω Ω z B R B' R' : N.Domain}
    (F : Co_pmax_poset_d W ω Ω z B R) (G : Co_pmax_poset_d W ω Ω z B' R') :
    B = B' ∧ R = R' := by
  have eq : B = B' := W.1.eq_of_same_members _ _ fun q => (F.carrier q).trans (G.carrier q).symm
  subst B'
  have entries a b (aB : N.mem a B) (bB : N.mem b B) : Rd_entry_d a b R ↔ Rd_entry_d a b R' := by
    obtain ⟨A⟩ := (F.carrier a).mp aB
    obtain ⟨B₀⟩ := (F.carrier b).mp bB
    exact (F.edges b a B₀ A).trans (G.edges b a B₀ A).symm
  refine ⟨rfl,W.1.eq_of_same_members _ _ fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain_dep ⟨a,b,tag⟩ := F.relation.1 x hx
    obtain_dep ⟨aB,bB⟩ := F.relation.2 a b ⟨x,tag,hx⟩
    obtain_dep ⟨y,tag',hy⟩ := (entries a b aB bB).mp ⟨x,tag,hx⟩
    exact kpair_unique_l N W.1 tag' tag ▸ hy
  · intro hx
    obtain_dep ⟨a,b,tag⟩ := G.relation.1 x hx
    obtain_dep ⟨aB,bB⟩ := G.relation.2 a b ⟨x,tag,hx⟩
    obtain_dep ⟨y,tag',hy⟩ := (entries a b aB bB).mpr ⟨x,tag,hx⟩
    exact kpair_unique_l N W.1 tag' tag ▸ hy

/-- 两次加强只有在同一条件码时高度相等，否则严格增加。 -/
private theorem co_generic_height_le_l {ω Ω z p q B R : N.Domain}
    (ord : Co_pmax_poset_d W ω Ω z B R)
    (P : Co_pmax_condition_d W ω Ω z p) (Q : Co_pmax_condition_d W ω Ω z q)
    (edge : Entry_d N q p R) : P.k.val = Q.k.val ∨ N.mem P.k.val Q.k.val := by
  rcases (ord.edges p q P Q).mp edge with eq | h
  · subst q
    have d : P.D = Q.D := congrFun (rt_tuple_inj_l P.code Q.code) 0
    exact .inl (cl_upper_height_unique_l W (d ▸ cl_condition_height_l W P) (cl_condition_height_l W Q))
  · exact .inr (co_strength_height_strict_l W P Q h)

/-- 泛型下方的每一份规范档案实际入列，三张图的并形成共尾于原 ω₁ 的传递史。 -/
theorem co_generic_history_union_l
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ x y, M.mem y (e x) ↔ ∃ a, N.mem a x ∧ e a = y)
    (j : N.Domain → E.Domain) (ji : Function.Injective j)
    (jf : ∀ x y, E.mem y (j x) ↔ ∃ a, N.mem a x ∧ j a = y)
    {ω Ω z B R p : N.Domain} (wf : WellFounded M.mem)
    (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω)) (ow : E.IsOmega (j ω))
    (hΩ : N.IsHartogsNumber J Ω ω) (hΩ' : M.IsHartogsNumber I (e Ω) (e ω))
    (oΩ : E.IsOrdinal (j Ω)) (zero : ∀ a, ¬ N.mem a z)
    (cover : ∀ x, Hmem_d I (e Ω) x → ∃ a, e a = x)
    (ord : Co_pmax_poset_d W ω Ω z B R) (P : Co_pmax_condition_d W ω Ω z p)
    {G : N.Domain → Prop} (generic : Generic_d N B R B G) (gp : G p)
    (high : ∀ α, N.mem α Ω → ∀ q, G q → ∃ r, G r ∧ Entry_d N r q R ∧
      ∃ Q : Co_pmax_condition_d W ω Ω z r, N.mem α Q.k.val)
    {X : E.Domain} (hX : ∀ x, E.mem x X ↔ ∃ q, G q ∧ j q = x) :
    ∃ T Q F H, Co_trans_history_d ZE (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val) (j Ω) T Q F H ∧
      (∀ i, E.mem i (j Ω) → ∃ k, E.mem k (j Ω) ∧ E.mem i k ∧
        ∃ f, It_map_d F (j z) k f ∧ Rd_entry_d (j P.k.val) k f) ∧
      (∀ i k f u a x, It_map_d F i k f → It_map_d F (j z) i u → Rd_entry_d (j P.k.val) a u →
        E.mem x a → Rd_entry_d x x f) ∧
      (∀ q, G q → ∀ U : Co_pmax_condition_d W ω Ω z q, Co_pmax_lt_d W P U →
        ∀ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v →
          ∀ i, E.mem i (j (v 1)) → Co_history_stage_same_d i (j (v 3)) Q (j (v 4)) F (j (v 5)) H) ∧
      (∃ C, E.MemberSubset C (j Ω) ∧ (∀ i, E.mem i (j Ω) → ∃ k, E.mem k C ∧ E.mem i k) ∧
        ∀ k, E.mem k C ↔ ∃ q, G q ∧ ∃ U : Co_pmax_condition_d W ω Ω z q,
          Co_pmax_lt_d W P U ∧ j U.k.val = k) ∧
      (∀ α, N.mem α Ω → ∃ q, G q ∧ ∃ U : Co_pmax_condition_d W ω Ω z q,
        Co_pmax_lt_d W P U ∧ N.mem α U.k.val) ∧
      (∀ q, G q → ∀ U : Co_pmax_condition_d W ω Ω z q, Co_pmax_lt_d W P U →
        ∃ f, It_map_d F (j z) (j U.k.val) f ∧ Rd_entry_d (j P.k.val) (j U.k.val) f ∧
          Rd_entry_d (j P.a.val) (j U.a.val) f) ∧
      (∀ q r, G q → G r → ∀ U : Co_pmax_condition_d W ω Ω z q,
        ∀ V : Co_pmax_condition_d W ω Ω z r, ∃ s, G s ∧ ∃ S : Co_pmax_condition_d W ω Ω z s,
          Co_pmax_lt_d W U S ∧ Co_pmax_lt_d W V S) ∧
      ∀ q, ∀ U : Co_pmax_condition_d W ω Ω z q, Co_pmax_lt_d W P U →
        ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v := by
  have ewf : WellFounded N.mem := Subrelation.wf (fun h => (image_member_l e ei ef).mpr h) (InvImage.wf e wf)
  have zero' a (ha : M.mem a (e z)) : False := by
    obtain_dep ⟨b,bz,_⟩ := (ef z a).mp ha
    exact zero b bz
  have qualify q := co_condition_absolute_l W e ei ef CM (p := q) wf hw hw' hΩ' cover zero
  obtain ⟨P'⟩ := (qualify p).mp ⟨P⟩
  obtain_dep ⟨_,pc,_,pk,pU,pa⟩ := co_condition_coords_image_l W CM e ei ef P P'
  obtain_dep ⟨_,root⟩ := P.row_l W ewf hw
  obtain_dep ⟨_,root'⟩ := P'.row_l Z wf hw'
  have member {a b : N.Domain} : E.mem (j a) (j b) ↔ N.mem a b := image_member_l j ji jf
  have entry := image_entry_iff_l j ji jf (KP.exists_pair L) ZE.1
  have height {q} (Q : Co_pmax_condition_d W ω Ω z q) : N.mem Q.k.val Ω :=
    co_critical_countable_l W hΩ Q.transitive Q.count (cl_condition_height_l W Q).2.2.1 Q.k.property
  have above {q} (gq : G q) (Q : Co_pmax_condition_d W ω Ω z q) (α : N.Domain) (aΩ : N.mem α Ω) :
      ∃ r, G r ∧ Entry_d N r q R ∧ ∃ S : Co_pmax_condition_d W ω Ω z r,
        N.mem α S.k.val ∧ Co_pmax_lt_d W Q S := by
    have ok := hΩ.1.mem (height Q)
    have oa := hΩ.1.mem aΩ
    obtain_dep ⟨b,bΩ,ab,kb⟩ : ∃ b, N.mem b Ω ∧ (α = b ∨ N.mem α b) ∧ (Q.k.val = b ∨ N.mem Q.k.val b) := by
      rcases oa.trichotomy W.1 ok (KP.difference_exists_d L) (KP.intersection_exists_d L α Q.k.val) with eq | lt | gt
      · exact ⟨Q.k.val,height Q,.inl (W.1.eq_of_same_members _ _ eq),.inl rfl⟩
      · exact ⟨Q.k.val,height Q,.inr lt,.inl rfl⟩
      · exact ⟨α,aΩ,.inl rfl,.inr gt⟩
    obtain_dep ⟨r,gr,rq,S,bs⟩ := high b bΩ q gq
    have os := hΩ.1.mem (height S)
    have as : N.mem α S.k.val := ab.elim (fun h => h.symm ▸ bs) (os.transitive b bs α)
    have ks : N.mem Q.k.val S.k.val := kb.elim (fun h => h.symm ▸ bs) (os.transitive b bs Q.k.val)
    refine_pack ⟨r,gr,rq,S,as,((ord.edges q r Q S).mp rq).resolve_left ?_⟩
    intro eq
    subst r
    have d : Q.D = S.D := congrFun (rt_tuple_inj_l Q.code S.code) 0
    have qh := Eq.mp (congrArg (fun D => Cl_upper_height_d D ω Q.k.val) d) (cl_condition_height_l W Q)
    have same := cl_upper_height_unique_l W qh (cl_condition_height_l W S)
    exact KP.mem_irrefl_d L S.k.val (Eq.mp (congrArg (fun k => N.mem k S.k.val) same) ks)
  have archiveM {q} {v : Fin 19 → N.Domain} (a : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v) :
      Cl_chain_archive_d (e ω) (e z) P'.c P'.k.val P'.J.val P'.a.val (e q) (fun i => e (v i)) := by
    simpa only [pc,pk,pU,pa] using (cl_chain_archive_image_l K L e ei ef).mp a
  have arch {q} (Q : Co_pmax_condition_d W ω Ω z q) (pq : Co_pmax_lt_d W P Q) :
      ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v := by
    obtain ⟨Q'⟩ := (qualify q).mp ⟨Q⟩
    obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw' zero' P' Q'
      ((co_strength_absolute_l W CM e ei ef wf hw hw' zero P Q P' Q').mp pq)
    exact (cl_chain_archive_pull_l K L e ei ef
      (show Cl_chain_archive_d (e ω) (e z) (e P.c) (e P.k.val) (e P.J.val) (e P.a.val) (e q) v from
        by simpa only [pc,pk,pU,pa] using av)).imp fun _ h => h.1
  let ρ : Env E 2 := ⟨fun i => [j p,j R].get i,fun _ => j p⟩
  let φ : UnarySchema 2 := {
    code := closedₛ .conj (rd_entry0_m .newest (.bound 1) (.bound 2))
      (.neg (Formula.extensionalEq .newest (.bound 1))) }
  obtain_dep ⟨A,read⟩ := ZF.separation_exists_d ZE φ ρ X
  have aRead n : E.mem n A ↔ E.mem n X ∧ Rd_entry_d n (j p) (j R) ∧ n ≠ j p :=
    (read n).trans (and_congr_right fun _ => by
      apply (UnarySchema.read_open _ _ ρ n).trans
      apply (Formula.satisfies_conj_iff ..).trans
      exact and_congr (rd_entry0_sat_l ZE.1 ..)
        ((Formula.satisfies_neg_iff ..).trans (not_congr (Formula.satisfies_extensionalEq_iff_eq ZE.1 ..))))
  have decode n (hn : E.mem n A) :
      ∃ q, j q = n ∧ G q ∧ ∃ Q : Co_pmax_condition_d W ω Ω z q, Co_pmax_lt_d W P Q := by
    obtain_dep ⟨hx,rp,ne⟩ := (aRead n).mp hn
    obtain ⟨q,hq,rfl⟩ := (hX n).mp hx
    obtain ⟨Q⟩ := (ord.carrier q).mp (generic.proper q hq).1
    have lt := ((ord.edges p q P Q).mp ((entry q p R).mpr rp)).resolve_left
      (fun eq => ne (congrArg j eq.symm))
    exact ⟨q,rfl,hq,Q,lt⟩
  have inA {q} (hq : G q) (Q : Co_pmax_condition_d W ω Ω z q) (pq : Co_pmax_lt_d W P Q) :
      E.mem (j q) A := by
    exact (aRead _).mpr ⟨(hX _).mpr ⟨q,hq,rfl⟩,(entry q p R).mp ((ord.edges p q P Q).mpr (.inr pq)),
      fun eq => Co_pmax_lt_d.irrefl_l W P (by
        obtain rfl := ji eq
        exact (cl_strength_code_iff_l W P P Q P).mp pq)⟩
  let certified n (v : Fin 19 → E.Domain) :=
    Cl_chain_archive_d (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val) (j P.a.val) n v
  have supply n (hn : E.mem n A) : ∃ v, certified n v := by
    obtain_dep ⟨q,rfl,_,Q,pq⟩ := decode n hn
    obtain_dep ⟨v,av⟩ := arch Q pq
    exact ⟨fun k => j (v k),(cl_chain_archive_image_l D₀ L j ji jf).mp av⟩
  have unique (k : Fin 19) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 10)
      (n : E.Domain) (hn : E.mem n A) {v w} (av : certified n v) (aw : certified n w) : v k = w k := by
    obtain_dep ⟨q,rfl,_,Q,_⟩ := decode n hn
    obtain ⟨Q'⟩ := (qualify q).mp ⟨Q⟩
    obtain_dep ⟨a,aa,ea⟩ := cl_chain_archive_pull_l D₀ L j ji jf av
    obtain_dep ⟨b,bb,eb⟩ := cl_chain_archive_pull_l D₀ L j ji jf aw
    have eq := ei (cl_chain_archive_column_unique_l Z wf hw' zero' P' Q' root'
      (archiveM aa) (archiveM bb) k hk)
    exact (ea k).symm.trans ((congrArg j eq).trans (eb k))
  obtain_dep ⟨Q₀,qf,qd,qr⟩ := cl_chain_archive_collect_l ZE 3 supply (unique 3 (.inl rfl))
  obtain_dep ⟨F₀,ff,fd,fr⟩ := cl_chain_archive_collect_l ZE 4 supply (unique 4 (.inr (.inl rfl)))
  obtain_dep ⟨H₀,hf,hd,hr⟩ := cl_chain_archive_collect_l ZE 5 supply (unique 5 (.inr (.inr (.inl rfl))))
  obtain_dep ⟨C₀,cf,cd,cr⟩ := cl_chain_archive_collect_l ZE 10 supply (unique 10 (.inr (.inr (.inr rfl))))
  obtain_dep ⟨C,readC⟩ := ZF.exists_range_of_setFunction ZE I₀ cf cd
  have marks k : E.mem k C ↔ ∃ q, G q ∧ ∃ U : Co_pmax_condition_d W ω Ω z q,
      Co_pmax_lt_d W P U ∧ j U.k.val = k := by
    constructor
    · intro hk
      obtain_dep ⟨n,nk⟩ := (readC k).mp hk
      obtain_dep ⟨ha,v,av,eq⟩ := (cr n k).mp nk
      obtain_dep ⟨q,rfl,gq,U,lt⟩ := decode n ha
      obtain_dep ⟨a,aa,ea⟩ := cl_chain_archive_pull_l D₀ L j ji jf av
      have ⟨_,a10,_⟩ := cl_chain_archive_read_l W hw P U root aa
      exact ⟨q,gq,U,lt,(congrArg j a10).symm.trans ((ea 10).trans eq)⟩
    · rintro ⟨q,gq,U,lt,rfl⟩
      obtain_dep ⟨v,av⟩ := arch U lt
      have ⟨_,v10,_⟩ := cl_chain_archive_read_l W hw P U root av
      exact (readC _).mpr ⟨j q,(cr _ _).mpr
        ⟨inA gq U lt,_,(cl_chain_archive_image_l D₀ L j ji jf).mp av,congrArg j v10⟩⟩
  -- 以下逐行从同一地面档案读取原历史。
  have row {q} (hq : G q) (Q : Co_pmax_condition_d W ω Ω z q) (pq : Co_pmax_lt_d W P Q)
      {v : Fin 19 → N.Domain} (av : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v) :
      Cl_prefix_row_d ZE (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val) (j Ω) Q₀ F₀ H₀
        (j q) (j (v 1)) (j (v 2)) (j (v 3)) (j (v 4)) (j (v 5)) := by
    have ha := inA hq Q pq
    have moved := (cl_chain_archive_image_l D₀ L j ji jf).mp av
    obtain_dep ⟨_,_,_,_,history,last,_,_,_,_,_,_⟩ := cl_chain_archive_read_l W hw P Q root av
    refine ⟨(qr _ _).mpr ⟨ha,_,moved,rfl⟩,(fr _ _).mpr ⟨ha,_,moved,rfl⟩,
      (hr _ _).mpr ⟨ha,_,moved,rfl⟩,?_,
      co_trans_history_image_l W ZE j ji jf hw ow P.src P.kpD.1 history⟩
    intro i iα
    obtain ⟨t,ht,rfl⟩ := (jf (v 1) i).mp iα
    exact member.mpr (((last t).mp ht).elim (hΩ.1.transitive _ (height Q) t)
      (fun eq => (W.1.eq_of_same_members _ _ eq).symm ▸ height Q))
  -- 原泛型的高度稠密性保证这些行共尾。
  have cofinal i (hi : E.mem i (j Ω)) : ∃ k n α T Q F H f,
      Cl_prefix_row_d ZE (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val) (j Ω) Q₀ F₀ H₀ n α T Q F H ∧
      E.SuccessorOf α k ∧ E.mem i k ∧ It_map_d F (j z) k f ∧ Rd_entry_d (j P.k.val) k f := by
    obtain ⟨t,ht,rfl⟩ := (jf Ω i).mp hi
    obtain_dep ⟨q,gq,_,Q,iq,pq⟩ := above gp P t ht
    obtain_dep ⟨v,av⟩ := arch Q pq
    obtain_dep ⟨_,_,_,_,_,last,_,_,_,zf,kf,_⟩ := cl_chain_archive_read_l W hw P Q root av
    exact_pack ⟨j Q.k.val,j q,j (v 1),j (v 2),j (v 3),j (v 4),j (v 5),j (v 14),row gq Q pq av,
      image_successor_l (hEN := ZE.1) j ji jf W.1 last,member.mpr iq,
      (co_history_leg_iff_l W ZE j ji jf).mp zf,(entry P.k.val Q.k.val (v 14)).mp kf⟩
  have rows n (hn : E.mem n A) : ∃ α T Q F H,
      Cl_prefix_row_d ZE (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val) (j Ω) Q₀ F₀ H₀ n α T Q F H := by
    obtain_dep ⟨q,rfl,gq,Q,pq⟩ := decode n hn
    obtain_dep ⟨v,av⟩ := arch Q pq
    exact_pack ⟨_,_,_,_,_,row gq Q pq av⟩
  have choose {n α T Q F H} (s : Cl_prefix_row_d ZE (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val)
      (j Ω) Q₀ F₀ H₀ n α T Q F H) :
      ∃ q, G q ∧ ∃ U : Co_pmax_condition_d W ω Ω z q, Co_pmax_lt_d W P U ∧
      ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v ∧
        α = j (v 1) ∧ Q = j (v 3) ∧ F = j (v 4) ∧ H = j (v 5) := by
    obtain_dep ⟨q,rfl,gq,U,pq⟩ := decode n ((qd n).mpr ⟨Q,s.row⟩)
    obtain_dep ⟨v,av⟩ := arch U pq
    have t := row gq U pq av
    have eQ := qf.2 (j q) Q (j (v 3)) s.row t.row
    have len := ZE.1.eq_of_same_members α (j (v 1)) fun i =>
      (s.history.diagram.model_domain i).trans (eQ.symm ▸ t.history.diagram.model_domain i).symm
    exact_pack ⟨q,gq,U,pq,v,av,len,eQ,ff.2 _ _ _ s.map t.map,hf.2 _ _ _ s.filter t.filter⟩
  have common {q r} (gq : G q) (gr : G r) (Q : Co_pmax_condition_d W ω Ω z q)
      (R' : Co_pmax_condition_d W ω Ω z r) :
      ∃ t, G t ∧ ∃ S : Co_pmax_condition_d W ω Ω z t, Co_pmax_lt_d W Q S ∧ Co_pmax_lt_d W R' S := by
    obtain_dep ⟨u,gu,uq,ur⟩ := generic.directed q r gq gr
    obtain ⟨U⟩ := (ord.carrier u).mp (generic.proper u gu).1
    obtain_dep ⟨t,gt,tu,S,us,_⟩ := above gu U U.k.val (height U)
    have os := hΩ.1.mem (height S)
    have lt {a} (ga : G a) (A' : Co_pmax_condition_d W ω Ω z a) (ua : Entry_d N u a R) :
        Co_pmax_lt_d W A' S := by
      have ts := ord.order.trans t u a (generic.proper t gt).1 (generic.proper u gu).1 (generic.proper a ga).1 tu ua
      have as : N.mem A'.k.val S.k.val :=
        (co_generic_height_le_l W ord A' U ua).elim (fun eq => eq.symm ▸ us) (os.transitive U.k.val us A'.k.val)
      refine ((ord.edges a t A' S).mp ts).resolve_left ?_
      intro eq
      subst t
      have d : A'.D = S.D := congrFun (rt_tuple_inj_l A'.code S.code) 0
      have ah := Eq.mp (congrArg (fun D => Cl_upper_height_d D ω A'.k.val) d) (cl_condition_height_l W A')
      have same := cl_upper_height_unique_l W ah (cl_condition_height_l W S)
      exact KP.mem_irrefl_d L S.k.val (Eq.mp (congrArg (fun k => N.mem k S.k.val) same) as)
    exact ⟨t,gt,S,lt gq Q uq,lt gr R' ur⟩
  have move {a b} (A₀ : Co_pmax_condition_d W ω Ω z a) (B₀ : Co_pmax_condition_d W ω Ω z b)
      (A₁ : Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e a)) (B₁ : Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e b))
      (lt : Co_pmax_lt_d W A₀ B₀) : Co_pmax_lt_d Z A₁ B₁ :=
    (co_strength_absolute_l W CM e ei ef wf hw hw' zero A₀ B₀ A₁ B₁).mp lt
  have agree {n m α β T V Q Q' F F' H H'}
      (s : Cl_prefix_row_d ZE (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val) (j Ω) Q₀ F₀ H₀ n α T Q F H)
      (t : Cl_prefix_row_d ZE (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val) (j Ω) Q₀ F₀ H₀ m β V Q' F' H') :
      ∀ i, E.mem i α → E.mem i β → Co_history_stage_same_d i Q Q' F F' H H' := by
    obtain_dep ⟨q,gq,A,pq,v,av,rfl,rfl,rfl,rfl⟩ := choose s
    obtain_dep ⟨r,gr,B',pr,w,aw,rfl,rfl,rfl,rfl⟩ := choose t
    intro i hi hj
    obtain ⟨i,iv,rfl⟩ := (jf (v 1) i).mp hi
    have iw := member.mp hj
    obtain_dep ⟨b,_,S,qs,rs⟩ := common gq gr A B'
    obtain ⟨A'⟩ := (qualify q).mp ⟨A⟩
    obtain ⟨B''⟩ := (qualify r).mp ⟨B'⟩
    obtain ⟨S'⟩ := (qualify b).mp ⟨S⟩
    have pq' := move P A P' A' pq
    have pr' := move P B' P' B'' pr
    have qs' := move A S A' S' qs
    have rs' := move B' S B'' S' rs
    obtain_dep ⟨u,au,_⟩ := cl_strength_archive_l CM wf hw' zero' P' S'
      (co_pmax_lt_trans_l CM wf hw' zero' P' A' S' pq' qs')
    have a := cl_chain_archive_prefix_l CM wf hw' zero' P' A' S' root' pq' qs' (archiveM av) au (e i)
      ((image_member_l e ei ef).mpr iv)
    have b := cl_chain_archive_prefix_l CM wf hw' zero' P' B'' S' root' pr' rs' (archiveM aw) au (e i)
      ((image_member_l e ei ef).mpr iw)
    obtain_dep ⟨_,_,_,_,vHist,_⟩ := cl_chain_archive_read_l W hw P A root av
    obtain_dep ⟨_,_,_,_,wHist,_⟩ := cl_chain_archive_read_l W hw P B' root aw
    have old := (co_history_stage_image_l W Z e ei ef (i := i) vHist wHist).mpr
      ⟨fun x => (a.model x).trans (b.model x).symm,fun k ki f => (a.arrows k ki f).trans (b.arrows k ki f).symm,
        fun x => (a.filter x).trans (b.filter x).symm⟩
    exact (co_history_stage_image_l W ZE j ji jf vHist wHist).mp old
  have zΩ : E.mem (j z) (j Ω) := by
    obtain_dep ⟨n,hn,nn⟩ := hw.1.1
    have ez := W.1.eq_of_same_members n z fun t => iff_of_false (hn t) (zero t)
    obtain_dep ⟨g,id⟩ := ZF.exists_identityBijection W J ω
    exact member.mpr (hΩ.1.transitive ω ((hΩ.2 ω (hw.isOrdinal L)).mpr ⟨g,id.1⟩) z (ez ▸ nn))
  obtain_dep ⟨T,Q,F,H,hist,keep,_⟩ := cl_history_prefix_union_l ZE oΩ zΩ qf ff hf qd fd hd rows
    (fun i hi => by
      obtain_dep ⟨k,n,α,T,Q,F,H,_,s,last,ik,_,_⟩ := cofinal i hi
      exact_pack ⟨n,α,T,Q,F,H,s,(last i).mpr (.inl ik)⟩) agree
  refine_pack ⟨T,Q,F,H,hist,?_,?_,?_,⟨C,?_,?_,marks⟩,?_,?_,?_,fun _ => arch⟩
  · intro i hi
    obtain_dep ⟨k,n,α,T,Q,F',H',f,s,last,ik,zf,kf⟩ := cofinal i hi
    have ka := last.predecessor_mem
    exact_pack ⟨k,s.bounded k ka,ik,f,
      ((keep s k ka).arrows _ (s.history.diagram.order.forward _ _ (s.history.diagram.map_bound_l ZE zf)) f).mp zf,kf⟩
  · intro i k f u a x ik zu ka xa
    have ⟨iΩ,kΩ⟩ := hist.diagram.order.bound i k (hist.diagram.map_bound_l ZE ik)
    obtain ⟨s,sΩ,rfl⟩ := (jf Ω i).mp iΩ
    obtain ⟨t,tΩ,rfl⟩ := (jf Ω k).mp kΩ
    obtain_dep ⟨r,gr,_,C,th,pr⟩ := above gp P t tΩ
    obtain_dep ⟨v,av⟩ := arch C pr
    obtain_dep ⟨_,_,_,_,old,last,_,_,_,_,_,_⟩ := cl_chain_archive_read_l W hw P C root av
    have tα := (last t).mpr (.inl th)
    have st : s = t ∨ N.mem s t :=
      (hist.diagram.order.forward _ _ (hist.diagram.map_bound_l ZE ik)).imp (fun h => ji h) member.mp
    have sα := st.elim (fun h => h.symm ▸ tα) (old.diagram.order.ordinal.transitive t tα s)
    obtain_dep ⟨g,sg⟩ := old.leg_l W tα st
    obtain_dep ⟨h,zh⟩ := old.root_leg_l W zero sα
    have lr := row gr C pr av
    have jg := (co_history_leg_iff_l W ZE j ji jf).mp sg
    have jh := (co_history_leg_iff_l W ZE j ji jf).mp zh
    have fEq := hist.diagram.map_unique_l ZE ik
      (((keep lr (j t) (member.mpr tα)).arrows (j s) (st.imp (congrArg j) member.mpr) (j g)).mp jg)
    have zs := lr.history.diagram.order.forward _ _ (lr.history.diagram.map_bound_l ZE jh)
    have uEq := hist.diagram.map_unique_l ZE zu (((keep lr (j s) (member.mpr sα)).arrows (j z) zs (j h)).mp jh)
    obtain_dep ⟨d,X,R,sd,m⟩ := old.diagram.model_l W sα
    have em := old.diagram.elementary z s h P.c P.D P.R d X R zh old.first sd P.src.1 m
    obtain_dep ⟨a₀,_,ha⟩ := em.1.1.2.2 P.k.val P.k.property
    have aEq : a = j a₀ := (image_smap_l j ji jf W ZE hw ow P.src.1 m em).1.1.1.2 _ _ _
      (uEq ▸ ka) ((entry P.k.val a₀ h).mp ha)
    obtain ⟨x₀,x₀a,rfl⟩ := (jf a₀ x).mp (aEq ▸ xa)
    obtain ⟨C'⟩ := (qualify r).mp ⟨C⟩
    obtain_dep ⟨_,_,_,_,ov,_⟩ := cl_chain_archive_read_l Z hw' P' C' root' (archiveM av)
    obtain_dep ⟨Fcrit,_,jr,fix⟩ := co_history_regular_l Z hw' ov.diagram ov.linear zero' ov.first root'
      ov.rows ov.steps ov.limits
    have js : Rd_entry_d (e s) (e a₀) Fcrit :=
      (jr _ _).mpr ⟨(image_member_l e ei ef).mpr sα,e h,(co_history_leg_iff_l W Z e ei ef).mp zh,
        pk ▸ (image_entry_iff_l e ei ef (KP.exists_pair L) Z.1 P.k.val a₀ h).mp ha⟩
    have xx := fix (e s) (e t) (e g) (e a₀) (e x₀)
      ((co_history_leg_iff_l W Z e ei ef).mp sg) js ((image_member_l e ei ef).mpr x₀a)
    exact fEq.symm ▸ (entry x₀ x₀ g).mp ((image_entry_iff_l e ei ef (KP.exists_pair L) Z.1 x₀ x₀ g).mpr xx)
  · exact fun _ gq U lt _ av i hi => keep (row gq U lt av) i hi
  · intro k hk
    obtain_dep ⟨q,_,U,_,rfl⟩ := (marks k).mp hk
    exact member.mpr (height U)
  · intro i iΩ
    obtain ⟨t,ht,rfl⟩ := (jf Ω i).mp iΩ
    obtain_dep ⟨q,gq,_,U,hi,lt⟩ := above gp P t ht
    exact ⟨j U.k.val,(marks _).mpr ⟨q,gq,U,lt,rfl⟩,member.mpr hi⟩
  · intro α hα
    obtain_dep ⟨q,gq,_,U,h,lt⟩ := above gp P α hα
    exact ⟨q,gq,U,lt,h⟩
  · intro q gq U lt
    obtain_dep ⟨v,av⟩ := arch U lt
    obtain_dep ⟨_,_,_,_,_,last,_,_,_,zf,kf,af⟩ := cl_chain_archive_read_l W hw P U root av
    have r := row gq U lt av
    have zf' := (co_history_leg_iff_l W ZE j ji jf).mp zf
    have ks := member.mpr last.predecessor_mem
    have zk := r.history.diagram.order.forward _ _ (r.history.diagram.map_bound_l ZE zf')
    exact ⟨j (v 14),((keep r _ ks).arrows _ zk _).mp zf',
      (entry P.k.val U.k.val (v 14)).mp kf,(entry P.a.val U.a.val (v 14)).mp af⟩
  · exact fun _ _ gq gr U V => common gq gr U V

/-- 实际 L(ℝ) 的每个普通 Pmax 泛型中，每个根给出全长传递历史、公共参数及严格加强下交换的末腿。 -/
theorem co_pmax_history_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    let W₀ := InnerModel.Relative.lr_model_zf_l Z
    let N₀ := InnerModel.Relative.lr_model_l Z
    ∃ w k z₀ B R : N₀.Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ Co_pmax_poset_d W₀ w k z₀ B R ∧
      Co_pmax_poset_d Z ω Ω z B.val R.val ∧
      ∀ (G : N₀.Domain → Prop), Generic_d N₀ B R B G →
        let E₀ := extension_l N₀ W₀ B R B G
        ∃ ZE₀ : E₀.Models ZF, ∃ (j : N₀.Domain → E₀.Domain) (X : E₀.Domain),
          Function.Injective j ∧ (∀ a y, E₀.mem y (j a) ↔ ∃ x, N₀.mem x a ∧ j x = y) ∧
          (∀ a, Gval_d N₀ B R B G a (j a)) ∧ (∀ x, E₀.mem x X ↔ ∃ q, G q ∧ j q = x) ∧
          E₀.IsOmega (j w) ∧ E₀.IsHartogsNumber (kp_pair_l (ZF.modelsKP ZE₀)) (j k) (j w) ∧
          E₀.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZE₀)) (j k) ∧
          ∃ A : E₀.Domain, E₀.MemberSubset A (j k) ∧
          (∀ x, E₀.mem x A ↔ ∃ q, G q ∧ ∃ Q : Co_pmax_condition_d W₀ w k z₀ q, E₀.mem x (j Q.a.val)) ∧
          (∀ p q (P : Co_pmax_condition_d W₀ w k z₀ p) (Q : Co_pmax_condition_d W₀ w k z₀ q),
            G q → Co_pmax_lt_d W₀ P Q →
            ∀ T₀ Q₀ F₀ H₀ u₀ Y₀ T₁ Q₁ F₁ H₁ u₁ Y₁,
              Co_generic_root_d W₀ ZE₀ j G A P T₀ Q₀ F₀ H₀ u₀ Y₀ →
              Co_generic_root_d W₀ ZE₀ j G A Q T₁ Q₁ F₁ H₁ u₁ Y₁ →
              ∀ v, Cl_chain_archive_d w z₀ P.c P.k.val P.J.val P.a.val q v →
                E₀.MemberSubset Y₀ Y₁ ∧ Rd_entry_d (j (v 12)) Y₀ u₁ ∧ It_comp_d (j (v 14)) u₁ u₀ ∧
                Rd_entry_d (j (v 14)) u₀ u₁ ∧
                ∃ I₀' I₁', Rd_entry_d (j P.J.val) I₀' u₀ ∧ Rd_entry_d (j Q.J.val) I₁' u₁ ∧ Co_ns_trace0_d I₀' Y₀ I₁') ∧
          (∀ p, G p → ∀ P : Co_pmax_condition_d W₀ w k z₀ p,
            ∃ T Q F H u Y, Co_generic_root_d W₀ ZE₀ j G A P T Q F H u Y) ∧
          ∀ p, G p → ∀ P : Co_pmax_condition_d W₀ w k z₀ p,
            ∀ T₀ Q₀ F₀ H₀ u₀ Y₀ T₁ Q₁ F₁ H₁ u₁ Y₁,
              Co_generic_root_d W₀ ZE₀ j G A P T₀ Q₀ F₀ H₀ u₀ Y₀ →
              Co_generic_root_d W₀ ZE₀ j G A P T₁ Q₁ F₁ H₁ u₁ Y₁ → u₀ = u₁ ∧ Y₀ = Y₁ := by
  dsimp only
  let W₀ := InnerModel.Relative.lr_model_zf_l Z
  let N₀ := InnerModel.Relative.lr_model_l Z
  obtain_dep ⟨w,k,z₀,B,R,ew,ek,ez,pos,outer,extend⟩ :=
    co_pmax_extension_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  obtain_dep ⟨w',k',z',B',R',ew',ek',ez',pos',_,dense⟩ :=
    co_pmax_dense_height_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  have w'Eq : w' = w := Subtype.ext (ew'.trans ew.symm)
  have k'Eq : k' = k := Subtype.ext (ek'.trans ek.symm)
  have z'Eq : z' = z₀ := Subtype.ext (ez'.trans ez.symm)
  subst w' k' z'
  obtain_dep ⟨bEq,rEq⟩ := co_generic_poset_eq_l W₀ pos pos'
  subst B' R'
  let e : N₀.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  change e w = ω at ew
  change e k = Ω at ek
  change e z₀ = z at ez
  obtain_dep ⟨u,v,eu,ev,ow₀,ok₀,hc⟩ := lr_hc_agreement_l Z hw hΩ
  have uEq : u = w := Subtype.ext (eu.trans ew.symm)
  have vEq : v = k := Subtype.ext (ev.trans ek.symm)
  subst u v
  have old x (hx : Hmem_d I (e k) x) : ∃ a, e a = x :=
    ((hc x).mp (ek ▸ hx)).imp fun _ h => h.1
  have empty a (ha : N₀.mem a z₀) : False := zero (e a) (ez ▸ (image_member_l e ei ef).mpr ha)
  refine_pack ⟨w,k,z₀,B,R,ew,ek,ez,pos,outer,?_⟩
  intro G generic
  obtain_dep ⟨ZE₀,j,X,ji,jf,⟨b,gb,check⟩,hX,_,ow,ok,reg,_,_⟩ := extend G generic
  obtain_dep ⟨A,readA⟩ := co_generic_parameter_union_l W₀ ZE₀ j ji jf pos generic hX
  have lift {q} (Q : Co_pmax_condition_d W₀ w k z₀ q) :=
    (co_condition_absolute_l W₀ e ei ef CM (p := q) wf ow₀ (ew.symm ▸ hw)
      (ew.symm ▸ ek.symm ▸ hΩ) old empty).mp (show Nonempty _ from ⟨Q⟩)
  have memE {a b} := image_member_l j ji jf (a := a) (b := b)
  have memM {a b} := image_member_l e ei ef (a := a) (b := b)
  have sub {q} (Q : Co_pmax_condition_d W₀ w k z₀ q) :=
    cl_condition_parameter_subset_l W₀ Q
  have height {q} (Q : Co_pmax_condition_d W₀ w k z₀ q) : N₀.mem Q.k.val k :=
    co_critical_countable_l W₀ ok₀ Q.transitive Q.count (cl_condition_height_l W₀ Q).2.2.1 Q.k.property
  have subE {q} (Q : Co_pmax_condition_d W₀ w k z₀ q) :
      (extension_l N₀ W₀ B R B G).MemberSubset (j Q.a.val) (j Q.k.val) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (jf Q.a.val x).mp hx
    exact memE.mpr (sub Q y hy)
  have trace {q r} (Q : Co_pmax_condition_d W₀ w k z₀ q)
      (V : Co_pmax_condition_d W₀ w k z₀ r) (lt : Co_pmax_lt_d W₀ Q V) :
      ∀ x, N₀.mem x Q.k.val → (N₀.mem x Q.a.val ↔ N₀.mem x V.a.val) := by
    obtain ⟨Q'⟩ := lift Q
    obtain ⟨V'⟩ := lift V
    obtain_dep ⟨_,_,_,qk,_,qa⟩ := co_condition_coords_image_l W₀ CM e ei ef Q Q'
    obtain_dep ⟨_,_,_,_,_,va⟩ := co_condition_coords_image_l W₀ CM e ei ef V V'
    have lt' := (co_strength_absolute_l W₀ CM e ei ef wf ow₀ (ew.symm ▸ hw) empty Q V Q' V').mp lt
    intro x hx
    have eq := cl_strength_parameter_trace_l CM wf (ew.symm ▸ hw)
      (fun x h => zero x (ez ▸ h)) Q' V' lt' (e x) (qk ▸ memM.mpr hx)
    exact memM.symm.trans ((qa.symm ▸ va.symm ▸ eq).trans memM)
  have subA : (extension_l N₀ W₀ B R B G).MemberSubset A (j k) := by
    intro x hx
    obtain_dep ⟨q,_,Q,hx⟩ := (readA x).mp hx
    exact reg.isCardinal.1.transitive _ (memE.mpr (height Q)) x (subE Q x hx)
  let E₀ := extension_l N₀ W₀ B R B G
  have roots : ∀ p, G p → ∀ P : Co_pmax_condition_d W₀ w k z₀ p,
      ∃ T Q F H u Y, Co_generic_root_d W₀ ZE₀ j G A P T Q F H u Y := by
    intro p gp P
    obtain_dep ⟨T,Q,F,H,hist,fixed,fix,keep,markers,cofinal,marker,common,archives⟩ :=
      co_generic_history_union_l CM W₀ ZE₀ e ei ef j ji jf wf ow₀
      (ew.symm ▸ hw) ow ok₀ (ew.symm ▸ ek.symm ▸ hΩ) reg.isCardinal.1 empty old pos P generic gp
      (fun α hα q gq => by
        obtain_dep ⟨D,read,_,meet⟩ := dense α hα
        obtain_dep ⟨r,gr,rq,hr⟩ := meet G generic q gq
        exact ⟨r,gr,rq,(read r).mp hr⟩) hX
    have wf₀ : WellFounded N₀.mem := Subrelation.wf (fun h => (image_member_l e ei ef).mpr h) (InvImage.wf e wf)
    let I₁ := kp_pair_l (ZF.modelsKP W₀)
    have wfP : WellFounded (smdl_structure_l I₁ (R := P.R) P.src.1.2.1).mem :=
      Subrelation.wf (fun h => (smem_member_l I₁ P.src.1 P.src.2 _ _).mp h) (InvImage.wf Subtype.val wf₀)
    have ranks := co_local_ranks_l P.kpD (Co_zf_core_d.separates_l P.circle.core) wfP
    let src := image_smem_l j ji jf (ZF.modelsKP W₀) (ZF.modelsKP ZE₀) P.src
    have kp₀ := image_smdl_models_l j ji jf (ZF.modelsKP W₀) (ZF.modelsKP ZE₀) P.src.1 P.kpD
    obtain_dep ⟨f,_,onto,_,rel⟩ := image_smdl_iso_l j ji jf (ZF.modelsKP W₀) (ZF.modelsKP ZE₀) P.src.1
    have rank' := co_local_ranks_image_l f onto rel P.kpD.1 kp₀.1 ranks
    have zeroE a (ha : (extension_l N₀ W₀ B R B G).mem a (j z₀)) : False := by
      obtain_dep ⟨t,ht,_⟩ := (jf z₀ a).mp ha
      exact empty t ht
    have kE := image_ordinal_l j ji jf W₀.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZE₀))
      (cl_condition_height_l W₀ P).2.2.1
    obtain_dep ⟨u,Y,terminal⟩ := co_generic_terminal_l ZE₀ ow ok reg zeroE src
      (image_transitive_l j jf P.transitive) ((image_member_l j ji jf).mpr P.k.property)
      kE kp₀ rank' hist fixed fix
    obtain_dep ⟨a,ua,aΩ,aTrace⟩ := terminal.parameter_trace_l ZE₀ ow src
      (image_transitive_l j jf P.transitive) (memE.mpr P.a.property) (subE P) hist
    have same : a = A := ZE₀.1.eq_of_same_members _ _ fun x => by
      constructor
      · intro hx
        obtain ⟨y,yΩ,rfl⟩ := (jf k x).mp (aΩ x hx)
        obtain_dep ⟨q,gq,U,lt,yk⟩ := cofinal y yΩ
        obtain_dep ⟨f,zf,kf,af⟩ := marker q gq U lt
        exact (readA _).mpr ⟨q,gq,U,(aTrace _ f _ _ zf kf af _ (memE.mpr yk)).mp hx⟩
      · intro hx
        obtain_dep ⟨q,gq,U,xU⟩ := (readA x).mp hx
        obtain ⟨y,yU,rfl⟩ := (jf U.a.val x).mp xU
        obtain_dep ⟨r,gr,V,pr,qr⟩ := common p q gp gq P U
        have yV := (trace U V qr y (sub U y yU)).mp yU
        obtain_dep ⟨f,zf,kf,af⟩ := marker r gr V pr
        exact (aTrace _ f _ _ zf kf af _ (memE.mpr (sub V y yV))).mpr (memE.mpr yV)
    exact_pack ⟨T,Q,F,H,u,Y,hist,terminal,same ▸ ua,archives,keep,markers,common⟩
  refine_pack ⟨ZE₀,j,X,ji,jf,fun a => (gval_check_map_l pos.order W₀ generic gb j check a (j a)).mpr rfl,
    hX,ow,ok,reg,A,subA,readA,?_,roots,?_⟩
  · intro p q P Q gq pq T₀ Q₀ F₀ H₀ u₀ Y₀ T₁ Q₁ F₁ H₁ u₁ Y₁ hp hq v av
    exact co_generic_root_compare_l W₀ ZE₀ CM e ei ef j ji jf wf ow₀ (ew.symm ▸ hw) ow
      (ew.symm ▸ ek.symm ▸ hΩ) empty old P Q gq pq hp hq av
  intro p gp P T₀ Q₀ F₀ H₀ u₀ Y₀ T₁ Q₁ F₁ H₁ u₁ Y₁ hp hq
  obtain_dep ⟨q,gq,Q,pq,_⟩ := hp.directed p p gp gp P P
  obtain_dep ⟨v,av⟩ := hp.archives q Q pq
  obtain_dep ⟨T₂,Q₂,F₂,H₂,u₂,Y₂,hr⟩ := roots q gq Q
  have compare {T Q' F H u Y : E₀.Domain} (h : Co_generic_root_d W₀ ZE₀ j G A P T Q' F H u Y) :=
    co_generic_root_compare_l W₀ ZE₀ CM e ei ef j ji jf wf ow₀ (ew.symm ▸ hw) ow
      (ew.symm ▸ ek.symm ▸ hΩ) empty old P Q gq pq h hr av
  have ⟨_,x₀,_,g₀,_⟩ := compare hp
  have ⟨_,x₁,_,g₁,_⟩ := compare hq
  obtain_dep ⟨_,_,_,_,d,S,C,_,_,_,_,_,cone,_,root,_⟩ := hr.terminal
  let src := image_smem_l j ji jf (ZF.modelsKP W₀) (ZF.modelsKP ZE₀) Q.src
  have f := cone.elementary _ _ _ _ _ root hr.history.first src.1
  exact ⟨f.1.1.1.2 _ _ _ g₀ g₁,f.1.1.1.2 _ _ _ x₀ x₁⟩

end YesMetaZFC.SetTheory.Pmax
