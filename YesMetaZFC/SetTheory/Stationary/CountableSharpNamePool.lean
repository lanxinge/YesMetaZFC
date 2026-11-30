import YesMetaZFC.SetTheory.Stationary.CountableSharp
import YesMetaZFC.Model.Forcing.Ground.RankRealNames
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Syntax

/-! # sharp 全任务的实际低秩名称池 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP z)

/-- 小秩模型中的实数检查子集名字、有限配对和检查名字共同覆盖所有 sharp 任务。
    池由地面分离形成，故在选择 H 之前就已固定。 -/
theorem cr_task_name_pool_l {ω P θ V c R : M.Domain}
    (hw : M.IsOmega ω) (std : ∀ x, M.mem x ω → ∃ n, Num_d n x)
    (rank : V_d I θ V) (lim : M.IsLimitOrdinal θ) (src : Smem_d I c V R)
    (native : (smdl_structure_l I (R := R) src.1.2.1).Models ZF) (wV : M.mem ω V) (pV : M.mem P V) :
    ∃ W, M.MemberSubset W V ∧ (∀ s, M.mem s W → Name_d M P s) ∧
      ∀ {R b : M.Domain} {G : M.Domain → Prop} (O : Cond_order_d M P R b) (gen : Generic_d M P R b G),
        let E := extension_l M z P R b G
        ∀ {w A J : E.Domain}, Gval_d M P R b G ω w → (∀ x, E.mem x A → Fn0_d w w x) →
          Cr_task_domain_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O z gen))) w A J →
          ∀ t, E.mem t J → ∃ σ, M.mem σ W ∧ Qval_d M P R b G σ t := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let f : L.Domain → M.Domain := Subtype.val
  let K := kp_pair_l (ZF.modelsKP native)
  let kp := ZF.modelsKP z
  have tr := v_transitive_l I rank
  have fi : Function.Injective f := fun _ _ eq => Subtype.ext eq
  have ff := smem_full_l I src tr
  have fm {a b : L.Domain} : M.mem (f a) (f b) ↔ L.mem a b := image_member_l f fi ff
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => V⟩
  let φ : UnarySchema 1 := { code := closedₛ name_m (.bound 1) .newest }
  obtain ⟨W,sep⟩ := ZF.separation_exists_d z φ ρ V
  have pool s : M.mem s W ↔ M.mem s V ∧ Name_d M P s :=
    (sep s).trans (and_congr_right fun _ => readₛ name_sat_l M z.1 (ρ.push s) (.bound 1) .newest)
  refine ⟨W,fun s hs => ((pool s).mp hs).1,fun s hs => ((pool s).mp hs).2,?_⟩
  intro R' b G O gen E w A J wval real tasks t ht
  let zE := preserves_zf_l O z gen
  let IE := kp_pair_l (ZF.modelsKP zE)
  obtain ⟨p,hp⟩ := gen.inhabited
  have pP := (gen.proper p hp).1
  let p₀ : L.Domain := ⟨p,tr P pV p pP⟩
  let P₀ : L.Domain := ⟨P,pV⟩
  let w₀ : L.Domain := ⟨ω,wV⟩
  obtain ⟨e,ec,ef,ei⟩ := check_map_l O z gen hp
  have we : e ω = w := (gval_check_map_l O z gen hp e ec ω w).mp wval
  subst w
  have hwE := image_omega_l (hEN := zE.1) e ei ef z (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP zE)) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP zE) T (e ω))
  have hnum {x : M.Domain} {n : Nat} (hn : Num_d n x) : Num_d n (e x) := by
    let σ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
    exact (pc_num_sat_l zE.1 n (image_env_l e σ) .newest).mp
      ((delta0_image_l e ei ef (pc_num_delta_l n (.newest : Term 1)) σ).mp ((pc_num_sat_l z.1 n σ .newest).mpr hn))
  have ck (a : L.Domain) : ∃ s : L.Domain, Qval_d M P R' b G s.val (e a.val) := by
    obtain ⟨s,hs⟩ := check_exists_l L native.1 (check_ind_l L native) (check_ops_l L native) p₀ a
    exact ⟨s,ec a.val s.val (image_check_l f fi ff (ZF.modelsKP native) z.1 hs)⟩
  have np {a d v : L.Domain} (h : Npair_d L P₀ a d v) : Npair_d M P a.val d.val v.val := by
    intro q
    constructor
    · intro hq
      obtain ⟨k,hk,rfl⟩ := (ff v q).mp hq
      obtain ⟨p,hp,pair⟩ := (h k).mp hk
      exact ⟨p.val,fm.mpr hp,pair.imp (image_kpair_l f ff) (image_kpair_l f ff)⟩
    · rintro ⟨p,hp,pair⟩
      obtain ⟨p₀,hp₀,rfl⟩ := (ff P₀ p).mp hp
      have one (l : L.Domain) (h : KPair_d M q l.val p₀.val) : ∃ x : L.Domain, x.val = q := by
        obtain ⟨x,px⟩ := K.total l p₀
        exact ⟨x,kpair_unique_l M z.1 (image_kpair_l f ff px) h⟩
      obtain ⟨q₀,he⟩ : ∃ x : L.Domain, x.val = q := by
        exact pair.elim (one a) (one d)
      have pair₀ := pair.imp
        (fun h => (image_kpair_iff_l (ZF.modelsKP native) z.1 f fi ff).mpr (he.symm ▸ h))
        (fun h => (image_kpair_iff_l (ZF.modelsKP native) z.1 f fi ff).mpr (he.symm ▸ h))
      exact he ▸ fm.mpr ((h q₀).mpr ⟨p₀,hp₀,pair₀⟩)
  have pairName {a d : L.Domain} {x y t : E.Domain} (ax : Qval_d M P R' b G a.val x)
      (dy : Qval_d M P R' b G d.val y) (pair : KPair_d E t x y) :
      ∃ q : L.Domain, Qval_d M P R' b G q.val t := by
    obtain ⟨q,s,v,hs,hv,hq⟩ := nkpair_l L native P₀ a d
    have pq : Nkpair_d M P a.val d.val q.val := ⟨s.val,v.val,np hs,np hv,np hq⟩
    obtain ⟨r,qr⟩ := name_value_l (R := R') (z := b) (U := G)
      (nkpair_name_l M z (qval_name_l ax) (qval_name_l dy) pq)
    exact ⟨q,kpair_unique_l E zE.1 (nkpair_val_l O z gen pq ax dy qr) pair ▸ qr⟩
  obtain ⟨U,prod⟩ := ZF.exists_cartesianProduct native K w₀ w₀
  obtain ⟨W₀,pool₀⟩ := ck_pool_exists_l native ((fm (a := p₀) (b := P₀)).mp pP) U
  have wp := Smem_d.check_pool_l z src tr rank native pool₀
  have prodM := image_product_l (hEN := z.1) (hPN := KP.exists_pair kp) f fi ff prod
  have prodE := image_product_l (hEN := zE.1) (hPN := KP.exists_pair (ZF.modelsKP zE)) e ei ef prodM
  obtain ⟨d,check,_,_⟩ := zf_check_l M z pP U.val
  have realName x (hx : E.mem x A) : ∃ σ : L.Domain, Qval_d M P R' b G σ.val x := by
    have sub : E.MemberSubset x (e U.val) := by
      intro v hv
      obtain ⟨a,ha,d,hd,pair⟩ := (real x hx).1 v hv
      exact (prodE v).mpr ⟨a,ha,d,hd,pair⟩
    obtain ⟨σ,hσ,sx⟩ := wp.represent_l z O pP check gen (ec U.val d check) sub
    obtain ⟨s,_,rfl⟩ := (ff W₀ σ).mp hσ
    exact ⟨s,sx⟩
  obtain ⟨C,Q,T,codes,params,labels,domain⟩ := tasks
  obtain ⟨a,ha,q,hq,hpair⟩ := (domain t).mp ht
  obtain ⟨c,hc,n,hn,ca⟩ := (labels a).mp ha
  obtain ⟨m,hm,qf⟩ := (params q).mp hq
  obtain ⟨C₀,codes₀⟩ := scode_exists_l I z hw
  have C₀V := scode_rank_mem_l z hw lim rank wV codes₀
  have same := scode_unique_l IE zE.1 codes (image_scode_l e ei ef z zE hw hwE codes₀)
  obtain ⟨c₀,hc₀,rfl⟩ := (ef C₀ c).mp (same ▸ hc)
  obtain ⟨n₀,hn₀,rfl⟩ := (ef ω n).mp hn
  obtain ⟨m₀,hm₀,rfl⟩ := (ef ω m).mp hm
  obtain ⟨l,nm⟩ := std m₀ hm₀
  obtain ⟨cs,cv⟩ := ck ⟨c₀,tr C₀ C₀V c₀ hc₀⟩
  obtain ⟨ns,nv⟩ := ck ⟨n₀,tr ω wV n₀ hn₀⟩
  obtain ⟨as,av⟩ := pairName cv nv ca
  obtain ⟨xs,rg,xA⟩ := wt_seq_decode_l IE (ZF.modelsKP zE) (hnum nm) qf
  have coord (j : Fin l) : ∃ s : L.Domain, ∃ x : E.Domain, Qval_d M P R' b G s.val x ∧
      ∃ i, Num_d j.val i ∧ KPair_d E x i (xs j) := by
    obtain ⟨i,ni⟩ := num_exists_l kp j.val
    obtain ⟨inm,iv⟩ := ck ⟨i,tr ω wV i (num_mem_l z.1 hw ni)⟩
    obtain ⟨a,ax⟩ := realName (xs j) (xA j)
    obtain ⟨x,pair⟩ := IE.total (e i) (xs j)
    obtain ⟨s,sx⟩ := pairName iv ax pair
    exact ⟨s,x,sx,e i,hnum ni,pair⟩
  obtain ⟨s,hs⟩ := wt_collect_l fun j => coord j
  obtain ⟨x,hx⟩ := wt_collect_l hs
  obtain ⟨b₁,hb₁⟩ := wt_collect_l (fun j => K.total (s j) p₀)
  obtain ⟨q₀,hq₀⟩ := wt_set_l (ZF.modelsKP native) b₁
  have members v : M.mem v q₀.val ↔ ∃ j, KPair_d M v (s j).val p := by
    constructor
    · intro hv
      obtain ⟨y,hy,rfl⟩ := (ff q₀ v).mp hv
      obtain ⟨j,rfl⟩ := (hq₀ y).mp hy
      exact ⟨j,image_kpair_l f ff (hb₁ j)⟩
    · rintro ⟨j,hj⟩
      have eq := kpair_unique_l M z.1 (image_kpair_l f ff (hb₁ j)) hj
      exact eq ▸ fm.mpr ((hq₀ _).mpr ⟨j,rfl⟩)
  have qname := (name_unfold_l M (name_ops_l M z) P q₀.val).mpr (fun v hv => by
    obtain ⟨j,pair⟩ := (members v).mp hv
    exact ⟨(s j).val,p,pair,pP,qval_name_l (hx j).1⟩)
  obtain ⟨q',qv⟩ := name_value_l (U := G) (R := R') (z := b) qname
  have vals v : E.mem v q' ↔ ∃ j, x j = v := by
    constructor
    · intro hv
      obtain ⟨a,p,⟨b,pair,hb⟩,_,av⟩ := (qval_mem_l O z gen qv).mp hv
      obtain ⟨j,hj⟩ := (members b).mp hb
      obtain ⟨e,_⟩ := kpair_injective_l M hj pair
      exact ⟨j,qval_unique_l (hx j).1 (e.symm ▸ av)⟩
    · rintro ⟨j,rfl⟩
      have pair := image_kpair_l f ff (hb₁ j)
      exact (qval_mem_l O z gen qv).mpr ⟨(s j).val,p,⟨(b₁ j).val,pair,(members _).mpr ⟨j,pair⟩⟩,hp,(hx j).1⟩
  have qe : q' = q := by
    apply zE.1.eq_of_same_members
    intro v
    refine (vals v).trans ⟨?_,?_⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,ni,pair⟩ := (hx j).2
      obtain ⟨b,pb,hb⟩ := (rg.entries i (xs j)).mpr ⟨j,ni,rfl⟩
      exact kpair_unique_l E zE.1 pb pair ▸ hb
    · intro hv
      obtain ⟨i,y,pair⟩ := qf.1.1 v hv
      obtain ⟨j,ni,rfl⟩ := (rg.entries i y).mp ⟨v,pair,hv⟩
      obtain ⟨i',ni',pair'⟩ := (hx j).2
      exact ⟨j,kpair_unique_l E zE.1 (num_unique_l zE.1 ni' ni ▸ pair') pair⟩
  obtain ⟨τ,tt⟩ := pairName av (qe ▸ qv) hpair
  exact ⟨τ.val,(pool τ.val).mpr ⟨τ.property,qval_name_l tt⟩,tt⟩

/-- club 与序数枚举图只需旧的序数或平方作界。检查子集名字在低秩源内形成，
    原 H 的实际值可沿同一名字递归进入共同模型。 -/
theorem cr_capture_bounded_value_l {F : Structure.{v}} (zF : F.Models ZF)
    {P R b μ V c S d : M.Domain} (rank : V_d I μ V) (lim : M.IsLimitOrdinal μ) (src : Smem_d I c V S)
    (native : (smdl_structure_l I (R := S) src.1.2.1).Models ZF) (PV : M.mem P V) (dV : M.mem d V)
    (acc : Acc M.mem V) (O : Cond_order_d M P R b) {G : M.Domain → Prop} (gen : Generic_d M P R b G)
    (e : M.Domain → (extension_l M z P R b G).Domain) (base : ∀ a, Gval_d M P R b G a (e a))
    (i : M.Domain → F.Domain) (ii : Function.Injective i)
    (fi : ∀ a y, F.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y)
    (j : (extension_l M z P R b G).Domain → F.Domain)
    (fj : ∀ a y, F.mem y (j a) ↔ ∃ x, (extension_l M z P R b G).mem x a ∧ j x = y)
    {H T : F.Domain} (hH : F.MemberSubset H (i P)) (hits : ∀ p, G p ↔ F.mem (i p) H)
    (tr : F.TransitiveSet T) (HT : F.mem H T) (fixed : ∀ a, M.mem a V → F.mem (i a) T)
    {nt : Nonempty {x // F.mem x T}} (zT : (rt_model_l T nt).Models ZF)
    {x : (extension_l M z P R b G).Domain} (xd : (extension_l M z P R b G).MemberSubset x (e d)) :
    ∃ τ, M.mem τ V ∧ Qval_d M P R b G τ x ∧ F.mem (j x) T := by
  obtain ⟨p,hp⟩ := gen.inhabited
  have pP := (gen.proper p hp).1
  obtain ⟨e',ck,_,_⟩ := check_map_l O z gen hp
  have eq : e' = e := funext fun a => (gval_check_map_l O z gen hp e' ck a (e a)).mp (base a)
  subst e'
  let L := smdl_structure_l I (R := S) src.1.2.1
  let trV := v_transitive_l I rank
  let d₀ : L.Domain := ⟨d,dV⟩
  let P₀ : L.Domain := ⟨P,PV⟩
  let p₀ : L.Domain := ⟨p,trV P PV p pP⟩
  have pP₀ : L.mem p₀ P₀ := (src.2 p P).mpr ⟨p₀.property,PV,pP⟩
  obtain ⟨W,pool⟩ := ck_pool_exists_l native pP₀ d₀
  have wp := Smem_d.check_pool_l z src trV rank native pool
  obtain ⟨s,sc,_,_⟩ := zf_check_l M z pP d
  obtain ⟨τ,τW,τx⟩ := wp.represent_l z O pP sc gen (ck d s sc) xd
  have τV := trV W.val W.property τ τW
  obtain ⟨S,SV,τS,supp⟩ := np_small_support_l z rank lim τV (qval_name_l τx)
  obtain ⟨_,_,_,_,_,_,_,val⟩ := nv_generic_in_transitive_l z zF O gen i ii fi j fj supp τS hits hH tr HT
    (fixed S SV) zT (acc.inv τV) τx
  exact ⟨τ,τV,τx,val⟩

/-- 原 H 扩张的实际 club 和枚举图，在比较高度低于秩界时一起进入共同传递模型。 -/
theorem cr_capture_sharp_club_l {F : Structure.{v}} (zF : F.Models ZF)
    {P R b μ V c S : M.Domain} (rank : V_d I μ V) (lim : M.IsLimitOrdinal μ) (src : Smem_d I c V S)
    (native : (smdl_structure_l I (R := S) src.1.2.1).Models ZF) (PV : M.mem P V)
    (acc : Acc M.mem V) (O : Cond_order_d M P R b) {G : M.Domain → Prop} (gen : Generic_d M P R b G)
    (e : M.Domain → (extension_l M z P R b G).Domain) (base : ∀ a, Gval_d M P R b G a (e a))
    (i : M.Domain → F.Domain) (ii : Function.Injective i)
    (fi : ∀ a y, F.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y)
    (j : (extension_l M z P R b G).Domain → F.Domain)
    (fj : ∀ a y, F.mem y (j a) ↔ ∃ x, (extension_l M z P R b G).mem x a ∧ j x = y)
    {H T : F.Domain} (hH : F.MemberSubset H (i P)) (hits : ∀ p, G p ↔ F.mem (i p) H)
    (tr : F.TransitiveSet T) (HT : F.mem H T) (fixed : ∀ a, M.mem a V → F.mem (i a) T)
    {nt : Nonempty {x // F.mem x T}} (zT : (rt_model_l T nt).Models ZF)
    {ω A δ D K g : (extension_l M z P R b G).Domain}
    (δμ : (extension_l M z P R b G).mem δ (e μ))
    (sharp : Cr_sharp_at_d (preserves_zf_l O z gen) ω A δ D K g) : F.mem (j K) T ∧ F.mem (j g) T := by
  let E := extension_l M z P R b G
  let zE := preserves_zf_l O z gen
  obtain ⟨p,hp⟩ := gen.inhabited
  obtain ⟨e',ec,ef,ei,ords⟩ := check_map_ordinals_l O z gen hp
  have eq : e' = e := funext fun a => (gval_check_map_l O z gen hp e' ec a (e a)).mp (base a)
  subst e'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,club,en,inc,_,_⟩ := sharp
  obtain ⟨a,oa,rfl⟩ := (ords δ).mp inc.1.1.1
  have aμ := (image_member_l e ei ef).mp δμ
  have aV := ZF.v_ordinal_mem_l I z rank aμ
  have capture {b : M.Domain} {x : E.Domain} (bV : M.mem b V) (hx : E.MemberSubset x (e b)) : F.mem (j x) T :=
    (cr_capture_bounded_value_l z zF rank lim src native PV bV acc O gen e base i ii fi j fj hH hits tr HT fixed zT hx).elim
      fun _ h => h.2.2
  obtain ⟨b,prod⟩ := ZF.exists_cartesianProduct z I a a
  have bV := ZF.v_product_mem_l I z rank lim aV aV prod
  have prod' := image_product_l (hEN := zE.1) (hPN := KP.exists_pair (ZF.modelsKP zE)) e ei ef prod
  refine ⟨capture aV club.1.1,capture bV ?_⟩
  intro v hv
  obtain ⟨x,y,pair⟩ := en.1.1 v hv
  have entry := show E.PairMember (kp_pair_l (ZF.modelsKP zE)) x y g from ⟨v,pair,hv⟩
  exact (prod' v).mpr ⟨x,en.input_mem_of_pairMember entry,y,club.1.1 y (en.output_mem_of_pairMember entry),pair⟩

/-- 从实际秩段生成任务名池，同时捕获右侧两张 club 资料。最终比较只在共同模型里用正则性。 -/
theorem cr_sharp_transport_rank_l {N : Structure.{v}} {F : Structure.{w}} (zN : N.Models ZF) (zF : F.Models ZF)
    {P R b μ V c S θ V₀ c₀ S₀ w σw σA σδ : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M P R b) (gen : Generic_d M P R b G)
    (rank : V_d I μ V) (lim : M.IsLimitOrdinal μ) (src : Smem_d I c V S)
    (native : (smdl_structure_l I (R := S) src.1.2.1).Models ZF) (PV : M.mem P V) (acc : Acc M.mem V)
    (θμ : M.mem θ μ) (small : V_d I θ V₀) (lim₀ : M.IsLimitOrdinal θ) (src₀ : Smem_d I c₀ V₀ S₀)
    (native₀ : (smdl_structure_l I (R := S₀) src₀.1.2.1).Models ZF)
    (hw : M.IsOmega w) (w₀V : M.mem w V₀) (p₀V : M.mem P V₀)
    (e : M.Domain → (extension_l M z P R b G).Domain) (base : ∀ a, Gval_d M P R b G a (e a))
    (i : M.Domain → F.Domain) (ii : Function.Injective i) (fi : ∀ a y, F.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y)
    (l : N.Domain → F.Domain) (li : Function.Injective l) (fl : ∀ a y, F.mem y (l a) ↔ ∃ x, N.mem x a ∧ l x = y)
    (j : (extension_l M z P R b G).Domain → F.Domain) (ji : Function.Injective j)
    (fj : ∀ a y, F.mem y (j a) ↔ ∃ x, (extension_l M z P R b G).mem x a ∧ j x = y)
    {H T : F.Domain} (hH : F.MemberSubset H (i P)) (hits : ∀ p, G p ↔ F.mem (i p) H)
    (tr : F.TransitiveSet T) (HT : F.mem H T) (fixed : ∀ a, M.mem a V → F.mem (i a) T)
    {nt : Nonempty {x // F.mem x T}} (zt : (rt_model_l T nt).Models ZF)
    {ω₀ A₀ δ₀ d₀ H₀ g₀ : N.Domain} {A δ d H₁ g₁ : (extension_l M z P R b G).Domain}
    (wv : Qval_d M P R b G σw (e w)) (av : Qval_d M P R b G σA A) (dv : Qval_d M P R b G σδ δ)
    (ew : l ω₀ = j (e w)) (eA : l A₀ = j A) (eδ : l δ₀ = j δ)
    (wT : F.mem (l ω₀) T) (aT : F.mem (l A₀) T) (δT : F.mem (l δ₀) T)
    (reg : (rt_model_l T nt).IsRegularCardinal (kp_pair_l (ZF.modelsKP zt)) ⟨l δ₀,δT⟩)
    (regH : (extension_l M z P R b G).IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l O z gen))) δ)
    (δμ : (extension_l M z P R b G).mem δ (e μ))
    (left : Cr_sharp_at_d zN ω₀ A₀ δ₀ d₀ H₀ g₀)
    (right : Cr_sharp_at_d (preserves_zf_l O z gen) (e w) A δ d H₁ g₁)
    (H₀T : F.mem (l H₀) T) (g₀T : F.mem (l g₀) T) :
    ∃ τ S, M.mem τ V ∧ M.mem S V ∧ M.mem τ S ∧ Supp_d M P S ∧ Qval_d M P R b G τ d ∧
      F.mem (j d) T ∧ l d₀ = j d := by
  let E := extension_l M z P R b G
  have V₀V := ZF.v_mem_l I z small rank θμ
  have wV := v_transitive_l I rank V₀ V₀V w w₀V
  have nums x (h : Acc M.mem x) : M.mem x w → ∃ n, Num_d n x := by
    induction h with
    | intro x _ ih =>
      intro hx
      by_cases ne : ∃ p, M.mem p x
      · obtain ⟨p,hp,succ⟩ := Structure.IsOmega.exists_predecessor_of_mem_of_nonempty z hw hx ne
        obtain ⟨n,hn⟩ := ih p succ.predecessor_mem hp
        exact ⟨n+1,p,hn,succ⟩
      · exact ⟨0,fun p hp => ne ⟨p,hp⟩⟩
  have std x (hx : M.mem x w) := nums x ((acc.inv wV).inv hx) hx
  obtain ⟨W,WV₀,names,cover⟩ := cr_task_name_pool_l z hw std small lim₀ src₀ native₀ w₀V p₀V
  have WV := v_subset_mem_l I rank V₀V WV₀
  obtain ⟨H₁T,g₁T⟩ := cr_capture_sharp_club_l z zF rank lim src native PV acc O gen e base i ii fi j fj hH hits tr HT fixed zt δμ right
  have covers x (hx : E.mem x d) : ∃ τ, M.mem τ W ∧ Qval_d M P R b G τ x := by
    obtain ⟨S,X,c,R,J,_,_,_,real,_,_,_,tasks,_,_,_,bp,_⟩ := right
    exact cover O gen (base w) real tasks x ((bp x).mp hx).1
  exact cr_sharp_transport_compare_l z zN zF O gen rank lim PV WV acc names i ii fi l li fl j ji fj hH hits
    tr HT fixed zt wv av dv ew eA eδ wT aT δT reg regH left right H₀T g₀T H₁T g₁T covers

end YesMetaZFC.SetTheory.Stationary
