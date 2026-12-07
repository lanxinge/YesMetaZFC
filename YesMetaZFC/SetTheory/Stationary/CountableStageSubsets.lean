import YesMetaZFC.SetTheory.Stationary.CountableCarrierFamily
import YesMetaZFC.Model.Forcing.Functions.CheckCompare
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! # 低塔扩张中旧集合的新子集 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 把检查子名消去后，接受表只含低秩的地面坐标与塔条件。 -/
theorem ct_name_accept_l (z : M.Models ZF) {A Q b τ P : M.Domain}
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP z)) P A Q) :
    ∃ F, M.MemberSubset F P ∧ ∀ d c, Rd_entry_d d c F ↔
      M.mem d A ∧ M.mem c Q ∧ ∃ t, Check_d M b d t ∧ Entry_d M t c τ := by
  let i := kp_pair_l (ZF.modelsKP z)
  let σ : Env M 2 := ⟨Fin.cases b (fun _ => τ),fun _ => τ⟩
  let a : Term 3 := .bound 1
  let k : Term 3 := .bound 2
  let v : Term 3 := .newest
  let φ : UnarySchema 2 := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,a,k,v]] set[3] ⟪∃ d c t, ⌜kpair0_m⌝ₚ(⌜v⌝ₛ,d,c) ∧ ⌜check_m⌝ₚ(⌜a⌝ₛ,d,t) ∧ ⌜rd_entry0_m⌝ₚ(t,c,⌜k⌝ₛ)⟫ }
  have sat v : φ.denote σ v ↔ ∃ d c t, KPair_d M v d c ∧ Check_d M b d t ∧ Entry_d M t c τ := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l z.1,check_sat_l M z.1,rd_entry0_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨F,hF⟩ := ZF.separation_exists_d z φ σ P
  refine ⟨F,fun _ hv => ((hF _).mp hv).1,fun d c => ⟨?_,?_⟩⟩
  · rintro ⟨v,pair,hv⟩
    obtain_dep ⟨d',hd,c',hc,pair'⟩ := (prod v).mp ((hF v).mp hv).1
    obtain_dep ⟨r,s,t,pair₀,ct,tc⟩ := (sat v).mp ((hF v).mp hv).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair₀
    exact ⟨hd,hc,t,ct,tc⟩
  · rintro ⟨hd,hc,t,ct,tc⟩
    obtain_dep ⟨v,pair⟩ := i.total d c
    exact ⟨v,pair,(hF v).mpr ⟨(prod v).mpr ⟨d,hd,c,hc,pair⟩,(sat v).mpr ⟨d,c,t,pair,ct,tc⟩⟩⟩

/-- 任意地面接受表在给定低塔上限制后，由真实检查名字求值。 -/
theorem ct_accept_name_l (z : M.Models ZF) {B Q b F : M.Domain} (hb : M.mem b Q) :
    ∃ τ, Ck_bound_d Q b B τ ∧ ∀ t c, Entry_d M t c τ ↔
      M.mem c Q ∧ ∃ d, M.mem d B ∧ Check_d M b d t ∧ Rd_entry_d d c F := by
  obtain_dep ⟨S,source,names⟩ := check_image_l z hb B
  let ρ : Env M 2 := ⟨fun i => [b,F].get i,fun _ => b⟩
  let φ : BinarySchema 2 := { code := closedₛ .existsE (.conj
    (check_m (.bound 3) .newest (.bound 2)) (rd_entry0_m .newest (.bound 1) (.bound 4))) }
  have read t c : φ.denote ρ t c ↔ ∃ d, Check_d M b d t ∧ Rd_entry_d d c F := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      check_sat_l M z.1,rd_entry0_sat_l z.1]
    rfl
  obtain_dep ⟨τ,_,inside,edge⟩ := name_comp_l M z φ ρ Q S names
  refine ⟨τ,?_,fun t c => (edge t c).trans ?_⟩
  · intro v hv
    obtain_dep ⟨t,c,ht,hc,pair,_⟩ := (inside v).mp hv
    obtain_dep ⟨d,hd,check⟩ := (source t).mp ht
    exact_pack ⟨t,c,d,pair,hc,hd,check⟩
  · constructor
    · rintro ⟨ht,hc,code⟩
      obtain_dep ⟨d,hd,check⟩ := (source t).mp ht
      obtain_dep ⟨d',check',accept⟩ := (read t c).mp code
      have eq := check_injective_l M z.1 (check_ind_l M z) (KP.exists_pair (ZF.modelsKP z)) b d d' t check check'
      exact ⟨hc,d,hd,check,eq.symm ▸ accept⟩
    · rintro ⟨hc,d,hd,check,accept⟩
      exact ⟨(source t).mpr ⟨d,hd,check⟩,hc,(read t c).mpr ⟨d,check,accept⟩⟩

/-- 在统一的地面表界内，解释全部且恰好解释此低塔扩张中的旧集合子集。 -/
theorem ct_subset_tables_l (z : M.Models ZF) {B K Q R o P : M.Domain}
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP z)) P B K)
    (subQ : M.MemberSubset Q K) (O : Cond_order_d M Q R o)
    {G : M.Domain → Prop} (g : Generic_d M Q R o G)
    (j : M.Domain → (extension_l M z Q R o G).Domain)
    (ground : ∀ a, Gval_d M Q R o G a (j a)) :
    (∀ y : (extension_l M z Q R o G).Domain, (extension_l M z Q R o G).MemberSubset y (j B) →
      ∃ F, M.MemberSubset F P ∧ ∀ d, (extension_l M z Q R o G).mem (j d) y ↔
        M.mem d B ∧ ∃ p, G p ∧ Rd_entry_d d p F) ∧
    ∀ F : M.Domain, ∃ y : (extension_l M z Q R o G).Domain, (extension_l M z Q R o G).MemberSubset y (j B) ∧
      ∀ d, (extension_l M z Q R o G).mem (j d) y ↔ M.mem d B ∧ ∃ p, G p ∧ Rd_entry_d d p F := by
  let V := extension_l M z Q R o G
  obtain_dep ⟨b,hb⟩ := g.inhabited
  have hbQ := (g.proper b hb).1
  obtain_dep ⟨l,lc,lf,li⟩ := check_map_l O z g hb
  have eq : l = j := funext fun a => (gval_check_map_l O z g hb l lc a (j a)).mp (ground a)
  subst j
  have memVal {τ : M.Domain} {y : V.Domain} (hτ : Ck_bound_d Q b B τ)
      (vy : Qval_d M Q R o G τ y) (d : M.Domain) :
      V.mem (l d) y ↔ M.mem d B ∧ ∃ t p, Check_d M b d t ∧ Entry_d M t p τ ∧ G p := by
    apply (hτ.value_l z O g l lc vy (l d)).trans
    exact ⟨fun ⟨a,t,p,ha,ct,edge,hp,eq⟩ => li eq ▸ ⟨ha,t,p,ct,edge,hp⟩,
      fun ⟨hd,t,p,ct,edge,hp⟩ => ⟨d,t,p,hd,ct,edge,hp,rfl⟩⟩
  constructor
  · intro y hy
    let I := kp_pair_l (ZF.modelsKP z)
    obtain_dep ⟨C,Qprod⟩ := ZF.exists_cartesianProduct z I B Q
    obtain_dep ⟨T,pool⟩ := ck_pool_exists_l z hbQ B
    obtain_dep ⟨a,ca,_,_⟩ := zf_check_l M z hbQ B
    obtain_dep ⟨τ,hτ,vy⟩ := pool.represent_l z O hbQ ca g (lc B a ca) hy
    obtain_dep ⟨F,hF,read⟩ := ct_name_accept_l z (b := b) (τ := τ) Qprod
    refine ⟨F,?_,fun d => (memVal ((pool τ).mp hτ) vy d).trans ⟨?_,?_⟩⟩
    · intro v hv
      obtain_dep ⟨d,hd,p,hp,dp⟩ := (Qprod v).mp (hF v hv)
      exact (prod v).mpr ⟨d,hd,p,subQ _ hp,dp⟩
    · rintro ⟨hd,t,p,ct,edge,hp⟩
      exact ⟨hd,p,hp,(read d p).mpr ⟨hd,(g.proper p hp).1,t,ct,edge⟩⟩
    · rintro ⟨hd,p,hp,dp⟩
      obtain_dep ⟨_,_,t,ct,edge⟩ := (read d p).mp dp
      exact_pack ⟨hd,t,p,ct,edge,hp⟩
  · intro F
    obtain_dep ⟨τ,hτ,read⟩ := ct_accept_name_l z (B := B) (F := F) hbQ
    obtain_dep ⟨y,vy⟩ := name_value_l (U := G) (R := R) (z := o) (hτ.name_l z hbQ)
    refine ⟨y,?_,fun d => (memVal hτ vy d).trans ⟨?_,?_⟩⟩
    · intro x hx
      obtain_dep ⟨d,_,_,hd,_,_,_,eq⟩ := (hτ.value_l z O g l lc vy x).mp hx
      exact (lf B x).mpr ⟨d,hd,eq⟩
    · rintro ⟨hd,t,p,ct,edge,hp⟩
      obtain_dep ⟨_,d',_,ct',accept⟩ := (read t p).mp edge
      have eq := check_injective_l M z.1 (check_ind_l M z) (KP.exists_pair (ZF.modelsKP z)) b d d' t ct ct'
      exact ⟨hd,p,hp,eq.symm ▸ accept⟩
    · rintro ⟨hd,p,hp,dp⟩
      obtain_dep ⟨t,ct,_,_⟩ := zf_check_l M z hbQ d
      exact_pack ⟨hd,t,p,ct,(read t p).mpr ⟨(g.proper p hp).1,d,hd,ct,dp⟩,hp⟩

end YesMetaZFC.SetTheory.Stationary

