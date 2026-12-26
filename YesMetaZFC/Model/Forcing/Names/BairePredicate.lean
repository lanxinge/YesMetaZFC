import YesMetaZFC.SetTheory.Descriptive.FilterReading
import YesMetaZFC.Model.Forcing.Automorphism.RealSetName
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.Tactic.Transfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 泛 Baire 谓词在实数名族上的重解释

标签表记录条件强迫的有限前缀。正侧证书同时量化所有成功解码的滤子，
因而在任何地模型自同构下都可搬运。这里只使用全体条件均为正的偏序。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Descriptive
universe u
variable {M : Structure.{u}}

noncomputable def ap_prefix_m : Formula 1 2 := Formula.subset (.bound 0) (.bound 1)

@[simp] theoremₛ ap_prefix_closed_l : ap_prefix_m.FreeClosed := by closedₛ [ap_prefix_m]

/-- 基准条件随自同构一起移动，且由实际判定条件保证属于滤子。 -/
set_predicate Ap_tag_d / ap_tag_m (P R τ p s) in M using ap_prefix_m, ap_prefix_closed_l :=
  ⟪∃ b ∈ P, Rd_entry_d(p, b, R) ∧ ∃ t, check_sat_l(b, s, t) ∧
    force_at_anchor_sat_l(rowₛ[t,τ], P, R, P, p, τ)⟫

set_predicate Ap_label_d / ap_label_m (ω P R τ L) in M :=
  ⟪∀ p ∈ P, ∀ n ∈ ω, ∀ s, Fn0_d(n, ω, s) → (Rd_entry_d(p, s, L) ↔ Ap_tag_d(P, R, τ, p, s))⟫

set_predicate Ap_side_d / ap_side_m (ω A P R τ p) in M :=
  ⟪∃ L, Ap_label_d(ω, P, R, τ, L) ∧ Ul_side_d(ω, A, P, R, L, p)⟫

/-- 只保留原谓词非空时的正侧条目。这使空谓词名在任意泛型中都直接解释为空集。 -/
set_predicate Ap_name_d / ap_name_m (ω A P R r α) in M :=
  ⟪name_sat_l(P, α) ∧ ∀ τ p, entry_sat_l(τ, p, α) ↔
    p ∈ P ∧ source_sat_l(R, r, τ, p) ∧ ¬ Formula.satisfies_isEmpty_iff(A) ∧ Ap_side_d(ω, A, P, R, τ, p)⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

theoremₛ ap_label_l {ω : M.Domain} (hw : M.IsOmega ω) (P R τ : M.Domain) :
    ∃ L, Ap_label_d ω P R τ L := by
  obtain ⟨S,fs⟩ := ZF.fseq_space_exists_l I hZF hw ω
  letₛ L := ⟪z ∈ (P × S as Y) | ∃ p ∈ P, ∃ s ∈ S, kpair_sat_l(z, p, s) ∧ Ap_tag_d(P, R, τ, p, s)⟫ using I
  refine ⟨L,fun p hp n hn s fn => ⟨?_,?_⟩⟩
  · rintro ⟨z,pair,h⟩
    obtain ⟨_,q,_,t,_,pair',tag⟩ := (hL z).mp h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact tag
  · intro tag
    have hs := (fs s).mpr ⟨n,hn,fn0_function_l (ZF.modelsKP hZF) fn⟩
    obtain ⟨z,pair⟩ := (I).total p s
    exact ⟨z,pair,(hL z).mpr ⟨(hY z).mpr ⟨p,hp,s,hs,pair⟩,p,hp,s,hs,pair,tag⟩⟩

theoremₛ ap_name_exists_l {P r : M.Domain} (name : Name_d M P r) (ω A R : M.Domain) :
    ∃ α, Ap_name_d ω A P R r α := by
  obtain ⟨S,hr,supp⟩ := name
  letₛ α := ⟪v ∈ (S × P as Y) | ∃ τ ∈ S, ∃ p ∈ P, kpair_sat_l(v, τ, p) ∧
    source_sat_l(R, r, τ, p) ∧ ¬ Formula.satisfies_isEmpty_iff(A) ∧ Ap_side_d(ω, A, P, R, τ, p)⟫ using I
  refine ⟨α,(name_unfold_l M (name_ops_l M hZF) P α).mpr ?_,fun τ p => ⟨?_,?_⟩⟩
  · intro v hv
    obtain ⟨_,τ,hτ,p,hp,pair,_⟩ := (hα v).mp hv
    exact ⟨τ,p,pair,hp,S,hτ,supp⟩
  · rintro ⟨v,pair,hv⟩
    obtain ⟨_,s,_,q,hq,pair',src,side⟩ := (hα v).mp hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨hq,src,side⟩
  · rintro ⟨hp,src,side⟩
    obtain ⟨b,hb,pb⟩ := src
    have hτ := (supp_entry_l M supp hr hb).1
    obtain ⟨v,pair⟩ := (I).total τ p
    exact ⟨v,pair,(hα v).mpr ⟨(hY v).mpr ⟨τ,hτ,p,hp,pair⟩,τ,hτ,p,hp,pair,⟨b,hb,pb⟩,side⟩⟩

variable {ω A P R r α F τ τ' p p' : M.Domain}

noncomputable def ap_env_l (t τ : M.Domain) : Env M 2 :=
  ⟨Fin.cases t (Fin.cases τ Fin.elim0),fun _ => τ⟩

private theoremₛ ap_tag_move_l (aut : Aut_d M P R P F) (nt : Name_d M P τ)
    (move : Nmap_d M F τ τ') (pp : Entry_d M p p' F)
    {s} (tag : Ap_tag_d P R τ p s) : Ap_tag_d P R τ' p' s := by
  obtain ⟨b,hb,pb,t,ct,force⟩ := tag
  obtain ⟨b',bb⟩ := aut.total b hb
  have hb' := (aut.domain b b' bb).2
  obtain ⟨t',ct',_⟩ := zf_check_l M hZF hb' s
  refine ⟨b',hb',(aut.order p b p' b' pp bb).mp pb,t',ct',?_⟩
  have check := check_name_l M (check_range_l M hZF) hb ct
  exact (aut_forces_closed_l hZF aut ap_prefix_m ap_prefix_closed_l
    (ap_env_l t τ) (ap_env_l t' τ')
    (Fin.cases check (Fin.cases nt (fun i => Fin.elim0 i)))
    (Fin.cases (aut_check_l hZF aut bb ct ct') (Fin.cases move (fun i => Fin.elim0 i))) pp).mp force

/-- 自同构下拉任意实际滤子，逐点保留其条件成员关系。 -/
theoremₛ ul_filter_pull_l (aut : Aut_d M P R P F) {H}
    (filter : Ul_filter_d P R H) :
    ∃ K, Ul_filter_d P R K ∧ ∀ q, M.mem q K ↔ ∃ b, M.mem b H ∧ Entry_d M q b F := by
  letₛ K := ⟪q ∈ P | ∃ b ∈ H, Rd_entry_d(q, b, F)⟫
  have keep q : M.mem q K ↔ ∃ b, M.mem b H ∧ Entry_d M q b F :=
    (hK q).trans ⟨And.right,fun h => ⟨h.elim (fun b v => (aut.domain q b v.2).1),h⟩⟩
  refine ⟨K,⟨fun q h => ((hK q).mp h).1,?_,?_,?_⟩,keep⟩
  · obtain ⟨b,hb,_⟩ := filter.2.1
    obtain ⟨q,qb⟩ := aut.onto b (filter.1 b hb)
    exact ⟨q,(keep q).mpr ⟨b,hb,qb⟩,id⟩
  · intro a ha b hb ab
    obtain ⟨u,hu,au⟩ := (keep a).mp ha
    obtain ⟨v,bv⟩ := aut.total b hb
    exact (keep b).mpr ⟨v,filter.2.2.1 u hu v (aut.domain b v bv).2 ((aut.order a b u v au bv).mp ab),bv⟩
  · intro a ha b hb
    obtain ⟨u,hu,au⟩ := (keep a).mp ha
    obtain ⟨v,hv,bv⟩ := (keep b).mp hb
    obtain ⟨w,hw,wu,wv⟩ := filter.2.2.2 u hu v hv
    obtain ⟨c,cw⟩ := aut.onto w (filter.1 w hw)
    exact ⟨c,(keep c).mpr ⟨w,hw,cw⟩,(aut.order c a w u cw au).mpr wu,(aut.order c b w v cw bv).mpr wv⟩

/-- 把无处稠密例外的避开要求送到目标，把实际解码滤子拉回源。 -/
theoremₛ Ap_side_d.move_l (hw : M.IsOmega ω) (aut : Aut_d M P R P F)
    (nt : Name_d M P τ) (move : Nmap_d M F τ τ') (pp : Entry_d M p p' F)
    (side : Ap_side_d ω A P R τ p) : Ap_side_d ω A P R τ' p' := by
  obtain ⟨L,lab,D,dense,correct⟩ := side
  obtain ⟨L',lab'⟩ := ap_label_l hZF hw P R τ'
  letₛ D' := ⟪z ∈ (ω × P as Y) | ∃ i ∈ ω, ∃ b ∈ P, kpair_sat_l(z, i, b) ∧
    ∃ a ∈ P, Rd_entry_d(a, b, F) ∧ Rd_entry_d(i, a, D)⟫ using I
  refine ⟨L',lab',D',?_,?_⟩
  · intro i hi q hq
    obtain ⟨a,aq⟩ := aut.onto q hq
    obtain ⟨b,hb,ba,ib⟩ := dense i hi a (aut.domain a q aq).1
    obtain ⟨c,bc⟩ := aut.total b hb
    obtain ⟨z,pair⟩ := (I).total i c
    have hc := (aut.domain b c bc).2
    exact ⟨c,hc,(aut.order b a c q bc aq).mp ba,z,pair,
      (hD' z).mpr ⟨(hY z).mpr ⟨i,hi,c,hc,pair⟩,i,hi,c,hc,pair,b,hb,bc,ib⟩⟩
  intro H filter hp meets x real read
  obtain ⟨K,filter',keep⟩ := ul_filter_pull_l hZF aut filter
  refine correct K filter' ((keep p).mpr ⟨p',hp,pp⟩) ?_ x real ?_
  · intro i hi
    obtain ⟨q,hq,z,pair,hz⟩ := meets i hi
    obtain ⟨_,j,_,b,_,pair',a,_,ab,ja⟩ := (hD' z).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨a,(keep a).mpr ⟨q,hq,ab⟩,ja⟩
  intro n hn s fs
  rw [read n hn s fs]
  constructor
  · rintro ⟨b,hb,bs⟩
    obtain ⟨a,ab⟩ := aut.onto b (filter.1 b hb)
    obtain ⟨G,inv,rev⟩ := aut_inverse_l hZF aut
    have nt' := nmap_name_l M hZF (fun p q h => (aut.domain p q h).2) move
    have tag := (lab' b (filter.1 b hb) n hn s fs).mp bs
    exact ⟨a,(keep a).mpr ⟨b,hb,ab⟩,(lab a (aut.domain a b ab).1 n hn s fs).mpr
      (ap_tag_move_l hZF inv nt' (aut_nmap_inverse_l hZF aut rev nt move) ((rev b a).mpr ab) tag)⟩
  · rintro ⟨a,ha,as'⟩
    obtain ⟨b,hb,ab⟩ := (keep a).mp ha
    exact ⟨b,hb,(lab' b (filter.1 b hb) n hn s fs).mpr
      (ap_tag_move_l hZF aut nt move ab ((lab a (filter'.1 a ha) n hn s fs).mp as'))⟩

theoremₛ name_entries_eq_l {s t} (hs : Name_d M P s) (ht : Name_d M P t)
    (same : ∀ a b, Entry_d M a b s ↔ Entry_d M a b t) : s = t := by
  have graph {x} (nx : Name_d M P x) : ∀ v, M.mem v x → ∃ a p, KPair_d M v a p := by
    intro v hv
    balance via [(name_unfold_l M (name_ops_l M hZF) P x).mp nx v hv]
  exact entry_ext_l M hZF.1 (graph hs) (graph ht) same

theoremₛ Ap_name_d.unique_l {β} (h : Ap_name_d ω A P R r α) (k : Ap_name_d ω A P R r β) : α = β :=
  name_entries_eq_l hZF h.1 k.1 fun a b => (h.2 a b).trans (k.2 a b).symm

private theoremₛ aut_name_fixed_l (aut : Aut_d M P R P F) (name : Name_d M P α)
    (stable : ∀ {s t p q}, Name_d M P s → Nmap_d M F s t → Entry_d M p q F →
      (Entry_d M s p α ↔ Entry_d M t q α)) : Nmap_d M F α α := by
  obtain ⟨β,image⟩ := nmap_exists_l M hZF F α
  have hβ := nmap_name_l M hZF (fun p q pq => (aut.domain p q pq).2) image
  have eq : β = α := name_entries_eq_l hZF hβ name (fun t q => by
    rw [nmap_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) image]
    constructor
    · rintro ⟨s,p,sp,st,pq⟩
      exact (stable (name_entry_l M name sp).1 st pq).mp sp
    · intro tq
      obtain ⟨nt,hq⟩ := name_entry_l M name tq
      obtain ⟨s,ns,st⟩ := aut_nmap_onto_l hZF aut nt
      obtain ⟨p,pq⟩ := aut.onto q hq
      exact ⟨s,p,(stable ns st pq).mpr tq,st,pq⟩)
  exact eq ▸ image

private theoremₛ ap_entry_move_l (hw : M.IsOmega ω) (aut : Aut_d M P R P F)
    (name : Ap_name_d ω A P R r α) (nr : Name_d M P r) (fixed : Nmap_d M F r r)
    (st : Nmap_d M F τ τ') (pq : Entry_d M p p' F) (entry : Entry_d M τ p α) :
    Entry_d M τ' p' α := by
  obtain ⟨_,⟨b,tb,pb⟩,ne,side⟩ := (name.2 τ p).mp entry
  obtain ⟨b',bb⟩ := aut.total b (name_entry_l M nr tb).2
  exact (name.2 τ' p').mpr ⟨(aut.domain p p' pq).2,
    ⟨b',(nmap_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) fixed τ' b').mpr
      ⟨τ,b,tb,st,bb⟩,(aut.order p b p' b' pq bb).mp pb⟩,
    ne,side.move_l hZF hw aut (name_entry_l M name.1 entry).1 st pq⟩

theoremₛ Ap_name_d.aut_fixed_l (hw : M.IsOmega ω) (aut : Aut_d M P R P F)
    (name : Ap_name_d ω A P R r α) (nr : Name_d M P r) (fixed : Nmap_d M F r r) :
    Nmap_d M F α α := by
  obtain ⟨G,inv,rev⟩ := aut_inverse_l hZF aut
  exact aut_name_fixed_l hZF aut name.1 fun {s t p q} ns st pq =>
    ⟨ap_entry_move_l hZF hw aut name nr fixed st pq,
     ap_entry_move_l hZF hw inv name nr (aut_nmap_inverse_l hZF aut rev nr fixed)
       (aut_nmap_inverse_l hZF aut rev ns st) ((rev q p).mpr pq)⟩

private theoremₛ aut_npair_fixed_l (aut : Aut_d M P R P F) {a b t}
    (na : Name_d M P a) (nb : Name_d M P b)
    (fa : Nmap_d M F a a) (fb : Nmap_d M F b b) (pair : Npair_d M P a b t) :
    Nmap_d M F t t := by
  apply aut_name_fixed_l hZF aut (npair_name_l M hZF na nb pair)
  intro s u p q ns su pq
  have read := npair_entry_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) pair
  have fix {x} (nx : Name_d M P x) (fx : Nmap_d M F x x) : s = x ↔ u = x := by
    constructor
    · rintro rfl
      exact nmap_unique_l M hZF.1 (check_ind_l M hZF) F s u s su fx
    · rintro rfl
      exact aut_nmap_injective_l hZF aut ns nx su fx
  rw [read,read,fix na fa,fix nb fb]
  exact and_congr_left fun _ => iff_of_true (aut.domain p q pq).1 (aut.domain p q pq).2

theoremₛ aut_nkpair_fixed_l (aut : Aut_d M P R P F) {a b t}
    (na : Name_d M P a) (nb : Name_d M P b)
    (fa : Nmap_d M F a a) (fb : Nmap_d M F b b) (pair : Nkpair_d M P a b t) :
    Nmap_d M F t t := by
  obtain ⟨x,y,hx,hy,h⟩ := pair
  exact aut_npair_fixed_l hZF aut (npair_name_l M hZF na na hx) (npair_name_l M hZF na nb hy)
    (aut_npair_fixed_l hZF aut na na fa fa hx) (aut_npair_fixed_l hZF aut na nb fa fb hy) h

/-- 重解释始终是给定实数族的子集，不需要任一侧的覆盖。 -/
theoremₛ Ap_name_d.subset_l (name : Ap_name_d ω A P R r α)
    (O : Cond_order_d M P R P) {G} (gen : Generic_d M P R P G)
    {Z W : (extension_l M hZF P R P G).Domain}
    (base : Qval_d M P R P G r Z) (value : Qval_d M P R P G α W) :
    (extension_l M hZF P R P G).MemberSubset W Z := by
  intro y hy
  obtain ⟨a,b,ab,hb,ay⟩ := (qval_mem_l O hZF gen value).mp hy
  exact source_val_l O hZF gen base ay ((name.2 a b).mp ab).2.1 hb

end YesMetaZFC.Model.Forcing.Internal
