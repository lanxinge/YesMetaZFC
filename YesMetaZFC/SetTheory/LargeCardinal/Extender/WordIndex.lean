import YesMetaZFC.SetTheory.LargeCardinal.Extender.SetCode
open scoped YesMetaZFC.Tactic.Slim

/-! # 有限幂子集包含传递整张有限列编号
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f i a b r n z t h D q p u v C : M.Domain}
variable {Q s a' b' ρ K A : M.Domain}

section
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Ea_subset_d.set_l {ω κ K X R K' Y S A}
    (subsets : Ea_subset_d ω κ X Y) (source : Ep_source_d I ω κ K X R)
    (target : Ep_source_d I ω κ K' Y S) (hA : M.mem A X) (sub : M.MemberSubset A κ) : M.mem A Y := by
  obtainₛ c from source.code
  obtainₛ d from target.code
  haveₛ⟨z, _, hz⟩ := source.omega.1.1
  haveₛ⟨f, C, hf, _, fn, values⟩ := sc_constant_l hZF source.omega source.transitive hc source.theory hA
    (source.transitive ω source.omega_mem z hz)
  have hfY := subsets.relation_l hZF source target hf (fun p hp => by
    haveₛ⟨a, ha, b, _, pair⟩ := fn.1 p hp
    exact ⟨a, sub a ha, b, ((values a b).mp ⟨p, pair, hp⟩).2.symm ▸ source.below z hz, pair⟩)
  balance [sc_function_domain_mem_l, target.omega, target.transitive, target.theory]

/-- 同一实际编号属于两源时，其定义域的任意源内子集均可搬运。 -/
theoremₛ Ea_subset_d.indexed_subset_l {ω κ K X R K' Y S A e T}
    (subsets : Ea_subset_d ω κ X Y) (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K' Y S) (hAY : M.mem A Y) (heX : M.mem e X) (heY : M.mem e Y)
    (inj : M.IsSetInjectionFromTo I e A κ) (hT : M.mem T X) (sub : M.MemberSubset T A) : M.mem T Y := by
  obtainₛ c from source.code
  obtainₛ d from target.code
  haveₛ⟨P, hP, ps⟩ := source.square_l hZF source.cardinal_mem
  let ρ : Env M 3 := ⟨Fin.cases T (Fin.cases κ (fun _ => e)), fun _ => κ⟩
  let φ : UnarySchema 3 := { code := closedₛ set! (p y z R) ⟪∃ x ∈ y, ∃ w ∈ z,
    ⌜rd_entry0_m⌝ₚ(x, w, R) ∧ ⌜kpair0_m⌝ₚ(p, w, w)⟫ }
  have read p : φ.denote ρ p ↔ ∃ a, M.mem a T ∧ ∃ x, M.mem x κ ∧ Rd_entry_d a x e ∧ KPair_d M p x x := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l hZF.1, kpair0_sat_l hZF.1]; rfl
  haveₛ⟨Q, hQ, qs⟩ := sc_separate_source_l I hZF source.omega source.transitive hc source.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))) ρ
    (Fin.cases hT (Fin.cases source.cardinal_mem (fun _ => heX))) hP
  have hQY := subsets.relation_l hZF source target hQ (fun p hp => (ps p).mp ((qs p).mp hp).1)
  have entry x : Rd_entry_d x x Q ↔ ∃ a, M.mem a T ∧ Rd_entry_d a x e := by
    constructor
    · rintro ⟨p, pair, hp⟩
      chaseₛ
    · rintro ⟨a, ha, hax⟩
      obtainₛ p from (I).total x x
      have hx := inj.1.output_mem_of_pairMember hax
      exact ⟨p, hp, (qs p).mpr ⟨(ps p).mpr ⟨x, hx, x, hx, hp⟩, (read p).mpr ⟨a, ha, x, hx, hax, hp⟩⟩⟩
  let η : Env M 3 := ⟨Fin.cases κ (Fin.cases e (fun _ => Q)), fun _ => κ⟩
  let ψ : UnarySchema 3 := {
    code := closedₛ set! (x y z u) ⟪∃ v ∈ y, ⌜rd_entry0_m⌝ₚ(x, v, z) ∧ ⌜rd_entry0_m⌝ₚ(v, v, u)⟫ }
  have decode a : ψ.denote η a ↔ ∃ x, M.mem x κ ∧ Rd_entry_d a x e ∧ Rd_entry_d x x Q := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1]; rfl
  haveₛ⟨B, hB, bs⟩ := sc_separate_source_l I hZF target.omega target.transitive hd target.theory ψ
    (by
      simp only [schema_read, ψ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))) η
    (Fin.cases target.cardinal_mem (Fin.cases heY (fun _ => hQY))) hAY
  have eq : B = T := hZF.1.eq_of_same_members B T (fun a => by
    rw [bs a, decode a]
    constructor
    · rintro ⟨_, x, _, hax, hx⟩
      haveₛ⟨b, hb, hbx⟩ := (entry x).mp hx
      balance [inj.2]
    · intro ha
      chaseₛ)
  exact eq ▸ hB

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {K' : M.Domain}
variable (sub : Ea_subset_d ω d X Y) (src : Ep_source_d I ω d K X R)
    (dst : Ep_source_d I ω d K' Y S)
include sub src dst

/-- 给每个码 i 记录其原像 t 的所有有序对。二元列的编号在两边都能读取，
即使两边给全部有限列选取的编号不同。第一张表单独记录已用码，保留空列。 -/
private theoremₛ ep_word_code_l (od : M.IsOrdinal d) (ex : M.mem e X)
    (idx : M.IsSetInjectionFromTo I e K d) :
    ∃ z o D f C Q, M.mem z Y ∧ M.mem o Y ∧ M.mem D Y ∧ M.mem f Y ∧
      M.mem C Y ∧ M.mem Q Y ∧
      ∀ t i, Rd_entry_d t i e ↔ M.mem t K ∧ M.mem i C ∧
        ∀ s, M.mem s D →
          ((∃ p, M.mem p t ∧ Ep_binary_pair_native_d d z o s p) ↔
            ∃ b, M.mem b d ∧ Rd_entry_d s b f ∧ Rd_entry_d i b Q) := by
  haveₛ⟨c,m⟩ := src.code
  haveₛ⟨z,hz,zw⟩ := src.omega.1.1
  haveₛ⟨o,so,ow⟩ := src.omega.1.2 z zw
  haveₛ⟨n,sn,nw⟩ := src.omega.1.2 o ow
  haveₛ⟨D,dx,space⟩ := src.space_l Z nw
  have dk : M.MemberSubset D K := fun t td => (src.finite_l k t).mpr
    ⟨n,nw,fn0_function_l k ((space t).mp td)⟩
  haveₛ⟨f,fx,fi⟩ := (Sc_index_d.of_injection_l k od idx).mono_l dk
    |>.restrict_l Z src.omega src.transitive m src.theory dx src.cardinal_mem ex
  have fy := sub.function_l Z src dst nw space fx (fn0_of_function_l k fi.1)
  let φ : UnarySchema 2 := {code := closedₛ set! (i K e) ⟪∃ t ∈ K, ⌜rd_entry0_m⌝ₚ(t,i,e)⟫}
  haveₛ⟨C,cx,cs⟩ := sc_separate_source_l I Z src.omega src.transitive m src.theory φ
    (by simp only [φ,schema_read]; exact .existsMem _ (rd_entry0_delta_l ..))
    envₛ[K,e] (by rowₛ [src.finite.mem_l, ex]) src.cardinal_mem
  have used i : M.mem i C ↔ M.mem i d ∧ ∃ t, M.mem t K ∧ Rd_entry_d t i e := by
    simp only [cs,φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have cy := sub.set_l Z src dst cx fun i h => ((used i).mp h).1
  let ψ : BinarySchema 7 := {code := closedₛ set! (b i K D e f d z o)
    ⟪∃ t ∈ K, ∃ s ∈ D, ⌜rd_entry0_m⌝ₚ(t,i,e) ∧ ⌜rd_entry0_m⌝ₚ(s,b,f) ∧
      ∃ p ∈ t, ⌜ep_binary_pair_m⌝ₚ(d,z,o,s,p)⟫}
  let ρ := envₛ[K,D,e,f,d,z,o]
  have read i b : ψ.denote ρ i b ↔ ∃ t, M.mem t K ∧ ∃ s, M.mem s D ∧
      Rd_entry_d t i e ∧ Rd_entry_d s b f ∧ ∃ p, M.mem p t ∧ Ep_binary_pair_native_d d z o s p := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,ep_binary_pair_read_l Z.1]
    rfl
  haveₛ⟨Q,qx,rel,qs⟩ := sc_relation_source_l Z src.omega src.transitive m src.theory ψ
    (by
      simp only [ψ,schema_read]
      exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj
        (rd_entry0_delta_l ..) (.existsMem _ (ep_binary_pair_delta_l ..))))))
    ρ (by rowₛ [src.finite.mem_l,dx,ex,fx,src.cardinal_mem,src.transitive _ src.omega_mem _ zw,
      src.transitive _ src.omega_mem _ ow]) src.cardinal_mem src.cardinal_mem
  have qy := sub.relation_l Z src dst qx (by
    intro p pq
    haveₛ⟨i,b,key⟩ := rel p pq
    obtain ⟨id',bd,_⟩ := (qs _ _).mp ⟨p,key,pq⟩
    exact ⟨i,id',b,bd,key⟩)
  have test t i (ti : Rd_entry_d t i e) s (sd : M.mem s D) :
      (∃ p, M.mem p t ∧ Ep_binary_pair_native_d d z o s p) ↔
        ∃ b, M.mem b d ∧ Rd_entry_d s b f ∧ Rd_entry_d i b Q := by
    constructor
    · intro h
      haveₛ⟨b,bd,sb⟩ := fi.1.2.2 _ sd
      exact ⟨b,bd,sb,(qs _ _).mpr ⟨idx.1.output_mem_of_pairMember ti,bd,
        (read _ _).mpr ⟨t,idx.1.input_mem_of_pairMember ti,s,sd,ti,sb,h⟩⟩⟩
    rintro ⟨b,_,sb,ib⟩
    haveₛ⟨u,_,v,_,ui,vb,h⟩ := (read _ _).mp ((qs _ _).mp ib).2.2
    exact idx.2 _ _ _ ui ti ▸ fi.2 _ _ _ vb sb ▸ h
  refine ⟨z,o,D,f,C,Q,dst.transitive _ dst.omega_mem _ zw,dst.transitive _ dst.omega_mem _ ow,
    dst.space_mem_l Z nw space,fy,cy,qy,fun t i => ⟨fun ti => ?_,?_⟩⟩
  · have tk := idx.1.input_mem_of_pairMember ti
    exact ⟨tk,(used _).mpr ⟨idx.1.output_mem_of_pairMember ti,t,tk,ti⟩,test t i ti⟩
  rintro ⟨tk,ic,spec⟩
  haveₛ⟨_,u,uk,ui⟩ := (used _).mp ic
  have point t (tk : M.mem t K) p (pt : M.mem p t) :
      ∃ s, M.mem s D ∧ Ep_binary_pair_native_d d z o s p := by
    haveₛ⟨r,rw,fn⟩ := (src.finite_l k _).mp tk
    haveₛ⟨a,ar,b,bd,key⟩ := (fn0_of_function_l k fn).1 p pt
    have ad := src.below _ (src.omega.transitive k _ rw _ ar)
    haveₛ⟨s,fs,za,ob⟩ := ep_two_values_l Z (fun eq => hz _ (eq.symm ▸ so.predecessor_mem))
      ((sn z).mpr (.inl so.predecessor_mem)) sn.predecessor_mem ad bd
    exact ⟨s,(space s).mpr fs,a,ad,b,bd,za,ob,key⟩
  have one s (sd : M.mem s D) p q (hp : Ep_binary_pair_native_d d z o s p)
      (hq : Ep_binary_pair_native_d d z o s q) : p = q := by
    haveₛ⟨a,_,b,_,za,ob,hp⟩ := hp
    haveₛ⟨a',_,b',_,za',ob',hq⟩ := hq
    have un := (fn0_function_l k ((space s).mp sd)).1.2
    exact kpair_unique_l M Z.1 hp (un _ _ _ za' za ▸ un _ _ _ ob' ob ▸ hq)
  suffices t = u from this.symm ▸ ui
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro pt
    haveₛ⟨s,sd,hp⟩ := point t tk _ pt
    haveₛ⟨q,qu,hq⟩ := (test u i ui s sd).mpr ((spec s sd).mp ⟨p,pt,hp⟩)
    exact one s sd _ _ hq hp ▸ qu
  intro pu
  haveₛ⟨s,sd,hp⟩ := point u uk _ pu
  haveₛ⟨q,qt,hq⟩ := (spec s sd).mpr ((test u i ui s sd).mp ⟨p,pu,hp⟩)
  exact one s sd _ _ hq hp ▸ qt

/-- 由有限幂子集的单向搬运，恢复原模型对所有有限列选取的整张单射。 -/
theoremₛ Ea_subset_d.word_index_l (od : M.IsOrdinal d) (ex : M.mem e X)
    (idx : M.IsSetInjectionFromTo I e K d) : M.mem e Y := by
  haveₛ⟨z,o,D,f,C,Q,zy,oy,dy,fy,cy,qy,code⟩ := ep_word_code_l Z sub src dst od ex idx
  haveₛ⟨c,m⟩ := dst.code
  have ky : M.mem K Y :=
    Z.1.eq_of_same_members K' K (fun t => (dst.finite_l k t).trans (src.finite_l k t).symm) ▸ dst.finite.mem_l
  let φ : BinarySchema 6 := {code := closedₛ set! (i t d z o D f Q)
    ⟪∀ s ∈ D, ((∃ p ∈ t, ⌜ep_binary_pair_m⌝ₚ(d,z,o,s,p)) ↔
      ∃ b ∈ d, ⌜rd_entry0_m⌝ₚ(s,b,f) ∧ ⌜rd_entry0_m⌝ₚ(i,b,Q))⟫}
  haveₛ⟨g,gy,rel,read⟩ := sc_relation_source_l Z dst.omega dst.transitive m dst.theory φ
    (by
      simp only [φ,schema_read]
      exact .forallMem _ (.iff (.existsMem _ (ep_binary_pair_delta_l ..))
        (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))
    envₛ[d,z,o,D,f,Q] (by rowₛ [dst.cardinal_mem,zy,oy,dy,fy,qy]) ky cy
  have eq : g = e := rel.eq_of_pairMember_iff Z.1 idx.1.1.1 fun t i => by
    change Rd_entry_d t i g ↔ Rd_entry_d t i e
    rw [read,code]
    simp only [φ,schema_eval,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,ep_binary_pair_read_l Z.1]
    rfl
  exact eq ▸ gy

/-- 有限幂逐层包含足以传递任意混合长度的列集。 -/
theoremₛ Ea_subset_d.words_l (od : M.IsOrdinal d) (ax : M.mem A X) (ak : M.MemberSubset A K) :
    M.mem A Y := by
  haveₛ⟨e,ex,idx⟩ := src.finite_index_l Z od
  have ky : M.mem K Y :=
    Z.1.eq_of_same_members K' K (fun t => (dst.finite_l k t).trans (src.finite_l k t).symm) ▸ dst.finite.mem_l
  exact sub.indexed_subset_l Z src dst ky ex (sub.word_index_l Z src dst od ex idx) idx ax ak

end YesMetaZFC.SetTheory.LargeCardinal
