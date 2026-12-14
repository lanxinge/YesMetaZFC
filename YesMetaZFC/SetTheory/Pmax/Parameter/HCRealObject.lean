import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealCollapse
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs

/-! # 遗传可数对象的有根实数码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive Relative
universe u
variable {M : Structure.{u}}

/-- 对象的实际可数传递覆盖，证书只检查传递性、成员和计数单射。 -/
set_predicate Kc_cover_d / kc_cover_m (ω T h x) in M :=
  ⟪(∀ a ∈ T, ∀ c ∈ a, c ∈ T) ∧ x ∈ T ∧ Fn0_d(T,ω,h) ∧
    ∀ a ∈ T, ∀ c ∈ T, ∀ i ∈ ω, rd_entry0_sat_l(a,i,h) → rd_entry0_sat_l(c,i,h) →
      Formula.satisfies_extensionalEq_iff_eq(a,c)⟫

theoremₛ kc_cover_delta_l {n} (ω T h x : Term n) : (kc_cover_m ω T h x).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem _ _))) (.conj (.mem _ _) (.conj (fn0_delta_l ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.atom _ _ _))))))))

theoremₛ Kc_iso_d.fn_l {ω z f g b D Y F x : M.Domain} (h : Kc_iso_d ω z f g b D Y F x) :
    Fn0_d D Y F := h.2.2.2.2.1

theoremₛ Kc_iso_d.root_l {ω z f g b D Y F x} (h) :
    Rd_entry_d z x F := h.2.2.2.2.2.2.2.1

theoremₛ Kc_iso_d.inj_l {ω z f g b D Y F x i j a}
    (h) (ia : Rd_entry_d i a F) (ja : Rd_entry_d j a F) : i = j :=
  h.2.2.2.2.2.2.1 i (h.fn_l.bound_l ia).1 j (h.fn_l.bound_l ja).1 a (h.fn_l.bound_l ia).2 ia ja

theoremₛ Kc_iso_d.edge_l {ω z f g b D Y F x i j a c}
    (h ia) (jc : Rd_entry_d j c F) :
    Kc_edge_d f g b i j ↔ M.mem a c :=
  h.2.2.2.2.2.2.2.2 i (h.fn_l.bound_l ia).1 j (h.fn_l.bound_l jc).1
    a (h.fn_l.bound_l ia).2 c (h.fn_l.bound_l jc).2 ia jc

theoremₛ Kc_iso_d.child_l {ω z f g b D Y F x j c a}
    (h jc) (ac : M.mem a c) :
    ∃ i, M.mem i ω ∧ Rd_entry_d i a F ∧ Kc_edge_d f g b i j := by
  have aY := h.2.2.2.1 c (h.fn_l.bound_l jc).2 a ac
  obtain_dep ⟨i,iD,ia⟩ := h.2.2.2.2.2.1 a aY
  exact ⟨i,h.1 i iD,ia,(h.edge_l ia jc).mpr ac⟩

/-- KP 已足以反转同构图，把实际坍塌值域计数到原 ω 中。 -/
theoremₛ Kc_iso_d.cover_kp_l (kp : M.Models KP) {ω z f g b D T F x : M.Domain}
    (h : Kc_iso_d ω z f g b D T F x) : ∃ e, Kc_cover_d ω T e x := by
  let δ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let φ := S1_binary.of_delta0 δ
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat a i : φ.schema.denote ρ a i ↔ Rd_entry_d i a F :=
    (S1_binary.of_delta0_sat_l ..).trans (readₛ rd_entry0_sat_l kp.1 ..)
  obtain_dep ⟨e,ef,read⟩ := s1_function_l kp φ ρ T ω
    (fun a ha => (h.2.2.2.2.2.1 a ha).imp fun i hi => (sat a i).mpr hi.2)
    (fun a ha i j hi hj => by
      have ia := (sat a i).mp hi
      have ja := (sat a j).mp hj
      balance [h.2.2.2.2.2.2.1, (h.fn_l.bound_l ia).1, (h.fn_l.bound_l ja).1])
    (fun a _ i hi => h.1 i (h.fn_l.bound_l ((sat a i).mp hi)).1)
  refine ⟨e,h.2.2.2.1,(h.fn_l.bound_l h.root_l).2,ef,fun a _ c _ i _ ai ci => ?_⟩
  exact (fn0_function_l kp h.fn_l).1.2 i a c
    ((sat a i).mp ((read a i).mp ai).2) ((sat c i).mp ((read c i).mp ci).2)

set_predicate Kc_swap_d / kc_swap_m (z t i j) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,t) ∧ Formula.satisfies_extensionalEq_iff_eq(j,z)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ Formula.satisfies_extensionalEq_iff_eq(j,t)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(i,t) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(i,z) ∧
      Formula.satisfies_extensionalEq_iff_eq(j,i))⟫

theoremₛ kc_swap_delta_l {n} (z t i j : Term n) : (kc_swap_m z t i j).IsDelta0 :=
  .disj (.conj (.atom ..) (.atom ..)) (.disj (.conj (.atom ..) (.atom ..))
    (.conj (.neg (.atom ..)) (.conj (.neg (.atom ..)) (.atom ..))))

private theoremₛ kc_swap_symm_l {z t i j : M.Domain} (h : Kc_swap_d z t i j) : Kc_swap_d z t j i := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨ht,hz,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inr ⟨ht,hz,rfl⟩)

private theoremₛ kc_swap_unique_l {z t i j k} (h) (g : Kc_swap_d z t i k) :
    j = k := by
  rcases h with ⟨ht,rfl⟩ | ⟨hz,rfl⟩ | ⟨ht,hz,rfl⟩ <;>
    rcases g with ⟨ht',rfl⟩ | ⟨hz',rfl⟩ | ⟨ht',hz',rfl⟩
  · rfl
  · exact hz'.symm.trans ht
  · exact (ht' ht).elim
  · exact ht'.symm.trans hz
  · rfl
  · exact (hz' hz).elim
  · exact (ht ht').elim
  · exact (hz hz').elim
  · rfl

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 可数传递覆盖的存在与原 H(ω₁) 定义等价。 -/
theoremₛ kc_cover_hmem_l {ω ν x} (hν : M.IsHartogsNumber I ν ω) (wν : M.mem ω ν) :
    (∃ T h, Kc_cover_d ω T h x) ↔ Hmem_d I ν x := by
  constructor
  · rintro ⟨T,h,cover⟩
    have fn := fn0_function_l kp cover.2.2.1
    have inj : M.IsSetInjective I h := fun a c i ai ci =>
      cover.2.2.2 a (fn.input_mem_of_pairMember ai) c (fn.input_mem_of_pairMember ci) i
        (fn.output_mem_of_pairMember ai) ai ci
    exact ZF.hmem_of_transitive_l I Z cover.1 cover.2.1 wν ⟨h,fn,inj⟩
  · rintro ⟨T,μ,t,μν,h⟩
    obtain_dep ⟨e,ei⟩ := h
    obtain_dep ⟨j,ji⟩ := (hν.2 μ (hν.1.mem μν)).mp μν
    obtain_dep ⟨k,kf,ki⟩ := ZF.exists_compositionInjection Z I ei ji
    exact_pack ⟨T,k,t.1,t.2.1,fn0_of_function_l kp kf,fun a _ c _ i _ => ki a c i⟩

/-- 将基点原编号与零交换，其余图条目保持不变。 -/
theoremₛ kc_root_index_l {ω z T h x} (zw : M.mem z ω) (cover : Kc_cover_d ω T h x) :
    ∃ t D F, M.mem t ω ∧ M.MemberSubset D ω ∧ M.IsSetBijectionFromTo I F D T ∧ Rd_entry_d z x F ∧
      ∀ i a, Rd_entry_d i a F ↔ M.mem a T ∧ ∃ j, M.mem j ω ∧ Rd_entry_d a j h ∧ Kc_swap_d z t j i := by
  classical
  obtain_dep ⟨t,tw,xt⟩ := cover.2.2.1.2.1 x cover.2.1
  let body : Formula 1 6 := Formula.existsMem (.bound 2)
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 6))
      (kc_swap_m (.bound 4) (.bound 5) .newest (.bound 1)))
  have fn := fn0_function_l kp cover.2.2.1
  obtainₛ e, ef, edge := ⟪a ∈ T ↦ i ∈ ω | ∃ j ∈ ω, Rd_entry_d(a, j, h) ∧ Kc_swap_d(z, t, j, i)⟫ using I
  case total =>
    intro a aT
    obtain_dep ⟨j,jw,aj⟩ := cover.2.2.1.2.1 a aT
    by_cases jt : j = t
    · exact ⟨z,⟨j,jw,aj,.inl ⟨jt,rfl⟩⟩⟩
    by_cases jz : j = z
    · exact ⟨t,⟨j,jw,aj,.inr (.inl ⟨jz,rfl⟩)⟩⟩
    · exact ⟨j,⟨j,jw,aj,.inr (.inr ⟨jt,jz,rfl⟩)⟩⟩
  case unique =>
    intro a _ i k hi hk
    obtain_dep ⟨j,_,aj,ji⟩ := hi
    obtain_dep ⟨l,_,al,lk⟩ := hk
    have eq : j = l := fn.1.2 a j l aj al
    subst l
    balance [kc_swap_unique_l]
  case bound =>
    intro a i _ h
    obtain_dep ⟨j,jw,_,⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,rfl⟩⟩ := h
    · exact zw
    · exact tw
    · exact jw
  have inj : M.IsSetInjective I e := by
    intro a c i ai ci
    obtain_dep ⟨j,jw,aj,ji⟩ := ((edge a i).mp ai).2
    obtain_dep ⟨k,kw,ck,ki⟩ := ((edge c i).mp ci).2
    have eq := kc_swap_unique_l (kc_swap_symm_l ji) (kc_swap_symm_l ki)
    subst k
    balance [cover.2.2.2, ef.input_mem_of_pairMember]
  obtainₛ D, range := ⟪ranₛ(e)⟫
  have sub : M.MemberSubset D ω := fun i hi => ((range i).mp hi).elim fun a ai => ef.output_mem_of_pairMember ai
  have bij : M.IsSetBijectionFromTo I e T D := by
    refine ⟨⟨⟨ef.1,ef.2.1,?_⟩,inj⟩,fun i hi => ?_⟩
    · intro a aT
      obtain_dep ⟨i,_,ai⟩ := ef.2.2 a aT
      exact ⟨i,(range i).mpr ⟨a,ai⟩,ai⟩
    · obtain_dep ⟨a,ai⟩ := (range i).mp hi
      exact ⟨a,ef.input_mem_of_pairMember ai,ai⟩
  obtainₛ F, inv, read := ⟪invₛ(e)⟫ via bij
  exact_pack ⟨t,D,F,tw,sub,inv,(read z x).mpr ((edge x z).mpr ⟨cover.2.1,⟨t,tw,xt,.inl ⟨rfl,rfl⟩⟩⟩),
    fun i a => (read i a).trans (edge a i)⟩

/-- 从任意可数传递覆盖构造根值恰为 x 的实际二值实数码。 -/
theoremₛ kc_object_encode_l {ω z f g T h x} (hw : M.IsOmega ω) (zw)
    (index : Kc_index_d I ω f g) (cover) :
    ∃ b D F, Bc_binary_d ω b ∧ Kc_iso_d ω z f g b D T F x := by
  obtain_dep ⟨_,D,F,_,sub,bij,zx,_⟩ := kc_root_index_l Z zw cover
  obtainₛ R, rel, read := ⟪i, j ∈ D | ∃ a c, Rd_entry_d(i, a, F) ∧ Rd_entry_d(j, c, F) ∧ a ∈ c⟫ using I
  have edge {i j a c} (ia : Rd_entry_d i a F) (jc : Rd_entry_d j c F) : Rd_entry_d i j R ↔ M.mem a c := by
    constructor
    · intro ij
      obtain_dep ⟨a',c',ia',jc',ac⟩ := ((read i j).mp ij).2.2
      have ea : a' = a := by balance [bij.1.1.1.2]
      have ec : c' = c := by balance [bij.1.1.1.2]
      exact ea ▸ ec ▸ ac
    · intro ac
      exact (read i j).mpr ⟨bij.1.1.input_mem_of_pairMember ia,bij.1.1.input_mem_of_pairMember jc,
        ⟨a,c,ia,jc,ac⟩⟩
  obtain_dep ⟨b,bin,code⟩ := kc_relation_encode_l Z hw index sub rel (fun i iD ii => by
    obtain_dep ⟨a,_,ia⟩ := bij.1.1.2.2 i iD
    exact KP.mem_irrefl_d kp a ((edge ia ia).mp ii))
  exact_pack ⟨b,D,F,bin,sub,fun i _ => code.carrier i,bij.1.1.input_mem_of_pairMember zx,cover.1,
    fn0_of_function_l kp bij.1.1,bij.2,fun i _ j _ a _ => bij.1.2 i j a,zx,
    fun _ _ _ _ _ _ _ _ ia jc => (code.edges _ _).symm.trans (edge ia jc)⟩

/-- 每个实际坍塌都推出背景合法性。良基性沿到传递值域的实际图回拉。 -/
theoremₛ Kc_iso_d.valid_l {ω z A B f g b D T F x} (hw)
    (hz : ∀ t, ¬ M.mem t z) (zw) (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r)
    (index) (bf : Fn0_d ω ω b) (cert : Kc_iso_d ω z f g b D T F x) :
    Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i) := by
  obtain_dep ⟨E,R,_,sub,read⟩ := kc_relation_decode_l Z hw index bf
  have eq : E = D := Z.1.eq_of_same_members E D fun i => ⟨fun iE =>
    (cert.2.1 i (sub i iE)).mpr ((read.carrier i).mp iE),
    fun iD => (read.carrier i).mpr ((cert.2.1 i (cert.1 i iD)).mp iD)⟩
  subst E
  obtain_dep ⟨S,wf,mems⟩ := wf_membership_l Z T
  have edges {i j a v} (ia : Rd_entry_d i a F) (jv : Rd_entry_d j v F) : Rd_entry_d i j R ↔ M.mem a v :=
    (read.edges i j).trans (cert.edge_l ia jv)
  have ranked := wf_of_map_l Z wf cert.fn_l (fun i j a v ij ia jv =>
    (mems a v).mpr ⟨(cert.fn_l.bound_l ia).2,(cert.fn_l.bound_l jv).2,(edges ia jv).mp ij⟩)
  have ext : Wc_ext_d D R := by
    intro i iD j jD h
    obtain_dep ⟨a,aT,ia⟩ := cert.fn_l.2.1 i iD
    obtain_dep ⟨v,_,jv⟩ := cert.fn_l.2.1 j jD
    have av : a = v := Z.1.eq_of_same_members a v fun d => ⟨fun da => by
      obtain_dep ⟨k,_,kd,ki⟩ := cert.child_l ia da
      exact (edges kd jv).mp ((h k (cert.fn_l.bound_l kd).1).mp ((read.edges k i).mpr ki)),
      fun dv => by
        obtain_dep ⟨k,_,kd,kj⟩ := cert.child_l jv dv
        exact (edges kd ia).mp ((h k (cert.fn_l.bound_l kd).1).mpr ((read.edges k j).mpr kj))⟩
    exact cert.2.2.2.2.2.2.1 i iD j jD a aT ia (av.symm ▸ jv)
  exact Kc_valid_d.truth_l Z hw hz zw Breal index.fst sub read ⟨cert.2.2.1,ext,ranked⟩

end YesMetaZFC.SetTheory.Pmax
