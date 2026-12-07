import YesMetaZFC.SetTheory.Pmax.Closure.NameRunClub

/-! # 从原生运行读回实际 Pmax 条件及加强 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一组实际运行列的外部读法。量词遍历原条件与原正集。 -/
structure Cl_name_rows_d (ω Ω z D β C E : M.Domain) : Prop where
  conditions : M.IsSetFunction I C ∧ M.IsDomainOf I β C
  enums : M.IsSetFunction I E ∧ M.IsDomainOf I β E
  roots : ∀ i p, Rd_entry_d i p C → Nonempty (Co_pmax_condition_d Z ω Ω z p)
  counted : ∀ i p, Rd_entry_d i p C → Kh_counted_in_d D ω p
  height : ∀ i p, Rd_entry_d i p C → ∀ P : Co_pmax_condition_d Z ω Ω z p, M.mem i P.k.val
  strict : ∀ {i j p q}, M.mem i j → Rd_entry_d i p C → Rd_entry_d j q C →
    ∀ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q
  positive : ∀ {i p f}, Rd_entry_d i p C → Rd_entry_d i f E → ∀ P : Co_pmax_condition_d Z ω Ω z p,
    M.IsSetFunction I f ∧ M.IsDomainOf I ω f ∧
    ∀ b, (∃ n, M.mem n ω ∧ Rd_entry_d n b f) ↔ M.mem b P.D ∧ Id_pos_d P.k.val P.J.val b

/-- 在任意两个有界指标之后都有旧条件，其高度也严格超过这两个指标。 -/
theorem Cl_name_rows_d.later_l {ω Ω z D κ C E i x : M.Domain} (h : Cl_name_rows_d Z ω Ω z D κ C E)
    (lim : M.IsLimitOrdinal κ) (ik : M.mem i κ) (xk : M.mem x κ) :
    ∃ j q, M.mem i j ∧ M.mem x j ∧ Rd_entry_d j q C ∧
      ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem x R.k.val := by
  have above : ∃ j, M.mem j κ ∧ M.mem i j ∧ M.mem x j := by
    rcases lim.1.wellOrder.linear.compare i ik x xk with eq | ix | xi
    · obtain_dep ⟨j,jk,ij⟩ := lim.2.2 i ik
      have e := Z.1.eq_of_same_members i x eq
      exact ⟨j,jk,ij,e ▸ ij⟩
    · obtain_dep ⟨j,jk,xj⟩ := lim.2.2 x xk
      exact ⟨j,jk,(lim.1.mem jk).transitive x xj i ix,xj⟩
    · obtain_dep ⟨j,jk,ij⟩ := lim.2.2 i ik
      exact ⟨j,jk,ij,(lim.1.mem jk).transitive i ij x xi⟩
  obtain_dep ⟨j,jk,ij,xj⟩ := above
  obtain_dep ⟨q,jq⟩ := (h.conditions.2 j).mp jk
  obtain ⟨R⟩ := h.roots j q jq
  exact_pack ⟨j,q,ij,xj,jq,R,(cl_condition_height_l Z R).2.2.1.transitive j (h.height j q jq R) x xj⟩

variable (CM : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z₀
local notation "I₀" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I₀ (R := R₀) (And.left (And.right (And.left src)))

/-- 旧条件有内部 HC 证书，故其实际高度严格低于准备行的 Hartogs 高度。 -/
theorem Co_prepared_q_d.name_counted_height_l {ω Ω A z X p₀ u x p : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (P : Co_pmax_condition_d Z₀ ω Ω z p) (ph : Kh_counted_in_d Q.D ω p) :
    M.mem P.k.val Q.k.val := by
  obtain_dep ⟨q,code⟩ := Q.code
  let R := Q.condition_l CM (p := q) code
  obtain_dep ⟨T,tD,g,gD,cover⟩ := ph
  have dT := Rt_tuple_d.members_l P.code cover.1 cover.2.1 0
  exact co_counted_below_height_l CM R (cl_condition_height_l Z₀ P).2.2.1
    ⟨T,tD,g,gD,cover.1,cover.1 P.D dT P.k.val P.k.property,cover.2.2⟩

/-- 原运行记录的自环和有序边在原 L(ℝ) 偏序中解码，正集枚举的值域由实际条件确定。 -/
theorem Co_prepared_q_d.name_run_rows_l {ω Ω A z X p₀ u x B R : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    {ρ : Env W[Q.src,Q.R] 10} (ew : ρ.bound 0 = Q.w)
    {F β C E : W[Q.src,Q.R].Domain}
    (run : W[Q.src,Q.R].IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F β)
    (cs : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C β)
    (es : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) E β)
    (col : ∀ i p a, Cl_name_read_d F i p a ↔ Rd_entry_d i p C ∧ Rd_entry_d i a E)
    (ord : Co_pmax_poset_d Z₀ ω Ω z B R)
    (order : ∀ p q : W[Q.src,Q.R].Domain, Kh_counted_in_d Q.D ω p.val → Kh_counted_in_d Q.D ω q.val →
      (Kh_truth_d (ρ.bound 3) (Kh_counted_d (ρ.bound 0)) co_name_stage_form_l
        (fun j => [ρ.bound 0,ρ.bound 2,ρ.bound 4,ρ.bound 5,p,q,ρ.bound 7].get j) ↔ Rd_entry_d p.val q.val R)) :
    Cl_name_rows_d Z₀ ω Ω z Q.D β.val C.val E.val := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I₀ Q.src Q.transitive
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have mem {a b : W.Domain} := image_member_l e ei full (a := a) (b := b)
  have pull {F : W.Domain} {i p : M.Domain} (ip : Rd_entry_d i p (e F)) :=
    cl_image_entry_pull_l K k e ei full ip
  have row {i p a : W.Domain} (entry : Cl_name_read_d F i p a) :
      Kh_counted_in_d Q.D ω p.val ∧
      ∃ D J b ν T : W.Domain, Cl_name_coords_d Q.w p D J b ν ∧ W.mem i ν ∧ Cl_name_enum_d Q.w D ν J T a ∧
        M.mem p.val B := by
    obtain_dep ⟨r,ir,tag⟩ := entry
    obtain_dep ⟨_,_,_,p',a',D,J,b,ν,T,tag',hp,_,coords,high,en,self,_⟩ := cl_name_run_at_l k run ir
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W tag tag'
    have ph := (Q.name_counted_iff_l CM p).mp (ew ▸ hp)
    exact_pack ⟨ph,D,J,b,ν,T,ew ▸ coords,high,ew ▸ en,(ord.relation.2 _ _ ((order p p ph ph).mp self)).1⟩
  have stage {i p : W.Domain} (ip : Rd_entry_d i p C) :
      ∃ a, Rd_entry_d i a E ∧ Cl_name_read_d F i p a := by
    obtain_dep ⟨a,ia⟩ := (es.2.2 i).mp ((cs.2.2 i).mpr ⟨p,ip⟩)
    exact ⟨a,ia,(col i p a).mpr ⟨ip,ia⟩⟩
  have coords {i p a : W.Domain} (entry : Cl_name_read_d F i p a)
      (P : Co_pmax_condition_d Z₀ ω Ω z p.val) :
      M.mem i.val P.k.val ∧ ∃ T, Cl_name_enum_d ω P.D P.k.val P.J.val T a.val := by
    obtain_dep ⟨_,D,J,b,ν,T,sh,high,en,_⟩ := row entry
    have sh' := (cl_name_coords_image_l K k e ei full).mp sh
    change Cl_name_coords_d Q.w.val p.val D.val J.val b.val ν.val at sh'
    rw [Q.omega_eq] at sh'
    obtain_dep ⟨d,j,_,h⟩ := cl_name_coords_identify_l Z₀ P sh'
    have en' := (cl_name_enum_image_l K k e ei full).mp en
    change Cl_name_enum_d Q.w.val D.val ν.val J.val T.val a.val at en'
    have hi : M.mem i.val ν.val := mem.mpr high
    rw [Q.omega_eq,d,j,h] at en'
    rw [h] at hi
    exact ⟨hi,T.val,en'⟩
  refine_pack ⟨cl_fn_domain_image_l K k e ei full cs.2.1 cs.2.2,
    cl_fn_domain_image_l K k e ei full es.2.1 es.2.2,?_,?_,?_,?_,?_⟩
  · intro i p ip
    obtain_dep ⟨i,p,ip',rfl,rfl⟩ := pull ip
    obtain_dep ⟨_,_,h⟩ := stage ip'
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,pB⟩ := row h
    exact (ord.carrier p.val).mp pB
  · intro i p ip
    obtain_dep ⟨i,p,ip',rfl,rfl⟩ := pull ip
    obtain_dep ⟨_,_,h⟩ := stage ip'
    exact (row h).1
  · intro i p ip P
    obtain_dep ⟨i,p,ip',rfl,rfl⟩ := pull ip
    obtain_dep ⟨_,_,h⟩ := stage ip'
    exact (coords h P).1
  · intro i j p q ij ip jq P Q'
    obtain_dep ⟨i,p,ip',rfl,rfl⟩ := pull ip
    obtain_dep ⟨j,q,jq',rfl,rfl⟩ := pull jq
    obtain_dep ⟨a,_,entry⟩ := stage ip'
    obtain_dep ⟨b,_,r,jr,tag⟩ := stage jq'
    obtain_dep ⟨G,cut,_,q',b',_,_,_,_,_,tag',qh,_,_,_,_,_,_,old,_⟩ := cl_name_run_at_l k run jr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W tag tag'
    have ph := (row entry).1
    obtain_dep ⟨s,is,ts⟩ := entry
    obtain_dep ⟨distinct,edge⟩ := old i p a ⟨s,(cut.2 i s).mpr ⟨mem.mp ij,is⟩,ts⟩
    have pq := (order q p ((Q.name_counted_iff_l CM q).mp (ew ▸ qh)) ph).mp edge
    exact ((ord.edges _ _ P Q').mp pq).resolve_left fun h => distinct (ei h).symm
  · intro i p a ip ia P
    obtain_dep ⟨i,p,ip',rfl,rfl⟩ := pull ip
    obtain_dep ⟨i',a,ia',eq,rfl⟩ := pull ia
    obtain_dep ⟨_,T,en⟩ := coords ((col i p a).mpr ⟨ip',ei eq ▸ ia'⟩) P
    let fn := fn0_function_l K en.1
    refine ⟨fn.1,fn.2.1,fun b => ?_⟩
    exact ⟨fun ⟨n,_,nb⟩ => (en.range_l b).mp ⟨n,nb⟩,
      fun hb => by obtain_dep ⟨n,nb⟩ := (en.range_l b).mpr hb; exact ⟨n,fn.input_mem_of_pairMember nb,nb⟩⟩

end YesMetaZFC.SetTheory.Pmax
