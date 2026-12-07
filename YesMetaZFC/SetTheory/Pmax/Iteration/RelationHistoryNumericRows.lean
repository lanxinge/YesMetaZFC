import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryCountable
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 固定原根并将其余可数行换为数字载体 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原模型可用同一个实际单射换到自然数子域。新成员关系在数字子域上实际分离。 -/
theorem il_row_numeric_l {ω c X R : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (size : M.CardinalLessOrEqual I X ω) :
    ∃ d Y S π, M.MemberSubset Y ω ∧ Smdl_d I d Y S ∧
      M.IsSetBijectionFromTo I π X Y ∧ Smap_d I ω c d X Y π := by
  obtain ⟨π,inj⟩ := size
  obtain_dep ⟨Y,range⟩ := ZF.exists_range_of_setFunction Z I inj.1.1 inj.1.2.1
  have small y (hy : M.mem y Y) : M.mem y ω := by
    obtain_dep ⟨x,xy⟩ := (range y).mp hy
    exact inj.1.output_mem_of_pairMember xy
  have bij : M.IsSetBijectionFromTo I π X Y := ⟨⟨⟨inj.1.1,inj.1.2.1,fun x hx => by
    obtain_dep ⟨y,_,xy⟩ := inj.1.2.2 x hx
    exact ⟨y,(range y).mpr ⟨x,xy⟩,xy⟩⟩,inj.2⟩,
    fun y hy => ((range y).mp hy).imp fun x xy => ⟨inj.1.input_mem_of_pairMember xy,xy⟩⟩
  obtain_dep ⟨x,hx⟩ := src.2.1
  obtain_dep ⟨y,yY,_⟩ := bij.1.1.2.2 x hx
  let ρ : Env M 2 := ⟨Fin.cases π (fun _ => R),fun _ => ω⟩
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.existsE (.conj
    (rd_entry0_m (.bound 1) (.bound 3) (.bound 4)) (.conj
      (rd_entry0_m .newest (.bound 2) (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 5)))))}
  have spec m n : φ.denote ρ m n ↔ ∃ a b, Rd_entry_d a m π ∧ Rd_entry_d b n π ∧ Rd_entry_d a b R := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨d,S,dst,read⟩ := smdl_exists_l I Z φ ρ ⟨y,yY⟩
  refine_pack ⟨d,Y,S,π,small,dst,bij,smap_of_iso_l I Z hw src dst bij (fun a b m n am bn => ?_)⟩
  exact ((read m n).trans ⟨fun h => by
    obtain_dep ⟨x,y,xm,yn,xy⟩ := (spec m n).mp h.2.2
    exact (bij.1.2 x a m xm am) ▸ (bij.1.2 y b n yn bn) ▸ xy,
    fun h => ⟨bij.1.1.output_mem_of_pairMember am,bij.1.1.output_mem_of_pairMember bn,
      (spec m n).mpr ⟨a,b,am,bn,h⟩⟩⟩).symm

end

variable (kp : M.Models KP) in
private set_predicate Il_label_row_d / il_label_row_m (ω z Q i p) in M using (kp_pair_l kp), kp.1 :=
  ⟪∃ c X R d Y S π,
    rd_entry0_sat_l(i,c,Q) ∧ Smdl_d(c,X,R) ∧ kpair0_sat_l(p,d,π) ∧ Smdl_d(d,Y,S) ∧
    Formula.satisfies_isBijectionFromTo_iff(π,X,Y) ∧ smap_sat_l(ω,c,d,X,Y,π) ∧
    (Formula.satisfies_extensionalEq_iff_eq(i,z) → Formula.satisfies_extensionalEq_iff_eq(c,d) ∧
      ∀ x ∈ X, rd_entry0_sat_l(x,x,π)) ∧ (¬ Formula.satisfies_extensionalEq_iff_eq(i,z) → Y ⊆ ω)⟫

structure Il_recode_rows_d (I : kpair_convention_l.Interpretation M) (ω α Q E N : M.Domain) : Prop where
  archives : M.IsSetFunction I E
  archive_domain : M.IsDomainOf I α E
  models : M.IsSetFunction I N
  model_domain : M.IsDomainOf I α N
  read_model : ∀ i d, Rd_entry_d i d N ↔ ∃ p π, Rd_entry_d i p E ∧ KPair_d M p d π
  read : ∀ i p c X R, Rd_entry_d i p E → Rd_entry_d i c Q → Smdl_d I c X R →
    ∃ d Y S π, KPair_d M p d π ∧ Smdl_d I d Y S ∧
      M.IsSetBijectionFromTo I π X Y ∧ Smap_d I ω c d X Y π

structure Il_numeric_rows_d (I : kpair_convention_l.Interpretation M) (ω α Q z E N : M.Domain) : Prop
    extends Il_recode_rows_d I ω α Q E N where
  bounds : ∀ i p c X R d Y S π, Rd_entry_d i p E → Rd_entry_d i c Q → Smdl_d I c X R →
    KPair_d M p d π → Smdl_d I d Y S →
      (i = z → c = d ∧ ∀ x, M.mem x X → Rd_entry_d x x π) ∧ (i ≠ z → M.MemberSubset Y ω)

variable (kp : M.Models KP) in
private set_predicate Il_reroot_row_d / il_reroot_row_m (ω z Q r i p) in M using (kp_pair_l kp), kp.1 :=
  ⟪∃ c X R d Y S π,
    rd_entry0_sat_l(i,c,Q) ∧ Smdl_d(c,X,R) ∧ kpair0_sat_l(p,d,π) ∧ Smdl_d(d,Y,S) ∧
    Formula.satisfies_isBijectionFromTo_iff(π,X,Y) ∧ smap_sat_l(ω,c,d,X,Y,π) ∧
    (Formula.satisfies_extensionalEq_iff_eq(i,z) → Formula.satisfies_extensionalEq_iff_eq(p,r)) ∧
    (¬ Formula.satisfies_extensionalEq_iff_eq(i,z) → Formula.satisfies_extensionalEq_iff_eq(c,d) ∧
      ∀ x ∈ X, rd_entry0_sat_l(x,x,π))⟫

variable (kp : M.Models KP) in
private set_predicate Il_trans_row_d / il_trans_row_m (ω z l Q i p) in M using (kp_pair_l kp), kp.1 :=
  ⟪∃ c X R d Y S π,
    rd_entry0_sat_l(i,c,Q) ∧ Smdl_d(c,X,R) ∧ kpair0_sat_l(p,d,π) ∧ Smem_d(d,Y,S) ∧
    Formula.satisfies_isTransitive_iff(Y) ∧ Formula.satisfies_isBijectionFromTo_iff(π,X,Y) ∧
    smap_sat_l(ω,c,d,X,Y,π) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(i,z) ∨ Formula.satisfies_extensionalEq_iff_eq(i,l)) →
      Formula.satisfies_extensionalEq_iff_eq(c,d) ∧ ∀ x ∈ X, rd_entry0_sat_l(x,x,π))⟫

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一个极限秩层统一容纳整个新模型表。预算只使用 ω、阶段序数和固定根代码。 -/
theorem Il_numeric_rows_d.model_rank_l {ω α T Q G z E N c ν V : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (root : Rd_entry_d z c Q)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V) (ωV : M.mem ω V) (αV : M.mem α V) (cV : M.mem c V)
    (rows : Il_numeric_rows_d I ω α Q z E N) : M.mem N V := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z ω
  have pV := v_power_mem_l I rank lim ωV pow
  obtain_dep ⟨W,wV,bound⟩ := v_relation_cover_l I rank lim ωV
  obtain_dep ⟨C,product⟩ := ZF.exists_cartesianProduct Z I P W
  have hC := ZF.v_product_mem_l I Z rank lim pV wV product
  obtain_dep ⟨C',ins⟩ := KP.exists_insert (ZF.modelsKP Z) C c
  obtain_dep ⟨s,sing⟩ := KP.exists_singleton (ZF.modelsKP Z) c
  have sV := ZF.v_doubleton_mem_l Z I lim rank cV cV (fun x => (sing x).trans ⟨Or.inl,fun h => h.elim id id⟩)
  obtain_dep ⟨V₀,vV,cv,sv⟩ := v_joint_bound_l I rank hC sV
  have c'V := v_subset_mem_l I rank vV (fun x hx => ((ins x).mp hx).elim (cv x)
    (fun h => sv x ((sing x).mpr h)))
  obtain_dep ⟨U,uV,aU,cU⟩ := v_joint_bound_l I rank αV c'V
  refine v_relation_mem_l I rank lim uV (fun p hp => ?_)
  obtain_dep ⟨i,d,pair⟩ := rows.models.1 p hp
  have id : Rd_entry_d i d N := ⟨p,pair,hp⟩
  have iα := (rows.model_domain i).mpr ⟨d,id⟩
  obtain_dep ⟨q,π,iq,dπ⟩ := (rows.read_model i d).mp id
  obtain_dep ⟨a,X,R,ia,src⟩ := diag.model_l Z iα
  obtain_dep ⟨d',Y,S,π',dπ',dst,_,_⟩ := rows.read i q a X R iq ia src
  obtain_dep ⟨ed,ep⟩ := kpair_injective_l M dπ' dπ
  subst d' π'
  obtain_dep ⟨atRoot,nonroot⟩ := rows.bounds i q a X R d Y S π iq ia src dπ dst
  have dc : M.mem d C' := by
    by_cases eq : i = z
    · have e := diag.model_function.2 z a c (eq ▸ ia) root
      exact (ins d).mpr (.inr ((atRoot eq).1.symm.trans e))
    · have yω := nonroot eq
      have sW := bound S fun p hp => by
        obtain_dep ⟨x,y,e⟩ := dst.2.2.1 p hp
        have h := dst.2.2.2 x y ⟨p,e,hp⟩
        exact ⟨x,yω x h.1,y,yω y h.2,e⟩
      exact (ins d).mpr (.inl ((product d).mpr ⟨Y,(pow Y).mpr yω,S,sW,dst.1⟩))
  exact ⟨i,aU i iα,d,cU d dc,pair⟩

end

variable (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 由可定义的行见证同时装配同构表与实际模型表。模型表逐项读取同一记录。 -/
private theorem il_pack_recode_rows_l {ω α T Q G : M.Domain} (diag : It_diagram_d I ω α T Q G)
    {n} (φ : BinarySchema n) (ρ : Env M n)
    (total : ∀ i, M.mem i α → ∃ p, φ.denote ρ i p)
    (valid : ∀ i p c X R, φ.denote ρ i p → Rd_entry_d i c Q → Smdl_d I c X R →
      ∃ d Y S π, KPair_d M p d π ∧ Smdl_d I d Y S ∧ M.IsSetBijectionFromTo I π X Y ∧ Smap_d I ω c d X Y π) :
    ∃ E N, Il_recode_rows_d I ω α Q E N ∧ ∀ i p, Rd_entry_d i p E → φ.denote ρ i p := by
  obtain_dep ⟨W,collect⟩ := ZF.collection_exists_d Z φ ρ α total
  obtain_dep ⟨E,fn,verified⟩ := ZFC.uniformize_formula_l I ZC φ ρ (X := α) (Y := W) collect
  let η : Env M 1 := ⟨fun _ => E,fun _ => E⟩
  let ψ : BinarySchema 1 := {
    code := closedₛ .existsE (.existsE (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 4))
      (kpair0_m (.bound 1) (.bound 2) .newest))) }
  have model i d : ψ.denote η i d ↔ ∃ p π, Rd_entry_d i p E ∧ KPair_d M p d π := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨U,tc⟩ := ZF.tc_exists_l I Z W
  obtain_dep ⟨N,nf,ns⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := α) (target := U)
    (fun i hi => by
      obtain_dep ⟨p,_,ip⟩ := fn.2.2 i hi
      obtain_dep ⟨c,X,R,ic,src⟩ := diag.model_l Z hi
      obtain_dep ⟨d,_,_,π,dp,_⟩ := valid i p c X R (verified i p ip) ic src
      exact ⟨d,(model i d).mpr ⟨p,π,ip,dp⟩⟩)
    (fun i _ d d' hd hd' => by
      obtain_dep ⟨p,π,ip,dp⟩ := (model i d).mp hd
      obtain_dep ⟨q,π',iq,dq⟩ := (model i d').mp hd'
      exact (kpair_injective_l M dp (fn.1.2 i q p iq ip ▸ dq)).1)
    (fun i d _ hd => by
      obtain_dep ⟨p,_,ip,dp⟩ := (model i d).mp hd
      exact (dp.mem_l M tc.1 (tc.1 W tc.2.1 p (fn.output_mem_of_pairMember ip))).1)
  refine ⟨E,N,⟨fn.1,fn.2.1,nf.1,nf.2.1,?_,fun i p c X R ip => valid i p c X R (verified i p ip)⟩,verified⟩
  intro i d
  apply (ns i d).trans
  exact ⟨fun h => (model i d).mp h.2,fun ⟨p,π,ip,code⟩ =>
    ⟨fn.input_mem_of_pairMember ip,(model i d).mpr ⟨p,π,ip,code⟩⟩⟩

/-- 沿原阶段表一次收集全部编号。原根记录采用恒等图，其余阶段值域限制在同一个 ω。 -/
theorem il_history_numeric_rows_l {ω α T Q G z : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (size : ∀ i c X R, M.mem i α → Rd_entry_d i c Q → Smdl_d I c X R → M.CardinalLessOrEqual I X ω) :
    ∃ E N, Il_numeric_rows_d I ω α Q z E N := by
  let ρ : Env M 3 := ⟨fun i => [ω,z,Q].get i,fun _ => z⟩
  let φ : BinarySchema 3 := {code := closedₛ il_label_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  have spec i p : φ.denote ρ i p ↔ Il_label_row_d kp ω z Q i p := readₛ il_label_row_sat_l kp ..
  have total i (iα : M.mem i α) : ∃ p, φ.denote ρ i p := by
    obtain_dep ⟨c,X,R,ic,src⟩ := diag.model_l Z iα
    by_cases eq : i = z
    · obtain_dep ⟨π,em,id⟩ := smap_identity_l I Z (X := X) (c := c) hw
      obtain_dep ⟨p,code⟩ := (I).total c π
      have bij : M.IsSetBijectionFromTo I π X X := ⟨em.1,fun y hy => ⟨y,hy,(id y y).mpr ⟨hy,rfl⟩⟩⟩
      exact ⟨p,(spec i p).mpr ⟨c,X,R,c,X,R,π,ic,src,code,src,bij,em,fun _ =>
        ⟨rfl,fun x hx => (id x x).mpr ⟨hx,rfl⟩⟩,fun h => (h eq).elim⟩⟩
    · obtain_dep ⟨d,Y,S,π,small,dst,bij,em⟩ := il_row_numeric_l Z hw src (size i c X R iα ic src)
      obtain_dep ⟨p,code⟩ := (I).total d π
      exact ⟨p,(spec i p).mpr ⟨c,X,R,d,Y,S,π,ic,src,code,dst,bij,em,fun h => (eq h).elim,fun _ => small⟩⟩
  have row i p c X R (h : φ.denote ρ i p) (ic : Rd_entry_d i c Q) (src : Smdl_d I c X R) :
      ∃ d Y S π, KPair_d M p d π ∧ Smdl_d I d Y S ∧ M.IsSetBijectionFromTo I π X Y ∧ Smap_d I ω c d X Y π ∧
        (i = z → c = d ∧ ∀ x, M.mem x X → Rd_entry_d x x π) ∧ (i ≠ z → M.MemberSubset Y ω) := by
    obtain_dep ⟨c',X',R',d,Y,S,π,ic',src',tail⟩ := (spec i p).mp h
    have eq := diag.model_function.2 i c' c ic' ic
    subst c'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I src' src
    exact ⟨d,Y,S,π,tail⟩
  obtain_dep ⟨E,N,rows,verified⟩ := il_pack_recode_rows_l ZC diag φ ρ total (fun i p c X R h ic src => by
    obtain_dep ⟨d,Y,S,π,hp,ds,bj,map,_,_⟩ := row i p c X R h ic src
    exact_pack ⟨d,Y,S,π,hp,ds,bj,map⟩)
  refine ⟨E,N,rows,fun i p c X R d Y S π ip ic src hp dst => ?_⟩
  obtain_dep ⟨d',Y',S',π',hp',ds,_,_,low,high⟩ := row i p c X R (verified i p ip) ic src
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp' hp
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I ds dst
  exact ⟨low,high⟩

/-- 只替换根行，由给定的实际双射确定新根。每个非根行使用原模型及恒等图。 -/
theorem il_history_reroot_rows_l {ω α T Q G z c X R d Y S π : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G) (zα : M.mem z α)
    (zc : Rd_entry_d z c Q) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (bij : M.IsSetBijectionFromTo I π X Y) (map : Smap_d I ω c d X Y π) :
    ∃ E N r, Il_recode_rows_d I ω α Q E N ∧ Rd_entry_d z r E ∧ KPair_d M r d π ∧
      (∀ i p b σ, Rd_entry_d i p E → KPair_d M p b σ → i ≠ z →
        Rd_entry_d i b Q ∧ ∀ A U, Smdl_d I b A U → ∀ x, M.mem x A → Rd_entry_d x x σ) := by
  classical
  obtain_dep ⟨r,code⟩ := (I).total d π
  let ρ : Env M 4 := ⟨fun i => [ω,z,Q,r].get i,fun _ => z⟩
  let φ : BinarySchema 4 := {code := closedₛ il_reroot_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  have spec i p : φ.denote ρ i p ↔ Il_reroot_row_d kp ω z Q r i p := readₛ il_reroot_row_sat_l kp ..
  have total i (iα : M.mem i α) : ∃ p, φ.denote ρ i p := by
    by_cases eq : i = z
    · subst i
      exact ⟨r,(spec z r).mpr ⟨c,X,R,d,Y,S,π,zc,src,code,dst,bij,map,fun _ => rfl,fun h => (h rfl).elim⟩⟩
    · obtain_dep ⟨b,A,U,ib,model⟩ := diag.model_l Z iα
      obtain_dep ⟨σ,em,id⟩ := smap_identity_l I Z (X := A) (c := b) hw
      obtain_dep ⟨p,pack⟩ := (I).total b σ
      have σb : M.IsSetBijectionFromTo I σ A A := ⟨em.1,fun y hy => ⟨y,hy,(id y y).mpr ⟨hy,rfl⟩⟩⟩
      exact ⟨p,(spec i p).mpr ⟨b,A,U,b,A,U,σ,ib,model,pack,model,σb,em,fun eq' => (eq eq').elim,
        fun _ => ⟨rfl,fun x hx => (id x x).mpr ⟨hx,rfl⟩⟩⟩⟩
  obtain_dep ⟨E,N,rows,verified⟩ := il_pack_recode_rows_l ZC diag φ ρ total (fun i p b A U h ib old => by
    obtain_dep ⟨b',A',U',a,B,V,σ,ib',old',pack,new,bj,em,_,_⟩ := (spec i p).mp h
    have eq := diag.model_function.2 i b' b ib' ib
    subst b'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I old' old
    exact_pack ⟨a,B,V,σ,pack,new,bj,em⟩)
  obtain_dep ⟨p,zp⟩ := (rows.archive_domain z).mp zα
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := (spec z p).mp (verified z p zp)
  have pr : p = r := eq rfl
  refine_pack ⟨E,N,r,rows,pr ▸ zp,code,fun i p b σ ip pack ne => ?_⟩
  obtain_dep ⟨a,A,U,b',B,V,σ',ia,old,pack',_,_,_,_,id⟩ := (spec i p).mp (verified i p ip)
  obtain ⟨eb,eσ⟩ := kpair_injective_l M pack' pack
  subst b' σ'
  obtain_dep ⟨ab,fix⟩ := id ne
  subst a
  refine ⟨ia,fun A' U' model x hx => ?_⟩
  exact fix x ((smdl_unique_l I old model).1.symm ▸ hx)

/-- 一次装配所有传递行的实际同构，已经传递的两个端点使用原代码和恒等图。 -/
theorem il_history_transitive_rows_l {ω α T Q G z l : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (ends : ∀ i c X R, (i = z ∨ i = l) → Rd_entry_d i c Q → Smdl_d I c X R →
      M.TransitiveSet X ∧ Smem_d I c X R)
    (collapse : ∀ i c X R, M.mem i α → Rd_entry_d i c Q → Smdl_d I c X R →
      ∃ d Y S π, M.TransitiveSet Y ∧ Smem_d I d Y S ∧
        M.IsSetBijectionFromTo I π X Y ∧ Smap_d I ω c d X Y π) :
    ∃ E N, Il_recode_rows_d I ω α Q E N ∧
      (∀ i, M.mem i α → ∃ d Y S, Rd_entry_d i d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y S) ∧
      ∀ i p c X R, (i = z ∨ i = l) → Rd_entry_d i p E → Rd_entry_d i c Q → Smdl_d I c X R →
        ∃ π, KPair_d M p c π ∧ ∀ x, M.mem x X → Rd_entry_d x x π := by
  let ρ : Env M 4 := ⟨fun n => [ω,z,l,Q].get n,fun _ => z⟩
  let φ : BinarySchema 4 := {code := closedₛ il_trans_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  have spec i p : φ.denote ρ i p ↔ Il_trans_row_d kp ω z l Q i p := readₛ il_trans_row_sat_l kp ..
  have total i (iα : M.mem i α) : ∃ p, φ.denote ρ i p := by
    obtain_dep ⟨c,X,R,ic,src⟩ := diag.model_l Z iα
    by_cases edge : i = z ∨ i = l
    · obtain_dep ⟨tr,sm⟩ := ends i c X R edge ic src
      obtain_dep ⟨π,em,id⟩ := smap_identity_l I Z (X := X) (c := c) hw
      obtain_dep ⟨p,code⟩ := (I).total c π
      have bij : M.IsSetBijectionFromTo I π X X := ⟨em.1,fun x hx => ⟨x,hx,(id x x).mpr ⟨hx,rfl⟩⟩⟩
      exact ⟨p,(spec i p).mpr ⟨c,X,R,c,X,R,π,ic,src,code,sm,tr,bij,em,
        fun _ => ⟨rfl,fun x hx => (id x x).mpr ⟨hx,rfl⟩⟩⟩⟩
    · obtain_dep ⟨d,Y,S,π,tr,sm,bij,em⟩ := collapse i c X R iα ic src
      obtain_dep ⟨p,code⟩ := (I).total d π
      exact ⟨p,(spec i p).mpr ⟨c,X,R,d,Y,S,π,ic,src,code,sm,tr,bij,em,fun h => (edge h).elim⟩⟩
  obtain_dep ⟨E,N,rows,verified⟩ := il_pack_recode_rows_l ZC diag φ ρ total (fun i p c X R h ic src => by
    obtain_dep ⟨d,X',R',b,Y,S,π,id,old,code,new,_,bij,em,_⟩ := (spec i p).mp h
    have e := diag.model_function.2 i d c id ic
    subst d
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I old src
    exact_pack ⟨b,Y,S,π,code,new.1,bij,em⟩)
  refine ⟨E,N,rows,?_,?_⟩
  · intro i iα
    obtain_dep ⟨p,ip⟩ := (rows.archive_domain i).mp iα
    obtain_dep ⟨_,_,_,d,Y,S,π,_,_,code,sm,tr,_,_,_⟩ := (spec i p).mp (verified i p ip)
    exact_pack ⟨d,Y,S,(rows.read_model i d).mpr ⟨p,π,ip,code⟩,tr,sm⟩
  · intro i p c X R edge ip ic src
    obtain_dep ⟨d,Y,S,b,U,V,π,id,old,code,_,_,_,_,fixed⟩ := (spec i p).mp (verified i p ip)
    have eq := diag.model_function.2 i d c id ic
    subst d
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I old src
    obtain_dep ⟨eq,reads⟩ := fixed edge
    exact ⟨π,eq.symm ▸ code,reads⟩

end YesMetaZFC.SetTheory.Pmax
