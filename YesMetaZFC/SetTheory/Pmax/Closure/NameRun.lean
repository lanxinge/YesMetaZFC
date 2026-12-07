import YesMetaZFC.SetTheory.Pmax.Closure.NameRunImage

/-! # 同一准备行上的全长名称运行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 从原名称的准备行出发，以同一条原生公式取得长度恰为该行 Hartogs 高度的运行。
    后继阶段与极限阶段共享同一对条件和全正集枚举。 -/
theorem Co_prepared_q_d.name_run_l
    {ω Ω Λ m B₀ K₀ z A H o t f g B R V U X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (P₀ : Co_pmax_condition_d Z ω Ω z p₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (sub : M.MemberSubset A B₀) (hH : H_d I Ω H) (zw : M.mem z ω) (ow : M.mem o ω) (tw : M.mem t ω)
    (index : Kc_index_d I ω f g) (ord : Co_pmax_poset_d Z ω Ω z B R)
    (codes : ∀ p α, (Rd_entry_d p α V ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α o) ∧
      (Rd_entry_d p α U ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α z) ∧
      (Rd_entry_d p α R ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α t))
    (next : ∀ p α, Kh_counted_in_d Q.D ω p → M.mem α Q.k.val → Rd_entry_d p p R →
      ∃ q, Kh_counted_in_d Q.D ω q ∧ q ≠ p ∧ Rd_entry_d q p R ∧
        (Rd_entry_d q α V ∨ Rd_entry_d q α U) ∧ ∃ P : Co_pmax_condition_d Z ω Ω z q, M.mem α P.k.val) :
    let W := W[Q.src,Q.R]
    ∃ z' f' g' o' t' p' L T S F : W.Domain,
      z'.val = z ∧ f'.val = f ∧ g'.val = g ∧ o'.val = o ∧ t'.val = t ∧ p'.val = p₀ ∧
      M.IsCartesianProduct I L.val Q.k.val ω ∧ Fn0_d L T S ∧
      (∀ y a, Rd_entry_d y a S → Id_pos_d Q.k Q.J a ∧ Oc_stationary_d Q.k a) ∧
      W.IsRecursiveSequence (kp_pair_l Q.kpD)
        (cl_name_run_schema_l.denote ⟨fun j => [Q.w,Q.k,z',⟨Q.A₀,Q.A_mem⟩,f',g',o',t',S,p'].get j,fun _ => z'⟩)
        F Q.k := by
  dsimp only
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have mem {p q : W.Domain} := image_member_l e ei full (a := p) (b := q)
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have pull {G : W.Domain} {i p : M.Domain} (ip : Rd_entry_d i p (e G)) :=
    cl_image_entry_pull_l K k e ei full ip
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have limΩ := co_hartogs_omega_limit_l K hw hΩ
  have elem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z zw) zero
  obtain_dep ⟨wh,fh,gh⟩ := co_name_stage_index_l Z hw limΩ wΩ hH index elem
  let z' : W.Domain := ⟨z,(wh.transitive_l zw).mem_l Q.transitive⟩
  let f' : W.Domain := ⟨f,fh.mem_l Q.transitive⟩
  let g' : W.Domain := ⟨g,gh.mem_l Q.transitive⟩
  let o' : W.Domain := ⟨o,(wh.transitive_l ow).mem_l Q.transitive⟩
  let t' : W.Domain := ⟨t,(wh.transitive_l tw).mem_l Q.transitive⟩
  let p' : W.Domain := ⟨p₀,Q.original.mem_l Q.transitive⟩
  let A' : W.Domain := ⟨Q.A₀,Q.A_mem⟩
  obtain_dep ⟨L,T,S,prod,sf,stationary,disjoint⟩ := Q.name_ulam_l CM hw
  let ρ : Env W 10 := ⟨fun j => [Q.w,Q.k,z',A',f',g',o',t',S,p'].get j,fun _ => z'⟩
  let label := co_name_stage_label_l Z hw limΩ wΩ hΩ hH baire sub zw index elem
  let Bit (p b tag : W.Domain) := Kh_truth_d A' (Kh_counted_d Q.w) co_name_stage_form_l
    (fun j => [Q.w,z',f',g',p,b,tag].get j)
  have bit {p b tag : W.Domain} (ph : Kh_counted_in_d Q.D ω p.val) (bh : Kh_counted_in_d Q.D ω b.val)
      (tagw : M.mem tag.val ω) : Bit p b tag ↔
        ∃ c, M.mem c A ∧ Co_name_label_d H ω z f g c p.val b.val tag.val := by
    have moved := cl_name_truth_image_l Z Q.src Q.transitive k Q.w A' z' f' g' p b tag
    change Bit p b tag ↔ Kh_truth_d Q.A₀ (Kh_counted_in_d Q.D Q.w.val) co_name_stage_form_l
      (fun j => [Q.w.val,z,f,g,p.val,b.val,tag.val].get j) at moved
    rw [Q.omega_eq] at moved
    have own : ∀ j : Fin 7, Kh_counted_in_d Q.D ω ([ω,z,f,g,p.val,b.val,tag.val].get j) :=
      Fin.cases wh (Fin.cases (wh.transitive_l zw) (Fin.cases fh (Fin.cases gh (Fin.cases ph
        (Fin.cases bh (Fin.cases (wh.transitive_l tagw) (fun j => j.elim0)))))))
    exact moved.trans ((co_name_stage_bit_truth_l Z.1 (fun _ h _ m => h.transitive_l m)
      Q.A₀ ω z f g p.val b.val tag.val own).trans (label p.val b.val tag.val ph bh tagw))
  have order {p b : W.Domain} (ph : Kh_counted_in_d Q.D ω p.val) (bh : Kh_counted_in_d Q.D ω b.val) :
      Bit p b t' ↔ Rd_entry_d p.val b.val R := (bit ph bh tw).trans (codes p.val b.val).2.2.symm
  have decision {p a : W.Domain} (ph : Kh_counted_in_d Q.D ω p.val) (ah : Kh_counted_in_d Q.D ω a.val) :
      (Bit p a o' ∨ Bit p a z') ↔ (Rd_entry_d p.val a.val V ∨ Rd_entry_d p.val a.val U) :=
    or_congr ((bit ph ah ow).trans (codes p.val a.val).1.symm) ((bit ph ah zw).trans (codes p.val a.val).2.1.symm)
  obtain_dep ⟨pQ,code⟩ := Q.code
  let Pq := Q.condition_l CM (p := pQ) code
  have small {i : W.Domain} (ik : W.mem i Q.k) : Kh_counted_in_d Q.D ω i.val :=
    co_below_height_counted_l CM Pq (mem.mpr ik)
  have coords (p : W.Domain) (P : Co_pmax_condition_d Z ω Ω z p.val) :
      ∃ D J a ν : W.Domain, D.val = P.D ∧ J.val = P.J.val ∧ a.val = P.a.val ∧ ν.val = P.k.val ∧
        Cl_name_coords_d Q.w p D J a ν := by
    have ds := Rt_tuple_d.members_l P.code Q.transitive p.property
    let D : W.Domain := ⟨P.D,ds 0⟩
    let J : W.Domain := ⟨P.J.val,ds 1⟩
    let a : W.Domain := ⟨P.a.val,ds 2⟩
    let ν : W.Domain := ⟨P.k.val,Q.transitive P.D (ds 0) _ P.k.property⟩
    refine_pack ⟨D,J,a,ν,rfl,rfl,rfl,rfl,(cl_name_coords_image_l K k e ei full).mpr ?_⟩
    change Cl_name_coords_d Q.w.val p.val P.D P.J.val P.a.val P.k.val
    exact Q.omega_eq.symm ▸ ⟨P.code,cl_condition_height_l Z P⟩
  suffices h : ∃ F : W.Domain, W.IsRecursiveSequence (kp_pair_l k) (cl_name_run_schema_l.denote ρ) F Q.k by
    obtain_dep ⟨F,run⟩ := h
    exact_pack ⟨z',f',g',o',t',p',L,T,S,F,rfl,rfl,rfl,rfl,rfl,rfl,prod,sf,stationary,run⟩
  apply cl_branch_recursive_l k lim Q.circle.branch cl_name_run_schema_l ρ
  intro β F βk run
  obtain_dep ⟨C,E,cs,es,cH,_,read⟩ := Q.name_short_columns_l CM hw zero hΩ hH rfl βk run
  obtain_dep ⟨cf,cd⟩ := cl_fn_domain_image_l K k e ei full cs.2.1 cs.2.2
  obtain_dep ⟨ef,ed⟩ := cl_fn_domain_image_l K k e ei full es.2.1 es.2.2
  have row {i p a : W.Domain} (entry : Cl_name_read_d F i p a) :
      ∃ P : Co_pmax_condition_d Z ω Ω z p.val, Kh_counted_in_d Q.D ω p.val ∧
        M.mem i.val P.k.val ∧ ∃ T, Cl_name_enum_d ω P.D P.k.val P.J.val T a.val := by
    obtain_dep ⟨r,ir,tag⟩ := entry
    obtain_dep ⟨_,_,_,p₁,a₁,D,J,b,κ,T,tag₁,pH,_,c,high,en,self,_⟩ := cl_name_run_at_l k run ir
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W tag tag₁
    have ph := (Q.name_counted_iff_l CM p).mp pH
    have self := (order ph ph).mp self
    obtain ⟨P⟩ := (ord.carrier p.val).mp (ord.relation.2 _ _ self).1
    have actual := (cl_name_coords_image_l K k e ei full).mp c
    change Cl_name_coords_d Q.w.val p.val D.val J.val b.val κ.val at actual
    rw [Q.omega_eq] at actual
    obtain_dep ⟨d,j,_,height⟩ := cl_name_coords_identify_l Z P actual
    have enc := (cl_name_enum_image_l K k e ei full).mp en
    change Cl_name_enum_d Q.w.val D.val κ.val J.val T.val a.val at enc
    have high' : M.mem i.val κ.val := mem.mpr high
    rw [Q.omega_eq,d,j,height] at enc
    rw [height] at high'
    exact ⟨P,ph,high',T.val,enc⟩
  have rowAt {i p : W.Domain} (ip : Rd_entry_d i p C) :
      ∃ P : Co_pmax_condition_d Z ω Ω z p.val, Kh_counted_in_d Q.D ω p.val ∧ M.mem i.val P.k.val := by
    obtain_dep ⟨a,ia⟩ := (es.2.2 i).mp ((cs.2.2 i).mpr ⟨p,ip⟩)
    obtain_dep ⟨P,ph,high,_⟩ := row ((read i p a).mpr ⟨ip,ia⟩)
    exact ⟨P,ph,high⟩
  have old {i j p q : W.Domain} (ij : W.mem i j) (ip : Rd_entry_d i p C) (jq : Rd_entry_d j q C) :
      p.val ≠ q.val ∧ Rd_entry_d q.val p.val R := by
    obtain_dep ⟨a,ia⟩ := (es.2.2 i).mp ((cs.2.2 i).mpr ⟨p,ip⟩)
    obtain_dep ⟨b,jb⟩ := (es.2.2 j).mp ((cs.2.2 j).mpr ⟨q,jq⟩)
    obtain_dep ⟨r,ir,tag⟩ := (read i p a).mpr ⟨ip,ia⟩
    obtain_dep ⟨s,js,tag'⟩ := (read j q b).mpr ⟨jq,jb⟩
    obtain_dep ⟨F₀,cut,_,q₁,b₁,_,_,_,_,_,tag₁,qh,_,_,_,_,_,_,strict,_⟩ := cl_name_run_at_l k run js
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W tag' tag₁
    obtain_dep ⟨_,ph,_⟩ := rowAt ip
    have qH := (Q.name_counted_iff_l CM q).mp qh
    obtain_dep ⟨ne,edge⟩ := strict i p a ⟨r,(cut.2 i r).mpr ⟨ij,ir⟩,tag⟩
    exact ⟨fun h => ne (ei h).symm,(order qH ph).mp edge⟩
  have desc {i j p q : M.Domain} (ij : M.mem i j) (ip : Rd_entry_d i p C.val) (jq : Rd_entry_d j q C.val) :
      p ≠ q ∧ Rd_entry_d q p R := by
    obtain_dep ⟨i,p,ip₀,rfl,rfl⟩ := pull ip
    obtain_dep ⟨j,q,jq₀,rfl,rfl⟩ := pull jq
    exact old (mem.mp ij) ip₀ jq₀
  have enums {i p a : M.Domain} (ip : Rd_entry_d i p C.val) (ia : Rd_entry_d i a E.val) :
      M.IsSetFunction I a ∧ ∀ (P : Co_pmax_condition_d Z ω Ω z p) n b, M.mem n ω → Rd_entry_d n b a →
        M.mem b P.D ∧ Id_pos_d P.k.val P.J.val b := by
    obtain_dep ⟨i,p,ip',rfl,rfl⟩ := pull ip
    obtain_dep ⟨i',a,ia',eq,rfl⟩ := pull ia
    have ia₀ := ei eq ▸ ia'
    obtain_dep ⟨P,_,_,_,en⟩ := row ((read i p a).mpr ⟨ip',ia₀⟩)
    refine ⟨(fn0_function_l K en.1).1,fun S n b _ nb => ?_⟩
    obtain_dep ⟨d,j,_,h⟩ := cl_name_coords_identify_l Z S ⟨P.code,cl_condition_height_l Z P⟩
    obtain_dep ⟨bD,pos⟩ := (en.range_l b).mp ⟨n,nb⟩
    rw [d] at bD
    rw [j,h] at pos
    exact ⟨bD,pos⟩
  have columns {i p a : W.Domain} (r : Cl_name_read_d F i p a) :
      Rd_entry_d i.val p.val C.val ∧ Rd_entry_d i.val a.val E.val :=
    let h := (read i p a).mp r
    ⟨(rd i p C).mp h.1,(rd i a E).mp h.2⟩
  have finish (p : M.Domain) (P : Co_pmax_condition_d Z ω Ω z p) (pH : Kh_counted_in_d Q.D ω p)
      (high : M.mem β.val P.k.val)
      (first : β = z' → p = p₀)
      (lower : ∀ i q, Rd_entry_d i q C.val → p ≠ q ∧ Rd_entry_d p q R)
      (dec : ∀ i, M.mem i β.val → M.SuccessorOf β.val i → Rd_entry_d p i V ∨ Rd_entry_d p i U)
      (hit : W.IsLimitOrdinal β → ∃ δ, M.mem δ Q.k.val ∧
        (∀ y, M.mem y δ ↔ ∃ i q, Rd_entry_d i q C.val ∧
          ∃ P' : Co_pmax_condition_d Z ω Ω z q, M.mem y P'.k.val) ∧
        ∀ i q b, Cl_name_request_d ω C.val E.val S.val δ i q b →
          Cl_name_hit_d ω z δ P.D P.J.val P.a.val P.k.val q b) :
      ∃ r : W.Domain, cl_name_run_schema_l.denote ρ F r := by
    let p₁ : W.Domain := ⟨p,pH.mem_l Q.transitive⟩
    obtain_dep ⟨a,T,aH,tH,en⟩ := Q.name_positive_enum_l CM wf hw zero hΩ hH P pH
    let a₁ : W.Domain := ⟨a,aH.mem_l Q.transitive⟩
    let T₁ : W.Domain := ⟨T,tH.mem_l Q.transitive⟩
    obtain_dep ⟨D,J,b,ν,ed,ej,eb,ev,shape⟩ := coords p₁ P
    have en₀ : Cl_name_enum_d Q.w D ν J T₁ a₁ := (cl_name_enum_image_l K k e ei full).mpr (by
      change Cl_name_enum_d Q.w.val D.val ν.val J.val T a
      rw [Q.omega_eq,ed,ej,ev]; exact en)
    obtain_dep ⟨r,tag⟩ := (kp_pair_l k).total p₁ a₁
    have high' : M.mem β.val ν.val := by rw [ev]; exact high
    refine ⟨r,(cl_name_run_schema_sat_l k ρ F r).mpr ?_⟩
    refine_pack ⟨β,βk,p₁,a₁,D,J,b,ν,T₁,run.1.2.2,tag,(Q.name_counted_iff_l CM p₁).mpr pH,
      (Q.name_counted_iff_l CM a₁).mpr aH,shape,mem.mp high',en₀,?_,?_,?_,?_,?_⟩
    · exact (order pH pH).mpr (ord.order.refl p ((ord.carrier p).mpr ⟨P⟩))
    · exact fun h => ei (first h)
    · intro i q a io
      obtain_dep ⟨_,qh,_,_⟩ := row io
      have l := lower i.val q.val (columns io).1
      exact ⟨fun h => l.1 (congrArg e h),(order pH qh).mpr l.2⟩
    · intro i iβ succ
      exact (decision pH (small (Q.height.1.transitive β βk i iβ))).mpr
        (dec i.val (mem.mpr iβ) ((image_successor_iff_l k K.1 e ei full).mp succ))
    · intro bl
      obtain_dep ⟨δ,δκ,sup,done⟩ := hit bl
      let δ₁ : W.Domain := ⟨δ,Q.transitive Q.k.val Q.k.property δ δκ⟩
      refine ⟨δ₁,mem.mp δκ,?_,?_⟩
      · intro y
        constructor
        · intro yd
          obtain_dep ⟨i,q,iq,P',yh⟩ := (sup y.val).mp (mem.mpr yd)
          obtain_dep ⟨i,q,iq',rfl,rfl⟩ := pull iq
          have iβ := (cs.2.2 i).mpr ⟨q,iq'⟩
          obtain_dep ⟨a,ia⟩ := (es.2.2 i).mp iβ
          obtain_dep ⟨D,J,b,ν,_,_,_,hv,shape⟩ := coords q P'
          have yh' : M.mem y.val ν.val := by rw [hv]; exact yh
          exact_pack ⟨i,iβ,q,a,D,J,b,ν,(read i q a).mpr ⟨iq',ia⟩,shape,mem.mp yh'⟩
        · rintro ⟨i,_,q,a,D,J,b,κ,io,shape,yh⟩
          obtain_dep ⟨P',_,_,_⟩ := row io
          have hc := (cl_name_coords_image_l K k e ei full).mp shape
          change Cl_name_coords_d Q.w.val q.val D.val J.val b.val κ.val at hc
          rw [Q.omega_eq] at hc
          have hv := (cl_name_coords_identify_l Z P' hc).2.2.2
          have yh' : M.mem y.val κ.val := mem.mpr yh
          rw [hv] at yh'
          exact mem.mp ((sup y.val).mpr ⟨i.val,q.val,(columns io).1,P',yh'⟩)
      · intro i q B req
        obtain_dep ⟨n,nw,t₀,O,enum,tag,tO,dO,io,nb⟩ := req
        have old := columns io
        have nw₀ : M.mem n.val Q.w.val := mem.mpr nw
        rw [Q.omega_eq] at nw₀
        have req₀ : Cl_name_request_d ω C.val E.val S.val δ i.val q.val B.val :=
          ⟨old.1,n.val,nw₀,t₀.val,O.val,enum.val,image_kpair_l e full tag,(rd ..).mp tO,mem.mpr dO,old.2,(rd ..).mp nb⟩
        have trD : M.TransitiveSet D.val := ed.symm ▸ P.transitive
        apply (cl_name_hit_image_l K k e ei full trD).mpr
        change Cl_name_hit_d Q.w.val z δ D.val J.val b.val ν.val q.val B.val
        rw [Q.omega_eq,ed,ej,eb,ev]
        exact done i.val q.val B.val req₀
  -- 同一短运行判据按实际零、后继和极限分类延长。
  rcases run.1.1.classify k.1 with empty | ⟨i,_,succ⟩ | bl
  · have z₀ x : ¬ W.mem x z' := fun h => zero x.val (mem.mpr h)
    have eq := k.1.eq_of_same_members β z' fun x => iff_of_false (empty x) (z₀ x)
    have ez : β.val = z := congrArg Subtype.val eq
    have wk := (smem_member_l I P₀.src.1 P₀.src.2 P₀.w P₀.k).mp
      (cl_omega_below_hartogs_l P₀.kpD P₀.omega P₀.height)
    rw [P₀.omega_eq] at wk
    have zk := (cl_condition_height_l Z P₀).2.2.1.transitive ω wk z zw
    exact finish p₀ P₀ Q.original (ez.symm ▸ zk) (fun _ => rfl)
      (fun i q iq => (zero i (ez ▸ (cd i).mpr ⟨q,iq⟩)).elim)
      (fun i iβ _ => (zero i (ez ▸ iβ)).elim)
      (fun bl => by obtain_dep ⟨i,hi⟩ := bl.2.1; exact (empty i hi).elim)
  · obtain_dep ⟨p,ip⟩ := (cs.2.2 i).mp succ.predecessor_mem
    obtain_dep ⟨P,ph,_⟩ := rowAt ip
    have ik := Q.height.1.transitive β βk i succ.predecessor_mem
    have self := ord.order.refl p.val ((ord.carrier p.val).mpr ⟨P⟩)
    obtain_dep ⟨q,qH,ne,qp,dec,Q',hi⟩ := next p.val i.val ph (mem.mpr ik) self
    have sb := (image_successor_iff_l k K.1 e ei full).mp succ
    have olim : M.IsLimitOrdinal Q'.k.val := by
      have kn := co_hartogs_omega_limit_l Q'.kpD Q'.omega Q'.height
      let ρ₀ : Env (smdl_structure_l I (R := Q'.R) Q'.src.1.2.1) 1 := ⟨fun _ => Q'.k,fun _ => Q'.k⟩
      exact (KP.limit0_sat_l K (image_env_l Subtype.val ρ₀) .newest).mp
        ((smem_delta_image_l I Q'.src Q'.transitive (KP.limit0_delta_l _) ρ₀).mp
          ((KP.limit0_sat_l Q'.kpD ρ₀ .newest).mpr kn))
    obtain_dep ⟨j,jk,ij⟩ := olim.2.2 i.val hi
    have sub : M.MemberSubset β.val j := fun t h => ((sb t).mp h).elim
      ((olim.1.mem jk).transitive i.val ij t) (fun eq => (Z.1.eq_of_same_members t i.val eq).symm ▸ ij)
    have bo := (cl_condition_height_l Z Q').2.2.1
    have ob : M.IsOrdinal β.val := image_ordinal_l e ei full k.1 (fun _ => KP.mem_minimal_exists_d K) run.1.1
    have high : M.mem β.val Q'.k.val := by
      rcases ob.trichotomy Z.1 (bo.mem jk) (KP.difference_exists_d K) (KP.intersection_exists_d K β.val j) with eq | bj | jb
      · have same : β.val = j := Z.1.eq_of_same_members _ _ eq
        rw [same]
        exact jk
      · exact bo.transitive j jk β.val bj
      · exact (KP.mem_irrefl_d K j (sub j jb)).elim
    refine finish q Q' qH high (fun h => ?_) ?_ ?_ ?_
    · have ez : β.val = z := congrArg Subtype.val h
      have member : M.mem i.val β.val := sb.predecessor_mem
      rw [ez] at member
      exact (zero i.val member).elim
    · intro j a ja
      rcases (sb j).mp ((cd j).mpr ⟨a,ja⟩) with ji | eq
      · obtain_dep ⟨ane,pa⟩ := desc ji ja ((rd i p C).mp ip)
        obtain ⟨R₀⟩ := (ord.carrier a).mp (ord.relation.2 _ _ pa).2
        have pq := ((ord.edges p.val q P Q').mp qp).resolve_left (Ne.symm ne)
        have ap := ((ord.edges a p.val R₀ P).mp pa).resolve_left ane
        have aq := co_pmax_lt_trans_l CM wf hw zero R₀ P Q' ap pq
        have distinct : q ≠ a := by
          intro h
          have tag : Rt_tuple_d (fun j : Fin 3 => [Q'.D,Q'.J.val,Q'.a.val].get j) a := h ▸ Q'.code
          have d : Q'.D = R₀.D := congrFun (rt_tuple_inj_l tag R₀.code) 0
          have bad := aq.member_l Z
          rw [d] at bad
          exact KP.mem_irrefl_d K R₀.D bad
        exact ⟨distinct,(ord.edges a q R₀ Q').mpr (.inr aq)⟩
      · have e' := Z.1.eq_of_same_members j i.val eq
        have ap := cf.2 i.val a p.val (e' ▸ ja) ((rd i p C).mp ip)
        exact ⟨ap.symm ▸ ne,ap.symm ▸ qp⟩
    · intro j _ bj
      have eq := sb.predecessor_eq Z.1 (ob.mem sb.predecessor_mem) bj
      exact eq ▸ dec
    · intro bl
      exact (it_successor_not_limit_l k.1 (run.1.1.mem succ.predecessor_mem) succ bl).elim
  · let η : Env W 1 := ⟨fun _ => β,fun _ => β⟩
    have lb := (KP.limit0_sat_l K (image_env_l e η) .newest).mp
      ((smem_delta_image_l I Q.src Q.transitive (KP.limit0_delta_l _) η).mp
        ((KP.limit0_sat_l k η .newest).mpr bl))
    obtain_dep ⟨δ,q,Q',qH,_,δκ,high,sup,lower,hit⟩ :=
      Q.name_scheduled_limit_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc sub hH zw tw index ord
        (fun p a => (codes p a).2.2) lb (mem.mpr βk) cH cf cd desc ef enums disjoint
    refine finish q Q' qH high ?_ ?_ ?_ (fun _ => ⟨δ,δκ,sup,hit⟩)
    · intro eq
      obtain_dep ⟨i,hi⟩ := lb.2.1
      have ez : β.val = z := congrArg Subtype.val eq
      exact (zero i (ez ▸ hi)).elim
    · intro i p ip
      obtain_dep ⟨j,p',jp,rfl,rfl⟩ := pull ip
      obtain_dep ⟨P,_,_⟩ := rowAt jp
      have lt := (lower j.val p'.val ip P).1
      refine ⟨fun h => ?_,(ord.edges p'.val q P Q').mpr (.inr lt)⟩
      have tag : Rt_tuple_d (fun j : Fin 3 => [Q'.D,Q'.J.val,Q'.a.val].get j) p'.val := h ▸ Q'.code
      have d : Q'.D = P.D := congrFun (rt_tuple_inj_l tag P.code) 0
      have bad := lt.member_l Z
      rw [d] at bad
      exact KP.mem_irrefl_d K P.D bad
    · intro i _ succ
      exact (it_successor_not_limit_l Z.1 (lb.1.mem succ.predecessor_mem) succ lb).elim

end YesMetaZFC.SetTheory.Pmax
