import YesMetaZFC.SetTheory.Pmax.Closure.StageFormulaCodes
import YesMetaZFC.Model.SetTheory.Internal.TruthImage

/-! # 工作条件内的实际真值表与共同外部真值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {W : Structure.{u}} {M : Structure.{v}}

/-- 分离给出一步真值运算，条件的分支公理给出整张表。 -/
theorem cl_seval_native_l (K : W.Models KP) (sep : Sep_schema_d W) {κ X R E F n : W.Domain}
    (lim : W.IsLimitOrdinal κ) (branch : Mb_branch_schema_d W κ) (hn : W.mem n κ) :
    ∃ H, Seval_d (kp_pair_l K) X R E F n H := by
  let ρ := seval_env_l X R E F
  have op : (seval_s (𝒞 := kpair_convention_l)).denote ρ = Seval_step_d (kp_pair_l K) X R E F :=
    seval_op_l (kp_pair_l K) K.1 ρ
  obtain ⟨H,run⟩ := cl_branch_recursive_l K lim branch seval_s ρ (by
    rw [op]
    exact fun _ P _ _ => seval_step_of_sep_l (kp_pair_l K) K.1 sep X R E F P)
  rw [op] at run
  obtain_dep ⟨B,range⟩ := rd_fun_exists_l K .range H H H
  have fn : Fn0_d κ B H := fn0_of_function_l K ⟨run.1.2.1,run.1.2.2,fun i hi => by
    obtain_dep ⟨Y,iY⟩ := (run.1.2.2 i).mp hi
    exact ⟨Y,(range Y).mpr ⟨i,iY⟩,iY⟩⟩
  obtain_dep ⟨P,cut⟩ := res0_exists_l K H n B
  exact ⟨P,run.restriction hn (res0_restriction_l K fn cut)⟩

/-- 实际完整赋值在替换一个坐标后仍属于工作条件。 -/
private theorem cl_env_update_kp_l (K : W.Models KP) {ω X f i x : W.Domain}
    (hf : W.IsSetFunctionFromTo (kp_pair_l K) f ω X) (hi : W.mem i ω) (hx : W.mem x X) :
    ∃ g, Senv_update_d (kp_pair_l K) f i x g ∧ W.IsSetFunctionFromTo (kp_pair_l K) g ω X := by
  classical
  let ρ : Env W 3 := ⟨fun k => [x,i,f].get k,fun _ => f⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ .disj (.conj (Formula.extensionalEq (.bound 1) (.bound 3)) (Formula.extensionalEq .newest (.bound 2)))
      (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 3))) (rd_entry0_m (.bound 1) .newest (.bound 4)))
    delta0 := deltaₛ .disj (.conj (.atom ..) (.atom ..)) (.conj (.neg (.atom ..)) (rd_entry0_delta_l ..)) }
  have hφ j y : φ.toBinarySchema.denote ρ j y ↔ (j = i ∧ y = x) ∨ (j ≠ i ∧ Rd_entry_d j y f) := by
    simp only [schema_eval,φ,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_extensionalEq_iff_eq K.1,Formula.satisfies_neg_iff,rd_entry0_sat_l K.1]
    rfl
  obtain_dep ⟨g,fn,read⟩ := co_bounded_graph_l K φ ρ (A := ω) (B := X) (by
    intro j hj
    by_cases he : j = i
    · exact ⟨x,hx,(hφ j x).mpr (.inl ⟨he,rfl⟩)⟩
    · obtain_dep ⟨y,hy,jy⟩ := hf.2.2 j hj
      exact ⟨y,hy,(hφ j y).mpr (.inr ⟨he,jy⟩)⟩) (by
    intro j _ y z hy hz
    rcases (hφ j y).mp hy with ⟨he,rfl⟩ | ⟨he,hy⟩ <;>
      rcases (hφ j z).mp hz with ⟨he',rfl⟩ | ⟨he',hz⟩
    · rfl
    · exact (he' he).elim
    · exact (he he').elim
    · exact hf.1.2 j y z hy hz)
  have fg := fn0_function_l K fn
  refine ⟨g,⟨fg.1.1,fun j y => (read j y).trans ((and_congr_right fun _ => hφ j y).trans ?_)⟩,fg⟩
  exact ⟨And.right,fun h => ⟨h.elim (fun h => h.1.symm ▸ hi) (fun h => hf.input_mem_of_pairMember h.2),h⟩⟩

/-- 两张实际真值表在旧赋值上吻合。量词的外部见证由载体的成员满性回拉，
    再在工作条件内更新原赋值。对整个内部程序证明，无需先改写成宿主公式。 -/
theorem cl_seval_image_l (K : W.Models KP) (L : M.Models KP) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    (wf : WellFounded M.mem) {ω X R E F n H : W.Domain} {D J : M.Domain}
    (hw : W.IsOmega ω) (nw : M.IsOmega (e ω)) (pg : Sfm_d (kp_pair_l K) ω n F)
    (space : W.IsFunctionSpace (kp_pair_l K) E ω X) (big : M.IsFunctionSpace (kp_pair_l L) D (e ω) (e X))
    (run : Seval_d (kp_pair_l K) X R E F n H) (lift : Seval_d (kp_pair_l L) (e X) (e R) D (e F) (e n) J) :
    ∀ r, W.mem r n → ∀ A B, Rd_entry_d r A H → Rd_entry_d (e r) B J →
      ∀ f, W.mem f E → (W.mem f A ↔ M.mem (e f) B) := by
  have mem {x a : W.Domain} : M.mem (e x) (e a) ↔ W.mem x a := image_member_l e ei full
  have entry := image_entry_iff_l e ei full (KP.exists_pair K) L.1
  have pg' := (image_sfm_kp_l e ei full K L hw nw).mp pg
  have wf' : WellFounded W.mem := Subrelation.wf (fun h => mem.mpr h) (InvImage.wf e wf)
  intro r
  induction r using wf'.induction with
  | h r ih =>
    intro hr A B rA rB f hf
    have fn := (space f).mp hf
    have fn' := image_function_l (hEN := L.1) (hPN := KP.exists_pair L) e ei full fn
    have hf' := (big (e f)).mpr fn'
    obtain_dep ⟨c,rc⟩ := (pg.2.1.2.2 r).mp hr
    have row := (seval_row_kp_l _ K pg run rc rA f).trans (and_iff_right hf)
    have row' := (seval_row_kp_l _ L pg' lift ((entry r c F).mp rc) rB (e f)).trans (and_iff_right hf')
    have decode (k : Fin 4) (i j : W.Domain) (op : Sop_d (kp_pair_l K) k.val c i j) :
        (W.mem f A ↔ Sarg_d (kp_pair_l K) k.val X R H f i j) ∧
          (M.mem (e f) B ↔ Sarg_d (kp_pair_l L) k.val (e X) (e R) J (e f) (e i) (e j)) :=
      ⟨row.trans (snode_decode_l _ K k op),row'.trans (snode_decode_l _ L k
        ((image_sop_l e ei full K L k.val c i j).mp op))⟩
    have earlier (i : W.Domain) (ir : W.mem i r) := run.1.1.transitive r hr i ir
    have rows (i : W.Domain) (ir : W.mem i r) : (∃ C, Rd_entry_d i C H) ∧ (∃ T, Rd_entry_d (e i) T J) :=
      ⟨(run.1.2.2 i).mp (earlier i ir),(lift.1.2.2 (e i)).mp (mem.mpr (earlier i ir))⟩
    rcases pg.2.2 r c rc with ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩
    · obtain_dep ⟨x,_,ix⟩ := fn.2.2 i hi
      obtain_dep ⟨y,_,jy⟩ := fn.2.2 j hj
      obtain_dep ⟨old,new⟩ := decode 0 i j op
      refine old.trans (Iff.trans ?_ new.symm)
      change (∃ a b, Rd_entry_d i a f ∧ Rd_entry_d j b f ∧ Rd_entry_d a b R) ↔
        ∃ a b, Rd_entry_d (e i) a (e f) ∧ Rd_entry_d (e j) b (e f) ∧ Rd_entry_d a b (e R)
      have ix' := (entry i x f).mp ix
      have jy' := (entry j y f).mp jy
      constructor
      · rintro ⟨a,b,ia,jb,ab⟩
        have ea := fn.1.2 i a x ia ix
        have eb := fn.1.2 j b y jb jy
        subst a
        subst b
        exact ⟨e x,e y,ix',jy',(entry x y R).mp ab⟩
      · rintro ⟨a,b,ia,jb,ab⟩
        obtain rfl := fn'.1.2 (e i) a (e x) ia ix'
        obtain rfl := fn'.1.2 (e j) b (e y) jb jy'
        exact ⟨x,y,ix,jy,(entry x y R).mpr ab⟩
    · obtain_dep ⟨x,_,ix⟩ := fn.2.2 i hi
      obtain_dep ⟨y,_,jy⟩ := fn.2.2 j hj
      obtain_dep ⟨old,new⟩ := decode 1 i j op
      refine old.trans (Iff.trans ?_ new.symm)
      change (∃ a, Rd_entry_d i a f ∧ Rd_entry_d j a f) ↔
        ∃ a, Rd_entry_d (e i) a (e f) ∧ Rd_entry_d (e j) a (e f)
      constructor
      · rintro ⟨a,ia,ja⟩
        exact ⟨e a,(entry i a f).mp ia,(entry j a f).mp ja⟩
      · rintro ⟨a,ia,ja⟩
        have eq := ei ((fn'.1.2 (e i) (e x) a ((entry i x f).mp ix) ia).trans
          (fn'.1.2 (e j) a (e y) ja ((entry j y f).mp jy)))
        exact ⟨x,ix,eq.symm ▸ jy⟩
    · obtain_dep ⟨⟨C,iC⟩,⟨C',iC'⟩⟩ := rows i hi
      obtain_dep ⟨⟨T,jT⟩,⟨T',jT'⟩⟩ := rows j hj
      obtain_dep ⟨old,new⟩ := decode 2 i j op
      refine old.trans (Iff.trans ?_ new.symm)
      change (∃ C T, Rd_entry_d i C H ∧ Rd_entry_d j T H ∧ ¬ (W.mem f C ∨ W.mem f T)) ↔
        ∃ C T, Rd_entry_d (e i) C J ∧ Rd_entry_d (e j) T J ∧ ¬ (M.mem (e f) C ∨ M.mem (e f) T)
      have tf := not_congr (or_congr (ih i hi (earlier i hi) C C' iC iC' f hf)
        (ih j hj (earlier j hj) T T' jT jT' f hf))
      constructor
      · rintro ⟨U,V,iU,jV,h⟩
        obtain rfl := run.1.2.1.2 i U C iU iC
        obtain rfl := run.1.2.1.2 j V T jV jT
        exact ⟨C',T',iC',jT',tf.mp h⟩
      · rintro ⟨U,V,iU,jV,h⟩
        obtain rfl := lift.1.2.1.2 (e i) U C' iU iC'
        obtain rfl := lift.1.2.1.2 (e j) V T' jV jT'
        exact ⟨C,T,iC,jT,tf.mpr h⟩
    · obtain_dep ⟨⟨T,jT⟩,⟨T',jT'⟩⟩ := rows j hj
      obtain_dep ⟨old,new⟩ := decode 3 i j op
      refine old.trans (Iff.trans ?_ new.symm)
      change (∃ T, Rd_entry_d j T H ∧ ∃ x g, W.mem x X ∧ Senv_update_d (kp_pair_l K) f i x g ∧ W.mem g T) ↔
        ∃ T, Rd_entry_d (e j) T J ∧ ∃ x g, M.mem x (e X) ∧ Senv_update_d (kp_pair_l L) (e f) (e i) x g ∧ M.mem g T
      have tf g hg := ih j hj (earlier j hj) T T' jT jT' g ((space g).mpr hg)
      constructor
      · rintro ⟨U,jU,x,g,hx,up,truth⟩
        obtain rfl := run.1.2.1.2 j U T jU jT
        exact_pack ⟨T',jT',e x,e g,mem.mpr hx,image_update_l e ei full K L fn hi hx up,
          (tf g (up.function_l _ fn hi hx)).mp truth⟩
      · rintro ⟨U,jU,x',g',hx',up',truth⟩
        obtain rfl := lift.1.2.1.2 (e j) U T' jU jT'
        obtain ⟨x,hx,rfl⟩ := (full X x').mp hx'
        obtain_dep ⟨g,up,fg⟩ := cl_env_update_kp_l K fn hi hx
        have eq := senv_update_unique_l _ L.1 up' (image_update_l e ei full K L fn hi hx up)
        exact_pack ⟨T,jT,x,g,hx,up,(tf g fg).mpr (eq ▸ truth)⟩

/-- 真值表的比较读回原满足谓词。源侧已拥有完整赋值空间和每个程序的实际递归。 -/
theorem cl_ssat_image_l (K : W.Models KP) (Z : M.Models ZF) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    (wf : WellFounded M.mem) (sep : Sep_schema_d W) {ω κ X R E n F r f : W.Domain} {D : M.Domain}
    (lim : W.IsLimitOrdinal κ) (branch : Mb_branch_schema_d W κ) (sub : W.MemberSubset ω κ)
    (hw : W.IsOmega ω) (nw : M.IsOmega (e ω)) (pg : Sfm_d (kp_pair_l K) ω n F) (hr : W.mem r n)
    (space : W.IsFunctionSpace (kp_pair_l K) E ω X) (big : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) D (e ω) (e X))
    (hf : W.mem f E) : Ssat_d (kp_pair_l K) X R E F n r f ↔
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) (e X) (e R) D (e F) (e n) (e r) (e f) := by
  let L := ZF.modelsKP Z
  have pg' := (image_sfm_kp_l e ei full K L hw nw).mp pg
  obtain_dep ⟨J,lift⟩ := seval_exists_l (kp_pair_l L) Z (e X) (e R) D (e F) pg'.2.1.1
  obtain_dep ⟨B,rB⟩ := (lift.1.2.2 (e r)).mp ((image_member_l e ei full).mpr hr)
  rw [ssat_value_l _ Z lift rB]
  have compare H A (run : Seval_d (kp_pair_l K) X R E F n H) (rA : Rd_entry_d r A H) :=
    cl_seval_image_l K L e ei full wf hw nw pg space big run lift r hr A B rA rB f hf
  constructor
  · rintro ⟨H,A,run,rA,tf⟩
    exact (compare H A run rA).mp tf
  · intro tf
    obtain_dep ⟨H,run⟩ := cl_seval_native_l K sep (X := X) (R := R) (E := E) (F := F) lim branch (sub n pg.1)
    obtain_dep ⟨A,rA⟩ := (run.1.2.2 r).mp hr
    exact ⟨H,A,run,rA,(compare H A run rA).mpr tf⟩

/-- 对实际可数行，背景初等性可回收到原工作条件的完整初等证书。 -/
theorem cl_smap_pull_l (K : W.Models KP) (Z : M.Models ZF) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    (wf : WellFounded M.mem) (sep : Sep_schema_d W) {ω κ B c d X R Y S j E D : W.Domain}
    (lim : W.IsLimitOrdinal κ) (branch : Mb_branch_schema_d W κ) (sub : W.MemberSubset ω κ)
    (hw : W.IsOmega ω) (nw : M.IsOmega (e ω)) (codes : Scode_d (kp_pair_l K) ω B)
    (left : Smdl_d (kp_pair_l K) c X R) (right : Smdl_d (kp_pair_l K) d Y S)
    (space : W.IsFunctionSpace (kp_pair_l K) E ω X) (spaceD : W.IsFunctionSpace (kp_pair_l K) D ω Y)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e c) (e d) (e X) (e Y) (e j)) :
    Smap_d (kp_pair_l K) ω c d X Y j := by
  let L := ZF.modelsKP Z
  let I := kp_pair_l K
  let J := kp_pair_l L
  have entry := image_entry_iff_l e ei full (KP.exists_pair K) L.1
  let ρ : Env W 3 := ⟨fun i => [X,Y,j].get i,fun _ => X⟩
  have fn : Fn0_d X Y j := (fn0_sat_l K.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
    ((delta0_image_l e ei full (fn0_delta_l ..) ρ).mpr
      ((fn0_sat_l L.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr (fn0_of_function_l L map.1.1)))
  have ji : W.IsSetInjectionFromTo I j X Y := ⟨fn0_function_l K fn,
    fun a b z az bz => ei (map.1.2 (e a) (e b) (e z) ((entry a z j).mp az) ((entry b z j).mp bz))⟩
  obtain_dep ⟨E',space'⟩ := ZF.exists_functionSpace Z J (e ω) (e X)
  obtain_dep ⟨D',spaceD'⟩ := ZF.exists_functionSpace Z J (e ω) (e Y)
  have left' := image_smdl_l e ei full K L left
  have right' := image_smdl_l e ei full K L right
  refine ⟨ji,B,codes,fun a f g ha hf hg assign => ?_⟩
  obtain_dep ⟨n,F,r,code,program,root⟩ := (codes a).mp ha
  have hf' := image_function_l (hEN := L.1) (hPN := KP.exists_pair L) e ei full hf
  have hg' := image_function_l (hEN := L.1) (hPN := KP.exists_pair L) e ei full hg
  have assign' : Smap_assign_d J (e ω) (e j) (e f) (e g) := by
    intro i hi x y ix xy
    obtain ⟨i,iw,rfl⟩ := (full ω i).mp hi
    obtain ⟨x,_,rfl⟩ := (full X x).mp (hf'.output_mem_of_pairMember ix)
    obtain ⟨y,_,rfl⟩ := (full Y y).mp (map.1.1.output_mem_of_pairMember xy)
    exact (entry i y g).mp (assign i iw x y ((entry i x f).mpr ix) ((entry x y j).mpr xy))
  have compare := map.ssat_l J L.1 left' right' ((image_sfm_kp_l e ei full K L hw nw).mp program)
    ((image_member_l e ei full).mpr root) space' spaceD' ((space' (e f)).mpr hf') ((spaceD' (e g)).mpr hg') assign'
  have first := cl_ssat_image_l K Z e ei full wf sep (R := R) lim branch sub hw nw program root space space' ((space f).mpr hf)
  have last := cl_ssat_image_l K Z e ei full wf sep (R := S) lim branch sub hw nw program root spaceD spaceD' ((spaceD g).mpr hg)
  exact (satisfies_decode_l I K.1 left ⟨code,program,root⟩ space).trans
    (first.trans (compare.trans (last.symm.trans (satisfies_decode_l I K.1 right ⟨code,program,root⟩ spaceD).symm)))

end YesMetaZFC.SetTheory.Pmax
