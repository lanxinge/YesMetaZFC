import YesMetaZFC.Model.SetTheory.Internal.UniversalClosure
import YesMetaZFC.Model.SetTheory.Relations.Collection

/-! # 原关系初等图保持固定定义域上的全内部统一化 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在内部全称闭包中冻结一个坐标。其余参数可取目标中任意新值。 -/
private theorem il_marked_valid_l {ω c X R d Y S J μ μ' v F n r E K : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S) (h : Smap_d I ω c d X Y J)
    (row : Rd_entry_d μ μ' J) (vw : M.mem v ω) (hF : Sfm_d I ω n F) (hr : M.mem r n)
    (hE : M.IsFunctionSpace I E ω X) (hK : M.IsFunctionSpace I K ω Y)
    (stays : ∀ f g, M.mem f K → M.mem g K → Rd_entry_d v μ' f → Rd_entry_d v μ' g →
      Senv_agree_d I v f g → (Ssat_d I Y S K F n r f ↔ Ssat_d I Y S K F n r g))
    (valid : ∀ f, M.mem f E → Rd_entry_d v μ f → Ssat_d I X R E F n r f) :
    ∀ g, M.mem g K → Rd_entry_d v μ' g → Ssat_d I Y S K F n r g := by
  obtain_dep ⟨f,ff,constant⟩ := ZF.exists_constantFunction Z I (source := ω) (h.1.1.input_mem_of_pairMember row)
  obtain_dep ⟨g,gg,fg⟩ := smap_assign_exists_l I Z h.1.1 ff
  have fe := (hE f).mpr ff
  have gk := (hK g).mpr gg
  have mark := (constant v μ).mpr ⟨vw,rfl⟩
  have mark' := fg v vw μ μ' mark row
  obtain_dep ⟨m,H,k,p,kr,close⟩ := sall_exists_l I Z hw hF hr vw
  have ftrue := (close X R E f hE fe).mpr (fun a ha tail =>
    valid a ha ((tail v vw (KP.mem_irrefl_d (ZF.modelsKP Z) v) μ).mp mark))
  have gtrue := (h.ssat_l I Z.1 src dst p kr hE hK fe gk fg).mp ftrue
  intro a ha av
  have low := hw.transitive (ZF.modelsKP Z) v vw
  obtain_dep ⟨b,bf,agree,tail⟩ := senv_patch_l I Z gg ((hK a).mp ha) low
  have bk := (hK b).mpr bf
  have bv := (tail v vw (KP.mem_irrefl_d (ZF.modelsKP Z) v) μ').mp mark'
  exact (stays a b ha bk av bv agree).mpr ((close Y S K g hK gk).mp gtrue b bk tail)

/-- 统一见证原则沿初等图传给未经坍塌的关系模型。定义域只需包含于所标记集合。 -/
theorem il_uniform_image_l {ω c X R d Y S J κ κ' : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (ex : Rf_ext_d I X R) (ey : Rf_ext_d I Y S)
    (h : Smap_d I ω c d X Y J) (kk : Rd_entry_d κ κ' J)
    (uniform : Sc_uniform_d I ω X R κ) : Sc_uniform_d I ω Y S κ' := by
  intro _ E₁ F n r i j g A hE₁ hF hr hi hj hij hg aY sub total
  obtain_dep ⟨s,hs,hb,his,hjs⟩ := sbound_above_l I Z hw hF hi hj
  obtain_dep ⟨t,ht,htω⟩ := hw.1.2 s hs
  obtain_dep ⟨u,hu,huω⟩ := hw.1.2 t htω
  obtain_dep ⟨v,hv,hvω⟩ := hw.1.2 u huω
  obtain_dep ⟨w,hw₀,hwω⟩ := hw.1.2 v hvω
  have st : M.MemberSubset s t := fun x hx => (ht x).mpr (.inl hx)
  have tu : M.MemberSubset t u := fun x hx => (hu x).mpr (.inl hx)
  have uv : M.MemberSubset u v := fun x hx => (hv x).mpr (.inl hx)
  have vw : M.MemberSubset v w := fun x hx => (hw₀ x).mpr (.inl hx)
  have sv := uv s (tu s ht.predecessor_mem)
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  have hsi : s ≠ i := fun e => ir i (e ▸ his)
  obtain_dep ⟨n₁,F₁,r₁,b₁,choose⟩ := sfm_uniform_raw_l I Z hw hF hr hvω
    (uv i (tu i (st i his))) (uv j (tu j (st j hjs))) sv
    (uv t hu.predecessor_mem) hv.predecessor_mem hij hsi
    (fun e => ir i (e ▸ st i his)) (fun e => ir j (e ▸ st j hjs)) (fun e => ir t (e ▸ ht.predecessor_mem))
    (fun e => ir s (e ▸ tu s ht.predecessor_mem)) (fun e => ir t (e ▸ hu.predecessor_mem)) hb (fun h => ir t (st t h))
  obtain_dep ⟨n₂,F₂,r₂,b₂,test⟩ := sfm_total_raw_l I Z hw b₁.program (b₁.span r hr) hi hj hs hsi
  obtain_dep ⟨n₃,F₃,r₃,b₃,imp⟩ := sfm_imp_l I Z hw b₂.program b₂.root (b₂.span r₁ b₁.root)
  let φ : Formula 1 2 := Formula.subset (.bound 1) .newest
  let slot : Fin 2 → M.Domain := Fin.cases v (fun _ => s)
  have slots (i : Fin 2) : M.mem (slot i) w :=
    Fin.cases hw₀.predecessor_mem (fun _ => vw s sv) i
  obtain_dep ⟨n₄,F₄,r₄,b₄,guard⟩ := sfm_template_l I Z hw b₃.program φ
    (by simp -implicitDefEqProofs [φ]) slot hwω slots
  obtain_dep ⟨m,H,k,b₅,all⟩ := sfm_imp_l I Z hw b₄.program b₄.root (b₄.span r₃ b₃.root)
  have early {Z₀ T E f x y : M.Domain} :
      Sbin_d I Z₀ T E F₁ n₁ r i j f x y ↔ Sbin_d I Z₀ T E F n r i j f x y :=
    exists_congr fun a => exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ =>
      (b₁.sat_l I Z hF hr Z₀ T E b).symm
  have read {Z₀ T E c f : M.Domain}
      (model : Smdl_d I c Z₀ T) (ext : Rf_ext_d I Z₀ T)
      (A B : (smdl_structure_l I (R := T) model.2.1).Domain)
      (space : M.IsFunctionSpace I E ω Z₀) (fe : M.mem f E)
      (sa : Rd_entry_d s A.val f) (vb : Rd_entry_d v B.val f) :
      Ssat_d I Z₀ T E H m k f ↔
      ((smdl_structure_l I (R := T) model.2.1).MemberSubset A B →
        (∀ x : (smdl_structure_l I (R := T) model.2.1).Domain, Rd_entry_d x.val A.val T →
          ∃ y : (smdl_structure_l I (R := T) model.2.1).Domain, Sbin_d I Z₀ T E F n r i j f x.val y.val) →
        ∃ p C : (smdl_structure_l I (R := T) model.2.1).Domain, Fn0_d A C p ∧
          ∀ x y : (smdl_structure_l I (R := T) model.2.1).Domain,
            Rd_entry_d x y p → Sbin_d I Z₀ T E F n r i j f x.val y.val) := by
    let ξ : Env (smdl_structure_l I (R := T) model.2.1) 2 := ⟨Fin.cases B (fun _ => A),fun _ => B⟩
    have reads := guard Z₀ T model.2.1 E space f fe ξ (Fin.cases vb (fun _ => sa))
    rw [all Z₀ T E f fe, reads, ← b₄.sat_l I Z b₃.program b₃.root Z₀ T E f,
      imp Z₀ T E f fe, test Z₀ T E c f model A space fe sa,
      ← b₂.sat_l I Z b₁.program b₁.root Z₀ T E f,
      choose Z₀ T E c f model A (ext.native_l I model.2.1) space fe sa]
    exact imp_congr (Formula.satisfies_subset_iff ξ (.bound 1) .newest)
      (imp_congr (forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y => early) Iff.rfl)
  obtain_dep ⟨E,hE⟩ := ZF.exists_functionSpace Z I ω X
  let xκ := h.1.1.input_mem_of_pairMember kk
  let yκ := h.1.1.output_mem_of_pairMember kk
  have valid (f : M.Domain) (fe : M.mem f E) (vf : Rd_entry_d v κ f) : Ssat_d I X R E H m k f := by
    obtain_dep ⟨A,aX,sa⟩ := ((hE f).mp fe).2.2 s hs
    apply (read src ex ⟨A,aX⟩ ⟨κ,xκ⟩ hE fe sa vf).mpr
    intro sub total
    exact uniform src.2.1 E F n r i j f A hE hF hr hi hj hij fe aX (fun x hx xa => sub ⟨x,hx⟩ xa)
      (fun x hx xa => by
        obtain_dep ⟨y,hy⟩ := total ⟨x,hx⟩ xa
        exact ⟨y.val,y.property,hy⟩)
  have same (a b : M.Domain) (ha : M.mem a E₁) (hb₀ : M.mem b E₁)
      (va : Rd_entry_d v κ' a) (vb : Rd_entry_d v κ' b) (agree : Senv_agree_d I v a b) :
      Ssat_d I Y S E₁ H m k a ↔ Ssat_d I Y S E₁ H m k b := by
    obtain_dep ⟨A,aY,sa⟩ := ((hE₁ a).mp ha).2.2 s hs
    have sb := (agree s A sv).mp sa
    have agr : Senv_agree_d I s a b := fun x y hx => agree x y ((hw.isOrdinal (ZF.modelsKP Z)).mem hvω |>.transitive s sv x hx)
    have point (x y : (smdl_structure_l I (R := S) dst.2.1).Domain) :=
      sbin_agree_l I Z (R := S) hF hb hr hi hj hE₁ ha hb₀ agr x.property y.property
    exact (read dst ey ⟨A,aY⟩ ⟨κ',yκ⟩ hE₁ ha sa va).trans ((imp_congr Iff.rfl
      (imp_congr (forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y => point x y)
        (exists_congr fun p => exists_congr fun C => and_congr_right fun _ =>
          forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => point x y))).trans
       (read dst ey ⟨A,aY⟩ ⟨κ',yκ⟩ hE₁ hb₀ sb vb).symm)
  obtain_dep ⟨g',upd,fn⟩ := senv_update_exists_l I Z ((hE₁ g).mp hg) hs aY
  obtain_dep ⟨g'',upd',fn'⟩ := senv_update_exists_l I Z fn hvω yκ
  have hg'' := (hE₁ g'').mpr fn'
  have change₁ := upd.agree_l I (ir s)
  have change₂ := upd'.agree_l I (fun vv => ir v (((hw.isOrdinal (ZF.modelsKP Z)).mem hvω).transitive s sv v vv))
  have agr : Senv_agree_d I s g g'' := fun x y hx => (change₁ x y hx).trans (change₂ x y hx)
  have sa := (upd'.2 s A).mpr (.inr ⟨fun e => ir v (e ▸ sv),(upd.2 s A).mpr (.inl ⟨rfl,rfl⟩)⟩)
  have kk' := (upd'.2 v κ').mpr (.inl ⟨rfl,rfl⟩)
  have truth := il_marked_valid_l Z hw src dst h kk hvω b₅.program b₅.root hE hE₁ same valid g'' hg'' kk'
  -- 非空证书无关，节点仍是同一原关系结构的实际成员。
  have value := (read dst ey ⟨A,aY⟩ ⟨κ',yκ⟩ hE₁ hg'' sa kk').mp truth
    (fun x hx => sub x.val x.property hx)
    (fun x hx => by
      obtain_dep ⟨y,hy,truth⟩ := total x.val x.property hx
      exact ⟨⟨y,hy⟩,(sbin_agree_l I Z (R := S) hF hb hr hi hj hE₁ hg hg'' agr x.property hy).mp truth⟩)
  obtain_dep ⟨p,B,fp,choose⟩ := value
  exact ⟨⟨p.val,p.property⟩,⟨B.val,B.property⟩,fp,fun x y xy =>
    (sbin_agree_l I Z (R := S) hF hb hr hi hj hE₁ hg hg'' agr x.property y.property).mpr (choose ⟨x.val,x.property⟩ ⟨y.val,y.property⟩ xy)⟩

end YesMetaZFC.SetTheory.Pmax
