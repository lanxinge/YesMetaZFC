import YesMetaZFC.SetTheory.InnerModel.Relative.OrderedLevels
import YesMetaZFC.SetTheory.InnerModel.Relative.Admissible
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 相对构造层中的最小候选及共同背景中的识别 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

section
variable (K : M.Models KP) {n : Nat} (φ : UnarySchema n)

set_predicate Ja_order_least_d / ja_order_least_m (p:assign[n] S s x) in M using K, K.1, φ :=
  ⟪pred_sat_l(p,x) ∧ ∃ a b U R, KP.ord0_sat_l(a) ∧ KP.ord0_sat_l(b) ∧ Ja_value_d(S,a,U) ∧
    Ja_order_value_d(s,b,U,R) ∧ x ∈ U ∧
    ∀ y ∈ U, pred_sat_l(p,y) → ¬ rd_entry0_sat_l(y,x,R)⟫

end

/-- 先在含有实际候选的相对宏层分离候选，再用该层的实际良序取最小元。 -/
theorem ja_order_least_l (K : M.Models KPi) (wf : WellFounded M.mem) (sep : Sep_schema_d M)
    {s S O : M.Domain} (seed : KPair_d M s S O) (tr : M.TransitiveSet S)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O S) (kind : Rw_bound_d S O)
    {n} (φ : UnarySchema n) (ρ : Env M n) (yes : ∃ x, La_d S x ∧ φ.denote ρ x) :
    ∃ x, Ja_order_least_d φ ρ S s x := by
  let kp := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨x,⟨a,U,⟨oa,lev⟩,xU⟩,hx⟩ := yes
  obtain_dep ⟨b,R,ob,rel⟩ := (ja_level_order_l K wf sep seed tr wo kind oa lev).1
  have hR := (ja_order_coherence_l K wf seed tr wo kind b ob rel).2.1
  obtain_dep ⟨B,read⟩ := sep φ ρ U
  obtain_dep ⟨y,yB,min⟩ := hR.least B (fun x hx => ((read x).mp hx).1) ⟨x,(read x).mpr ⟨xU,hx⟩⟩
  obtain_dep ⟨yU,hy⟩ := (read y).mp yB
  refine_pack ⟨y,hy,a,b,U,R,oa,ob,lev,rel,yU,fun z zU hz zy => ?_⟩
  rcases min z ((read z).mpr ⟨zU,hz⟩) with eq | yz
  · exact hR.linear.2.1.1 y yU ((kp.1.eq_of_same_members y z eq) ▸ zy)
  · exact hR.linear.2.1.1 y yU (hR.linear.2.1.2 y yU z zU y yU yz zy)

/-- 任意两个见证层都是同一良序的初段，因此最小候选与所用层的选择无关。 -/
theorem ja_order_least_unique_l (K : M.Models KPi) (wf : WellFounded M.mem) {s S O x y : M.Domain}
    (seed : KPair_d M s S O) (tr : M.TransitiveSet S)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O S) (kind : Rw_bound_d S O)
    {n} {φ : UnarySchema n} {p : Env M n}
    (hx : Ja_order_least_d φ p S s x) (hy : Ja_order_least_d φ p S s y) : x = y := by
  let kp := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨px,_,a,U,R,_,oa,_,u,xU,mx⟩ := hx
  obtain_dep ⟨py,_,b,V,T,_,ob,_,v,yV,my⟩ := hy
  have same {x y U R} (hR : M.IsSetCodedWellOrder (kp_pair_l kp) R U)
      (xU : M.mem x U) (yU : M.mem y U) (hxy : ¬ Rd_entry_d x y R) (hyx : ¬ Rd_entry_d y x R) : x = y := by
    rcases hR.linear.2.2 x xU y yU with e | xy | yx
    · exact kp.1.eq_of_same_members x y e
    · exact (hxy xy).elim
    · exact (hyx yx).elim
  have wU := (ja_order_coherence_l K wf seed tr wo kind a oa u).2.1
  have wV := (ja_order_coherence_l K wf seed tr wo kind b ob v).2.1
  rcases oa.trichotomy kp.1 ob (KP.difference_exists_d kp) (KP.intersection_exists_d kp a b) with eq | ab | ba
  · have e := kp.1.eq_of_same_members a b eq
    subst b
    obtain ⟨rfl,rfl⟩ := ja_order_value_unique_l K u v
    exact same wU xU yV (my x xU px) (mx y yV py)
  · have end₀ := ja_order_end_l K wf seed tr wo kind ob ab u v
    have xV := end₀.1 x xU
    exact same wV xV yV (my x xV px) (fun yx => by
      obtain_dep ⟨yU,h⟩ := (end₀.2 y x xU).mp yx
      exact mx y yU py h)
  · have end₀ := ja_order_end_l K wf seed tr wo kind oa ba v u
    have yU := end₀.1 y yV
    exact same wU xU yU (fun xy => by
      obtain_dep ⟨xV,h⟩ := (end₀.2 x y yV).mp xy
      exact my x xV px h) (mx y yU py)

variable (k : M.Models KP) (l : N.Models KP)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)

include ei ef

private theorem ja_order_s1_image_l {n} (φ : S1_binary n) (ρ : Env M n) {a p : M.Domain}
    (h : φ.schema.denote ρ a p) : φ.schema.denote (image_env_l e ρ) (e a) (e p) := by
  obtain_dep ⟨w,hw⟩ := (φ.sat_l ρ a p).mp h
  refine (φ.sat_l (image_env_l e ρ) (e a) (e p)).mpr ⟨e w,(UnarySchema.denote_iff φ.matrix.toUnarySchema _ _).mpr ?_⟩
  have hw' := (UnarySchema.denote_iff φ.matrix.toUnarySchema _ w).mp hw
  simpa only [image_env_push_l] using (delta0_image_l e ei ef φ.matrix.delta0 (((ρ.push a).push p).push w)).mp hw'

theorem ja_order_value_image_l {s a U R : M.Domain} (h : Ja_order_value_d s a U R) :
    Ja_order_value_d (e s) (e a) (e U) (e R) := by
  obtain_dep ⟨p,hp,tag⟩ := h
  exact ⟨e p,ja_order_s1_image_l e ei ef (rc_value_s ja_order_op_s) (ja_env_l s) hp,
    image_kpair_l e ef tag⟩

include k l in
/-- 完整层证书逐项上传。有界候选判据在共同背景中保持也反映。 -/
theorem ja_order_least_image_l {n} (φ : Delta0UnarySchema n) {p : Env M n} {S s x : M.Domain}
    (h : Ja_order_least_d φ.toUnarySchema p S s x) :
    Ja_order_least_d φ.toUnarySchema (image_env_l e p) (e S) (e s) (e x) := by
  have sat y : φ.toUnarySchema.denote p y ↔ φ.toUnarySchema.denote (image_env_l e p) (e y) := by
    simpa only [schema_eval,image_env_push_l] using
      delta0_image_l e ei ef φ.delta0 (p.push y)
  obtain_dep ⟨xp,a,b,U,R,oa,ob,u,r,xU,min⟩ := h
  refine_pack ⟨(sat x).mp xp,e a,e b,e U,e R,
    image_ordinal_l e ei ef k.1 (fun _ => KP.mem_minimal_exists_d l) oa,
    image_ordinal_l e ei ef k.1 (fun _ => KP.mem_minimal_exists_d l) ob,
    ja_value_image_l e ei ef u,ja_order_value_image_l e ei ef r,(image_member_l e ei ef).mpr xU,?_⟩
  intro y yU py yx
  obtain ⟨z,zU,rfl⟩ := (ef U y).mp yU
  have entry : Rd_entry_d z x R ↔ Rd_entry_d (e z) (e x) (e R) := image_entry_iff_l e ei ef (KP.exists_pair k) l.1 z x R
  exact min z zU ((sat z).mpr py) (entry.mpr yx)

end YesMetaZFC.SetTheory.InnerModel.Relative

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (K : M.Models KPi) {S : M.Domain}
local_alias "E" => la_model_l S K

/-- 若参数和有序种子都在相对类中，最小选择的两份层证书也可以在相对类内重造。
    背景中的全分离只用于最初取最小元，比较该见证时仅需有界绝对性。 -/
theorem ja_order_least_in_la_l (wf : WellFounded M.mem) (tr : M.TransitiveSet S) {n}
    (φ : Delta0UnarySchema n) (ρ : Env E n) (s : (E).Domain) {x : M.Domain}
    (h : Ja_order_least_d φ.toUnarySchema (image_env_l (M := E) (N := M) Subtype.val ρ) S s.val x) :
    ∃ y : (E).Domain, y.val = x ∧ Ja_order_least_d φ.toUnarySchema ρ ⟨S,la_seed_l S K⟩ s y := by
  let kp := (KPi.models_iff_l.mp K).1
  let H := la_model_kpi_wf_l S K tr wf
  let k := (KPi.models_iff_l.mp H).1
  let S₀ : (E).Domain := ⟨S,la_seed_l S K⟩
  let e : (E).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full (a : (E).Domain) y : M.mem y (e a) ↔ ∃ b, (E).mem b a ∧ e b = y :=
    ⟨fun h => ⟨⟨y,la_transitive_l S K tr a.property h⟩,h,rfl⟩,fun ⟨b,h,d⟩ => d ▸ h⟩
  have ord (a : (E).Domain) (oa : M.IsOrdinal a.val) : (E).IsOrdinal a := by
    let η : Env E 1 := ⟨fun _ => a,fun _ => a⟩
    exact (KP.ord0_sat_l k η .newest).mp ((la_model_delta_l S K tr (KP.ord0_delta_l _) η).mpr
      ((KP.ord0_sat_l kp (image_env_l e η) .newest).mpr oa))
  obtain_dep ⟨test,a,b,U,R,oa,ob,j,u,xU,min⟩ := h
  let a₀ : (E).Domain := ⟨a,la_ordinal_l S K tr oa⟩
  let b₀ : (E).Domain := ⟨b,la_ordinal_l S K tr ob⟩
  obtain ⟨U₀,j₀⟩ := ja_value_exists_l S₀ H a₀
  obtain_dep ⟨V₀,R₀,u₀⟩ := ja_order_value_exists_l H s b₀
  have j' : Ja_value_d (M := M) S a U₀.val :=
    ja_value_image_l (M := E) (N := M) e ei full (S := S₀) (α := a₀) (Y := U₀) j₀
  have u' : Ja_order_value_d (M := M) s.val b V₀.val R₀.val :=
    ja_order_value_image_l (M := E) (N := M) e ei full (s := s) (a := b₀) (U := V₀) (R := R₀) u₀
  have eqU : U₀.val = U := ja_value_unique_l S K j' j
  obtain_dep ⟨eqV,eqR⟩ := ja_order_value_unique_l K u' u
  have eq : V₀ = U₀ := Subtype.ext (eqV.trans eqU.symm)
  have u₁ : Ja_order_value_d (M := E) s b₀ U₀ R₀ := eq ▸ u₀
  let y : (E).Domain := ⟨x,la_transitive_l S K tr U₀.property (eqU.symm ▸ xU)⟩
  have sat (z : (E).Domain) : φ.toUnarySchema.denote ρ z ↔ φ.toUnarySchema.denote (image_env_l e ρ) z.val := by
    have q := la_model_delta_l S K tr φ.delta0 (ρ.push z)
    rw [image_env_push_l (M := E) (N := M) Subtype.val ρ z] at q
    exact (UnarySchema.denote_iff φ.toUnarySchema ρ z).trans
      (q.trans (UnarySchema.denote_iff φ.toUnarySchema (image_env_l e ρ) z.val).symm)
  have yU : (E).mem y U₀ := show M.mem x U₀.val from eqU.symm ▸ xU
  refine_pack ⟨y,rfl,(sat y).mpr test,a₀,b₀,U₀,R₀,ord a₀ oa,ord b₀ ob,j₀,u₁,yU,?_⟩
  intro z zU zp zy
  have zy₀ := (image_entry_iff_l e ei full (KP.exists_pair k) kp.1 z y R₀).mp zy
  exact min z.val (eqU ▸ zU) ((sat z).mp zp) (eqR ▸ zy₀)

end YesMetaZFC.SetTheory.InnerModel.Relative
