import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightBound
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveImage

/-! # 同一禁止词、地址及下降秩约束外层原历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {N : Structure.{v}} {M : Structure.{u}}

theorem il_height_rules_image_l (e : N.Domain → M.Domain)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ y, N.mem y a ∧ e y = x)
    (ω A k I J E S z one t : N.Domain) (X : Nat → N.Domain) (b : Il_archive_layout N il_height_query_m)
    (fixed : List (Fin 22 × {x : N.Domain // N.mem x E})) :
    (il_height_rules_m ω A k I J E S z one t X b fixed).map (Af_rule.image_m e) =
      il_height_rules_m (e ω) (e A) (e k) (e I) (e J) (e E) (e S) (e z) (e one) (e t) (e ∘ X)
        (b.image_m e) (fixed.map (il_fixed_image_m e full)) := by
  simp only [il_height_rules_m,List.map_cons,il_height_edge_rule_image_l,
    il_archive_rules_for_image_l e full,Il_archive_layout.image_m,Function.comp_def]

section Image
variable (W : N.Models ZF) (Z : M.Models ZF) (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ y, N.mem y a ∧ e y = x)
local_alias "K" => ZF.modelsKP W
local_alias "K'" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "I'" => kp_pair_l (ZF.modelsKP Z)
include W Z inj full

theorem il_height_iso_image_l {D R B F : N.Domain} (iso : Wc_iso_d D R B F) :
    Wc_iso_d (e D) (e R) (e B) (e F) := by
  let ρ : Env N 4 := ⟨fun i => [D,R,B,F].get i,fun _ => B⟩
  have a := wc_iso_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have b := wc_iso_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  exact b.mp ((delta0_image_l e inj full (wc_iso_delta_l ..) ρ).mp (a.mpr iso))

/-- 只对实际自然数坐标比较两张地址表。外层新实数无需属于内模型。 -/
private theorem il_height_address_match_l {ω P J A k t : N.Domain} {J' : M.Domain}
    (addr : Il_height_address_d P J A k t) (addr' : Il_height_address_d (e P) J' (e A) (e k) (e t))
    {a b i : M.Domain} (aw : M.mem a (e ω)) (bw : M.mem b (e ω)) (iw : M.mem i (e ω)) :
    Ab_address0_d (e P) J' a b i ↔ Ab_address0_d (e P) (e J) a b i := by
  obtain ⟨a,_,rfl⟩ := (full ω a).mp aw
  obtain ⟨b,_,rfl⟩ := (full ω b).mp bw
  obtain ⟨i,_,rfl⟩ := (full ω i).mp iw
  let ρ : Env N 5 := ⟨fun j => [P,J,a,b,i].get j,fun _ => P⟩
  let σ (p : N.Domain) : Env N 5 := ⟨fun j => [A,k,t,p,i].get j,fun _ => A⟩
  have ab : Ab_address0_d P J a b i ↔ Ab_address0_d (e P) (e J) (e a) (e b) (e i) :=
    (ab_address0_sat_l (hE := W.1) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((delta0_image_l e inj full (ab_address0_delta_l ..) ρ).trans
        (ab_address0_sat_l (hE := Z.1) (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
  have coord p : Nr_tag_coord_d A k t p i ↔ Nr_tag_coord_d (e A) (e k) (e t) (e p) (e i) :=
    (nr_tag_coord_sat_l (hE := W.1) (σ p) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((delta0_image_l e inj full (nr_tag_coord_delta_l ..) (σ p)).trans
        (nr_tag_coord_sat_l (hE := Z.1) (image_env_l e (σ p)) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
  rw [addr' (e a) (e b) (e i),← ab,addr a b i]
  constructor
  · rintro ⟨p,pP,tag,h⟩
    obtain ⟨q,qP,rfl⟩ := (full P p).mp pP
    obtain_dep ⟨r,code⟩ := (I).total a b
    have eq := kpair_unique_l M Z.1 (image_kpair_l e full code) tag
    exact ⟨q,qP,inj eq ▸ code,(coord q).mpr h⟩
  · rintro ⟨p,pP,tag,h⟩
    exact ⟨e p,(image_member_l e inj full).mpr pP,image_kpair_l e full tag,(coord p).mp h⟩

attribute [local irreducible] il_height_query_m

/-- 用外层真正的普通可迭代性证明小模型中的共同下降树有秩。
    小模型本身无需包含背景 Ω，也无需满足普通可迭代性断言。 -/
theorem il_height_rank_l
    {ω z one A E S k I₀ J₀ θ h L P B t L₀ C α c κ J₁ i : N.Domain}
    {Ω X₀ R₀ P₀ : M.Domain} {X Y : Nat → N.Domain}
    (hw : N.IsOmega ω) (ow : M.IsOmega (e ω)) (zw : N.mem z ω) (onew : N.mem one ω)
    (ne : z ≠ one) (dc : Dc_d I ω) (words : Fseq_space_d I ω ω L)
    (ew : N.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : N.MemberSubset ω A)
    (iw : N.MemberSubset I₀ ω) (rank : Wc_iso_d I₀ J₀ θ h) (prodA : N.IsCartesianProduct I P A ω)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + il_height_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → N.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, N.mem t ω → N.mem p (X n) → KPair_d N r t p → N.mem r A)
    (fixed : List (Fin 22 × {j : N.Domain // N.mem j E}))
    (b : Il_archive_layout N il_height_query_m) (distinct : (b.tags_m ++ [t]).Nodup)
    (tagω : ∀ s ∈ (b.tags_m ++ [t]), N.mem s ω)
    (spec : ∀ u, N.mem u B ↔ N.mem u L ∧ ∃ r ∈ il_height_rules_m ω A k I₀ J₀ E S z one t X b fixed, r.reject_d u)
    (fix : ∀ q ∈ il_height_slots_m ω L₀ C α z κ J₁ i c,
      ∃ j : {j : N.Domain // N.mem j E}, (q.1,j) ∈ fixed ∧ Rd_entry_d j.val q.2 k)
    (root : Smdl_d I' (e c) X₀ R₀) (kx : (smdl_structure_l I' (R := R₀) root.2.1).Models KP)
    (prod : M.IsCartesianProduct I' P₀ (e ω) (e ω)) (ops : M.IsCartesianProduct I' (e L₀) (e ω) P₀)
    (codes : Scode_d I' (e ω) (e C)) (bound : ∀ j, M.mem j (e α) → j = Ω ∨ M.mem j Ω)
    (iterable : Co_iterable_d Z (e ω) Ω (e z) (e c) (e κ) (e J₁)) :
    ∃ J U δ F, N.IsSetFunctionFromTo I J (X 1) ω ∧ Il_height_address_d (X 1) J A k t ∧
      Ab_rank_d ω L (X 1) J one B U δ F ∧ N.CardinalLessOrEqual I δ ω := by
  refine il_height_rank_of_checked_l W hw zw onew ne dc words ew ref ωA iw rank prodA grid depth rows keys
    fixed b distinct tagω spec ?_
  intro w hist agree
  let ρ : Env N 22 := ⟨w,fun _ => ω⟩
  let v : Fin 22 → Term 22 := Term.bound
  have outer : Il_height_cols_d K' (e ∘ w) :=
    (il_height_cols_sat_l K' (image_env_l e ρ) v).mp
      ((delta0_image_l e inj full (il_height_cols_delta_l v) ρ).mp ((il_height_cols_sat_l K ρ v).mpr hist))
  have match' q (hq : q ∈ il_height_slots_m (e ω) (e L₀) (e C) (e α) (e z) (e κ) (e J₁) (e i) (e c)) :
      (e ∘ w) q.1 = q.2 := by
    change q ∈ (il_height_slots_m ω L₀ C α z κ J₁ i c).map (fun p => (p.1,e p.2)) at hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain_dep ⟨j,js,jp⟩ := fix p hp
    exact congrArg e (agree (p.1,j) js p.2 jp)
  have wf := outer.fixed_wf_l Z ow root kx prod ops codes match' bound iterable
  have mem {x y : N.Domain} := image_member_l e inj full (a := x) (b := y)
  have entry := image_entry_iff_l e inj full (KP.exists_pair K) Z.1
  intro U small neU
  have sub : M.MemberSubset (e U) (e ω) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (full U x).mp hx
    exact mem.mpr (small y hy)
  obtain_dep ⟨x,hx⟩ := neU
  obtain_dep ⟨y,hy,min⟩ := wf (e U) sub ⟨e x,mem.mpr hx⟩
  obtain ⟨a,ha,rfl⟩ := (full U y).mp hy
  exact ⟨a,ha,fun t ht ta => min (e t) (mem.mpr ht) ((entry t a (w 20)).mp ta)⟩

/-- 外层实际档案用内模型的禁止词和地址读完所有序数边，故该序型严格低于内模型的单个秩。 -/
theorem il_height_outer_archive_l
    {ω z one A E S k I₀ J₀ θ h L P B t J U δ F : N.Domain} {X Y : Nat → N.Domain}
    (hw : N.IsOmega ω) (ow : M.IsOmega (e ω)) (wf : WellFounded M.mem)
    (zw : N.mem z ω) (onew : N.mem one ω) (ne : z ≠ one) (words : Fseq_space_d I ω ω L)
    (ew : N.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : N.MemberSubset ω A)
    (iw : N.MemberSubset I₀ ω) (rank : Wc_iso_d I₀ J₀ θ h) (prodA : N.IsCartesianProduct I P A ω)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + il_height_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → N.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, N.mem t ω → N.mem p (X n) → KPair_d N r t p → N.mem r A)
    (fixed : List (Fin 22 × {j : N.Domain // N.mem j E}))
    (b : Il_archive_layout N il_height_query_m) (distinct : (b.tags_m ++ [t]).Nodup)
    (tagω : ∀ s ∈ (b.tags_m ++ [t]), N.mem s ω)
    (spec : ∀ u, N.mem u B ↔ N.mem u L ∧ ∃ r ∈ il_height_rules_m ω A k I₀ J₀ E S z one t X b fixed, r.reject_d u)
    (code : N.IsSetFunctionFromTo I J (X 1) ω) (addr : Il_height_address_d (X 1) J A k t)
    (ab : Ab_rank_d ω L (X 1) J one B U δ F)
    {D R H B' f O β l : M.Domain} {η : Rt_env (e ω) 23}
    (data : Il_archive_data_d (e ω) (e (X 1)) (e I₀) (e J₀) (e E) (e S) D R H il_height_query_m
      (fixed.map (il_fixed_image_m e full)) η)
    (iso : Wc_iso_d D R B' f) (cp : Cp0_d (e E) D B' H f (e k)) (slot : Rd_entry_d (η 20).val O f)
    (ord : M.IsOrdinal β) (num : Fn0_d β (e ω) l)
    (read : ∀ a b u v, Rd_entry_d a u l → Rd_entry_d b v l → (Rd_entry_d u v O ↔ M.mem a b)) :
    M.mem β (e δ) := by
  have mem {a b : N.Domain} := image_member_l e inj full (a := a) (b := b)
  have sub {a b : N.Domain} (h : N.MemberSubset a b) : M.MemberSubset (e a) (e b) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (full a x).mp hx
    exact mem.mpr (h y hy)
  have words' := image_fseq_l W Z e inj full hw ow words
  have space u : M.mem u (e L) ↔ ∃ n, M.mem n (e ω) ∧ Fn0_d n (e ω) u :=
    (words' u).trans (exists_congr fun _ => and_congr_right fun _ =>
      ⟨fn0_of_function_l K',fn0_function_l K'⟩)
  have spec' := af_forbidden_spec_image_l W.1 Z.1 e inj full spec
  rw [il_height_rules_image_l e full ω A k I₀ J₀ E S z one t X b fixed] at spec'
  have tagsEq : (b.image_m e).tags_m ++ [e t] = (b.tags_m ++ [t]).map e := by
    rw [Il_archive_layout.tags_image_l,List.map_append]
    rfl
  have dist' : ((b.image_m e).tags_m ++ [e t]).Nodup := by
    rw [tagsEq,List.Nodup,List.pairwise_map]
    exact distinct.imp (fun h eq => h (inj eq))
  have tags s (hs : s ∈ ((b.image_m e).tags_m ++ [e t])) : M.mem s (e ω) := by
    rw [tagsEq] at hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    exact mem.mpr (tagω a ha)
  have keys' n (nd : n ≤ d) t p r (tω : M.mem t (e ω)) (pX : M.mem p (e (X n))) (tag : KPair_d M r t p) :
      M.mem r (e A) := by
    obtain ⟨a,aω,rfl⟩ := (full ω t).mp tω
    obtain ⟨b,bX,rfl⟩ := (full (X n) p).mp pX
    obtain_dep ⟨q,c⟩ := (I).total a b
    exact (kpair_unique_l M Z.1 (image_kpair_l e full c) tag) ▸ mem.mpr (keys n nd a b q aω bX c)
  obtain_dep ⟨J',_,addr',pack,_⟩ := il_height_program_l Z ow (mem.mpr zw) (mem.mpr onew) (inj.ne ne) space
    (sub ew) (il_height_iso_image_l W Z e inj full ref) (sub ωA) (sub iw) (il_height_iso_image_l W Z e inj full rank)
    (image_product_l (hEM := W.1) (hPM := KP.exists_pair K) (hEN := Z.1) (hPN := KP.exists_pair K') e inj full prodA)
    (grid.image_l W.1 Z.1 (KP.exists_pair K) (KP.exists_pair K') e inj full) depth (fun n nd => sub (rows n nd))
    keys' (fixed.map (il_fixed_image_m e full)) (b.image_m e) dist' tags spec'
  obtain_dep ⟨g,gg,ok,bits⟩ := pack D R H B' f O η data iso cp slot
  have code' := image_function_l (hEN := Z.1) (hPN := KP.exists_pair K') e inj full code
  refine (ab.image_l W Z e inj full).bounds_l Z ow wf words' code' gg ok ord num ?_
  intro x y a b yx ya xb
  have aw := (num.bound_l ya).2
  have bw := (num.bound_l xb).2
  obtain_dep ⟨i,ai,ig⟩ := (bits a b aw bw).mp ((read y x a b ya xb).mpr yx)
  exact ⟨i,(il_height_address_match_l W Z e inj full addr addr' aw bw (gg.bound_l ig).1).mp ai,ig⟩

end Image
end YesMetaZFC.SetTheory.Pmax
