import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveProgram
import YesMetaZFC.Model.SetTheory.Relations.NumericProgramImage

/-! # 两侧完整坏历史使用同一份有限禁止词 -/
namespace YesMetaZFC.SetTheory.Pmax
open Descriptive InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

noncomputable def Il_archive_layout.image_m (j : M.Domain → N.Domain) {n} {φ : Nr_formula n}
    (b : Il_archive_layout M φ) : Il_archive_layout N φ :=
  ⟨j b.domainTag,j b.edgeTag,j b.rootTag,Nr_trace.image_m j φ b.children,
    j b.rankTag,j b.extTag,j b.matchTag,j b.coverTag,j b.selectTag⟩

theorem Il_archive_layout.tags_image_l (j : M.Domain → N.Domain) {n} {φ : Nr_formula n}
    (b : Il_archive_layout M φ) : (b.image_m j).tags_m = b.tags_m.map j := by
  simp only [Il_archive_layout.image_m,Il_archive_layout.tags_m,List.map_cons,List.map_append,
    List.map_nil,Nr_trace.tags_image_l]

noncomputable def il_fixed_image_m (j : M.Domain → N.Domain)
    (full : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x) {E : M.Domain}
    (q : Fin 22 × {x : M.Domain // M.mem x E}) : Fin 22 × {x : N.Domain // N.mem x (j E)} :=
  ⟨q.1,⟨j q.2.val,(full E _).mpr ⟨q.2.val,q.2.property,rfl⟩⟩⟩

theorem il_archive_rules_for_image_l (j : M.Domain → N.Domain)
    (full : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {φ : Nr_formula 23} (ω A k I J E S z one : M.Domain) (X : Nat → M.Domain) (b : Il_archive_layout M φ)
    (fixed : List (Fin 22 × {x : M.Domain // M.mem x E})) :
    (il_archive_rules_for_m ω A k I J E S z one X b fixed).map (Af_rule.image_m j) =
      il_archive_rules_for_m (j ω) (j A) (j k) (j I) (j J) (j E) (j S) (j z) (j one) (j ∘ X)
        (b.image_m j) (fixed.map (il_fixed_image_m j full)) := by
  simp only [il_archive_rules_for_m,List.map_append,nr_program_image_l,Il_archive_layout.image_m,
    il_rank_rules_m,il_ext_rule_m,il_anchor_rules_m,il_root_rules_m,il_slot_rule_m,
    List.map_cons,List.map_nil,List.map_map,Function.comp_def,Nr_tpl.rule_image_l,
    nr_list_arg_image_l,il_fixed_image_m]
  rfl

theorem il_archive_rules_image_l (j : M.Domain → N.Domain)
    (full : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    (ω A k I J E S z one : M.Domain) (X : Nat → M.Domain) (b : Il_archive_layout M il_bad_query_m)
    (fixed : List (Fin 22 × {x : M.Domain // M.mem x E})) :
    (il_archive_rules_m ω A k I J E S z one X b fixed).map (Af_rule.image_m j) =
      il_archive_rules_m (j ω) (j A) (j k) (j I) (j J) (j E) (j S) (j z) (j one) (j ∘ X)
        (b.image_m j) (fixed.map (il_fixed_image_m j full)) :=
  il_archive_rules_for_image_l j full ω A k I J E S z one X b fixed

/-- 完整档案的存在性只经由共同词空间的通过分支转移。外层可重新选择候选
    载体、边、根及证人，但有限规则和禁止词均为原值的像。 -/
theorem il_bad_archive_absolute_l (ext : Extensional M) (ent : Extensional N)
    (sep : Sep0_schema_d M) (sep' : Sep0_schema_d N)
    (pair : ∀ x y, ∃ p, Pair_d M p x y) (pair' : ∀ x y, ∃ p, Pair_d N p x y)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {ω z one A E S k I J L P Q : M.Domain} {X Y : Nat → M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal ω) (hw' : N.IsOmega (j ω)) (ord' : N.IsOrdinal (j ω))
    (zw : M.mem z ω) (ow : M.mem one ω) (ne : z ≠ one)
    (words : ∀ u, M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u)
    (words' : ∀ u, N.mem u (j L) ↔ ∃ n, N.mem n (j ω) ∧ Fn0_d n (j ω) u)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ref' : Wc_iso_d (j E) (j S) (j A) (j k))
    (ωA : M.MemberSubset ω A) (iw : M.MemberSubset I ω)
    (prodA : ∀ p, M.mem p P ↔ ∃ a, M.mem a A ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x)
    (prodω : ∀ p, M.mem p Q ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x ω ∧ KPair_d M p i x)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + il_bad_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (fixed : List (Fin 22 × {x : M.Domain // M.mem x E}))
    (branches : ∀ B, M.MemberSubset B L →
      ((∃ f, Fn0_d ω ω f ∧ Af_avoid_d B f) ↔ ∃ f, Fn0_d (j ω) (j ω) f ∧ Af_avoid_d (j B) f)) :
    Il_bad_archive_d (kpair_interpretation_l M ext pair) ω (X 1) I J E S fixed ↔
      Il_bad_archive_d (kpair_interpretation_l N ent pair') (j ω) (j (X 1)) (j I) (j J) (j E) (j S)
        (fixed.map (il_fixed_image_m j full)) := by
  let K := kpair_interpretation_l M ext pair
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  have sub {a b} (h : M.MemberSubset a b) : N.MemberSubset (j a) (j b) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (full a x).mp hx
    exact mem.mpr (h y hy)
  have keys' n (nd : n ≤ d) t p r (tω : N.mem t (j ω)) (pX : N.mem p (j (X n))) (c : KPair_d N r t p) :
      N.mem r (j A) := by
    obtain ⟨a,aω,rfl⟩ := (full ω t).mp tω
    obtain ⟨b,bX,rfl⟩ := (full (X n) p).mp pX
    obtain ⟨q,cq⟩ := K.total a b
    have eq := kpair_unique_l N ent (image_kpair_l j full cq) c
    exact eq ▸ mem.mpr (keys n nd a b q aω bX cq)
  obtain_dep ⟨b,distinct,tagω⟩ := il_archive_layout_l ext hw ord
  let rules := il_archive_rules_m ω A k I J E S z one X b fixed
  obtain_dep ⟨B,spec,_⟩ := af_rules_forbidden_exact_l ext sep hw ord words rules
  have spec' := af_forbidden_spec_image_l ext ent j inj full spec
  rw [il_archive_rules_image_l j full ω A k I J E S z one X b fixed] at spec'
  have distinct' : (b.image_m j).tags_m.Nodup := by
    rw [Il_archive_layout.tags_image_l,List.Nodup,List.pairwise_map]
    exact distinct.imp (fun h eq => h (inj eq))
  have tags' s (hs : s ∈ (b.image_m j).tags_m) : N.mem s (j ω) := by
    rw [Il_archive_layout.tags_image_l] at hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    exact mem.mpr (tagω a ha)
  have left := il_bad_archive_checks_l ext sep pair hw ord zw ow ne words ew ref ωA iw
    prodA prodω grid depth rows keys fixed b distinct tagω spec
  have right := il_bad_archive_checks_l ent sep' pair' hw' ord' (mem.mpr zw) (mem.mpr ow) (inj.ne ne) words'
    (sub ew) ref' (sub ωA) (sub iw)
    (image_product_l (hEM := ext) (hPM := pair) (hEN := ent) (hPN := pair') j inj full prodA)
    (image_product_l (hEM := ext) (hPM := pair) (hEN := ent) (hPN := pair') j inj full prodω)
    (grid.image_l ext ent pair pair' j inj full) depth (fun n nd => sub (rows n nd)) keys'
    (fixed.map (il_fixed_image_m j full)) (b.image_m j) distinct' tags' spec'
  exact left.trans ((branches B (fun s hs => ((spec s).mp hs).1)).trans right.symm)

end YesMetaZFC.SetTheory.Pmax
