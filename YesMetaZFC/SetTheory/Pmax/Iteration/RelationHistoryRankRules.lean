import YesMetaZFC.Model.SetTheory.Relations.NumericProgramPack
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationRankCoordinates
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 同一实数表上的秩域及下降规则 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Il_rank_out_d / il_rank_out_m (ω E one x v a) in M using ext :=
  ⟪x ∈ ω ∧ Formula.satisfies_extensionalEq_iff_eq(v,one) ∧ ¬ a ∈ E⟫

variable (ext : Extensional M) in
private set_predicate Il_rank_not_down_d / il_rank_not_down_m (ω S one v:8) in M using ext :=
  ⟪v[0] ∈ ω ∧ v[1] ∈ ω ∧ kpair0_sat_l(v[2] ,v[0] ,v[1] ) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[3] ,one) ∧ Formula.satisfies_extensionalEq_iff_eq(v[4] ,one) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[5] ,one) ∧ ¬ rd_entry0_sat_l(v[6] ,v[7] ,S)⟫

private noncomputable def il_rank_range_tpl_m : Nr_tpl 3 5 2 where
  guard := il_rank_out_m (.bound 3) (.bound 4) (.bound 7) (.bound 0) (.bound 1) (.bound 2)
  closed := il_rank_out_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  bounded := .conj (.mem ..) (.conj (.atom ..) (.neg (.mem ..)))
  tag := fun i => ([5,6] : List (Fin 8)).get i
  key := fun _ => 0
  value := Fin.succ

private noncomputable def il_rank_edge_tpl_m : Nr_tpl 8 6 5 where
  guard := il_rank_not_down_m (.bound 8) (.bound 9) (.bound 13) (fun i => .bound (i.castAdd 6))
  closed := il_rank_not_down_m_freeClosed _ _ _ _ rfl rfl rfl (fun _ => rfl)
  bounded := .conj (.mem ..) (.conj (.mem ..) (.conj (kpair0_delta_l ..)
    (.conj (.atom ..) (.conj (.atom ..) (.conj (.atom ..) (.neg (rd_entry0_delta_l ..)))))))
  tag := fun i => ([10,10,11,12,12] : List (Fin 14)).get i
  key := fun i => ([0,1,2,0,1] : List (Fin 14)).get i
  value := fun i => ([3,4,5,6,7] : List (Fin 8)).get i

noncomputable def il_rank_rules_m (ω A k E S dt rt t one : M.Domain) : List (Af_rule M) :=
  [il_rank_range_tpl_m.rule_m A k (fun i => [ω,E,dt,t,one].get i),
    il_rank_edge_tpl_m.rule_m A k (fun i => [ω,S,dt,rt,t,one].get i)]

/-- 根检验的同一张实数表可以继续检验秩值和逐边下降。秩列只读指定的原序数副本。 -/
theorem il_rank_rules_l (ext : Extensional M)
    {ω A k E S dt rt t one D R F f : M.Domain} {X Y : Nat → M.Domain}
    (ωA : M.MemberSubset ω A) (box : M.MemberSubset (X 1) A) (grid : Nr_grid_d ω X Y)
    (dw : M.MemberSubset D ω) (ff : Fn0_d ω ω f) (rank : Fn0_d ω ω F) (ow : M.mem one ω)
    (dom : Nr_bits_read_d A k f one ω dt D) (edge : Nr_bits_read_d A k f one (X 1) rt R)
    (col : ∀ x, M.mem x ω → ∀ a, (Nr_tag_value_d A k f t x a ↔ Rd_entry_d x a F)) :
    (∀ r ∈ il_rank_rules_m ω A k E S dt rt t one, ¬ r.reject_d f) ↔
      (∀ x a, M.mem x D → Rd_entry_d x a F → M.mem a E) ∧
      ∀ x y a b, M.mem x D → M.mem y D → Rd_entry_d x y R →
        Rd_entry_d x a F → Rd_entry_d y b F → Rd_entry_d a b S := by
  classical
  let u (i : Fin 5) : M.Domain := [ω,E,dt,t,one].get i
  let v (i : Fin 6) : M.Domain := [ω,S,dt,rt,t,one].get i
  have range_guard (a : Fin 3 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 3 5 (fun _ => M.Domain) a u,fun _ => A⟩ : Env M 8)
        il_rank_range_tpl_m.guard ↔ Il_rank_out_d ω E one (a 0) (a 1) (a 2) := by
    have h := il_rank_out_sat_l ext (⟨@Fin.addCases 3 5 (fun _ => M.Domain) a u,fun _ => A⟩ : Env M 8)
      (.bound 3) (.bound 4) (.bound 7) (.bound 0) (.bound 1) (.bound 2)
    exact h
  have edge_guard (a : Fin 8 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 8 6 (fun _ => M.Domain) a v,fun _ => A⟩ : Env M 14)
        il_rank_edge_tpl_m.guard ↔ Il_rank_not_down_d ω S one a := by
    have h := il_rank_not_down_sat_l ext
      (⟨@Fin.addCases 8 6 (fun _ => M.Domain) a v,fun _ => A⟩ : Env M 14)
      (.bound 8) (.bound 9) (.bound 13) (fun i => .bound (i.castAdd 6))
    simpa only [il_rank_edge_tpl_m,Definitional.Term.eval,Fin.addCases_left] using! h
  have r₀ := il_rank_range_tpl_m.rule_l (k := k) ext ωA ff u
  have r₁ := il_rank_edge_tpl_m.rule_l (k := k) ext ωA ff v
  have cell x y p (xw : M.mem x ω) (yw : M.mem y ω) (h : KPair_d M p x y) :
      M.mem p (X 1) := (grid.step 0 p).mpr ⟨x,xw,y,grid.start.symm ▸ yw,h⟩
  refine ⟨fun pass => ?_,fun ok r hr => ?_⟩
  · have good₀ := (not_congr r₀).mp (pass _ (.head _))
    have good₁ := (not_congr r₁).mp (pass _ (.tail _ (.head _)))
    constructor
    · intro x a xD xa
      apply Classical.byContradiction
      intro aE
      have xw := dw x xD
      let vals : List {y : M.Domain // M.mem y A} := [⟨x,ωA x xw⟩,⟨one,ωA one ow⟩,⟨a,ωA a (rank.bound_l xa).2⟩]
      let w : Fin 3 → M.Domain := fun j => (vals.get j).val
      refine good₀ ⟨w,fun j => (vals.get j).property,(range_guard w).mpr ⟨xw,rfl,aE⟩,?_⟩
      intro j
      exact Fin.cases ((dom x xw).mpr xD) (Fin.cases ((col x xw a).mpr xa) (fun i => Fin.elim0 i)) j
    · intro x y a b xD yD xy xa yb
      apply Classical.byContradiction
      intro ab
      obtain_dep ⟨p,c,hp⟩ := xy
      have xw := dw x xD
      have yw := dw y yD
      have pX := cell x y p xw yw c
      let vals : List {j : M.Domain // M.mem j A} :=
        [⟨x,ωA x xw⟩,⟨y,ωA y yw⟩,⟨p,box p pX⟩,⟨one,ωA one ow⟩,⟨one,ωA one ow⟩,⟨one,ωA one ow⟩,
          ⟨a,ωA a (rank.bound_l xa).2⟩,⟨b,ωA b (rank.bound_l yb).2⟩]
      let w : Fin 8 → M.Domain := fun i => (vals.get i).val
      refine good₁ ⟨w,fun i => (vals.get i).property,(edge_guard w).mpr ⟨xw,yw,c,rfl,rfl,rfl,ab⟩,?_⟩
      intro j
      exact Fin.cases ((dom x xw).mpr xD) (Fin.cases ((dom y yw).mpr yD) (Fin.cases ((edge p pX).mpr hp)
        (Fin.cases ((col x xw a).mpr xa) (Fin.cases ((col y yw b).mpr yb) (fun i => Fin.elim0 i))))) j
  · rcases List.mem_cons.mp hr with eq | hr
    · subst r
      apply (not_congr r₀).mpr
      rintro ⟨w,_,h,c⟩
      obtain_dep ⟨xw,yes,no⟩ := (range_guard w).mp h
      have dx : Nr_tag_value_d A k f dt (w 0) (w 1) := c 0
      have a : Nr_tag_value_d A k f t (w 0) (w 2) := c 1
      exact no (ok.1 (w 0) (w 2) ((dom _ xw).mp (yes ▸ dx)) ((col _ xw _).mp a))
    · have eq := List.mem_singleton.mp hr
      subst r
      apply (not_congr r₁).mpr
      rintro ⟨w,_,h,c⟩
      obtain_dep ⟨xw,yw,p,yes₁,yes₂,yes₃,no⟩ := (edge_guard w).mp h
      have dx : Nr_tag_value_d A k f dt (w 0) (w 3) := c 0
      have dy : Nr_tag_value_d A k f dt (w 1) (w 4) := c 1
      have r : Nr_tag_value_d A k f rt (w 2) (w 5) := c 2
      have a : Nr_tag_value_d A k f t (w 0) (w 6) := c 3
      have b : Nr_tag_value_d A k f t (w 1) (w 7) := c 4
      exact no (ok.2 (w 0) (w 1) (w 6) (w 7) ((dom _ xw).mp (yes₁ ▸ dx)) ((dom _ yw).mp (yes₂ ▸ dy))
        ⟨w 2,p,(edge _ (cell _ _ _ xw yw p)).mp (yes₃ ▸ r)⟩ ((col _ xw _).mp a) ((col _ yw _).mp b))

end YesMetaZFC.SetTheory.Pmax
