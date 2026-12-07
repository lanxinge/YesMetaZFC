import YesMetaZFC.Model.SetTheory.Relations.NumericTraceColumns

section _merged_0_NumericProgramCheck
/-! # 已装配的真值与见证逐项通过程序 -/
namespace YesMetaZFC.SetTheory.Internal
open InnerModel
universe u
variable {M : Structure.{u}}

theorem nr_stores_root_l {A k f one t T : M.Domain} {X : Nat → M.Domain}
    {n} (φ : Nr_formula n) {l c : Nr_trace M φ} (h : nr_stores_d A k f one X φ t l T c) :
    Nr_bits_read_d A k f one (X n) t T := by
  cases φ with
  | bot | dom | edge => exact h
  | neg | bin | ex => exact h.1

/-- 同一实数精确记录已有证书时，各规则均接受原子列和子式列。 -/
theorem nr_program_check_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k f one dt rt D R : M.Domain} {X Y : Nat → M.Domain}
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (ff : Fn0_d ω ω f) (grid : Nr_grid_d ω X Y) {d : Nat} (hd : 1 ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (dtw : M.mem dt ω) (rtw : M.mem rt ω)
    (dom : Nr_bits_read_d A k f one ω dt D) (edge : Nr_bits_read_d A k f one (X 1) rt R)
    {n} (φ : Nr_formula n) (t : M.Domain) (l : Nr_trace M φ) (T : M.Domain) (c : Nr_trace M φ)
    (height : n + φ.height_l ≤ d) (tw : ∀ s ∈ nr_tags_l M φ t l, M.mem s ω)
    (check : c.check_d ω D R X φ T) (store : nr_stores_d A k f one X φ t l T c) :
    ∀ r ∈ nr_program_m ω A k one dt rt X φ t l, ¬ r.reject_d f := by
  induction φ generalizing t T with
  | @bot n =>
    have h : n ≤ d := by simpa only [Nr_formula.height_l,Nat.add_zero] using height
    have yes := (nr_same_rule_l ext pair ew ref ωA (rows n h) ff (fun _ => t) .bot
      (fun _ p r hp c => keys n h t p r (tw t (.head _)) hp c)).mpr
        (fun p hp => ⟨fun r => check p hp ((store p hp).mp r),False.elim⟩)
    intro r hr
    exact (List.mem_singleton.mp hr).symm ▸ yes
  | @dom n i =>
    have h : n ≤ d := by simpa only [Nr_formula.height_l,Nat.add_zero] using height
    have yes := (nr_atom_rule_l (one := one) (t := t) (s := dt) ext pair ew ref ωA (rows n h) ff (.dom i) (grid.rows_l n)
      (fun p r hp c => keys n h t p r (tw t (.head _)) hp c) (fun a q e => ?_)).mpr ?_
    · intro r hr
      exact (List.mem_singleton.mp hr).symm ▸ yes
    · have eq : q = (a i.castSucc).val := e
      subst q
      exact ⟨ωA _ (a i.castSucc).property,fun r c => keys 0 (Nat.zero_le _) dt _ r dtw
        (grid.start.symm ▸ (a i.castSucc).property) c⟩
    · intro e p q ep k
      have eq : q = (e i.castSucc).val := k
      subst q
      have hp := (grid.rows_l n p).mpr ⟨e,ep,trivial⟩
      exact (store p hp).trans ((check e p ep).trans (dom _ (e i.castSucc).property).symm)
  | @edge n i j =>
    have h : n ≤ d := by simpa only [Nr_formula.height_l,Nat.add_zero] using height
    have box (a : Rt_env ω n) q (c : Nr_atom.key_d (M := M) (.edge i j) (fun i => (a i).val) q) :
        M.mem q (X 1) := (grid.step 0 q).mpr ⟨_,(a i.castSucc).property,_,grid.start.symm ▸ (a j.castSucc).property,c⟩
    have yes := (nr_atom_rule_l (one := one) (t := t) (s := rt) ext pair ew ref ωA (rows n h) ff (.edge i j) (grid.rows_l n)
      (fun p r hp c => keys n h t p r (tw t (.head _)) hp c)
      (fun a q c => ⟨rows 1 hd q (box a q c),fun r k => keys 1 hd rt q r rtw (box a q c) k⟩)).mpr ?_
    · intro r hr
      exact (List.mem_singleton.mp hr).symm ▸ yes
    · intro e p q ep c
      have hp := (grid.rows_l n p).mpr ⟨e,ep,trivial⟩
      refine (store p hp).trans ((check e p ep).trans (?_ : Rd_entry_d _ _ R ↔ M.mem q R) |>.trans
        (edge q (box e q c)).symm)
      exact ⟨fun ⟨r,k,hr⟩ => kpair_unique_l M ext k c ▸ hr,fun h => ⟨q,c,h⟩⟩
  | @neg n φ ih =>
    obtain_dep ⟨s,l⟩ := l
    obtain_dep ⟨U,c⟩ := c
    have h : n ≤ d := by omega
    have sw := tw s (.tail _ (l.root_tag_l φ s))
    let ts : Fin 3 → M.Domain := fun i => [t,s,s].get i
    have typed (i : Fin 3) : M.mem (ts i) ω := Fin.cases (tw t (.head _))
      (Fin.cases sw (Fin.cases sw (fun j => Fin.elim0 j))) i
    have yes := (nr_same_rule_l ext pair ew ref ωA (rows n h) ff ts .neg
      (fun i p r hp c => keys n h _ p r (typed i) hp c)).mpr (fun p hp =>
        (store.1 p hp).trans ((check.2 p hp).trans
          (not_congr (nr_stores_root_l φ store.2 p hp).symm)))
    intro r hr
    rcases List.mem_cons.mp hr with eq | tail
    · exact eq.symm ▸ yes
    · exact ih s l U c height (fun x hx => tw x (.tail _ hx)) check.1 store.2 r tail
  | @bin n b φ ψ ih jh =>
    obtain_dep ⟨⟨s,l⟩,⟨v,m⟩⟩ := l
    obtain_dep ⟨⟨U,c⟩,⟨V,a⟩⟩ := c
    have hh : n + max φ.height_l ψ.height_l ≤ d := height
    have hl := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left φ.height_l ψ.height_l) n) hh
    have hr := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right φ.height_l ψ.height_l) n) hh
    have h : n ≤ d := by omega
    have tl x (hx : x ∈ nr_tags_l M φ s l) := tw x (.tail _ (List.mem_append_left _ hx))
    have tr x (hx : x ∈ nr_tags_l M ψ v m) := tw x (.tail _ (List.mem_append_right _ hx))
    let ts : Fin 3 → M.Domain := fun i => [t,s,v].get i
    have typed (i : Fin 3) : M.mem (ts i) ω := Fin.cases (tw t (.head _))
      (Fin.cases (tl s (l.root_tag_l φ s)) (Fin.cases (tr v (m.root_tag_l ψ v)) (fun j => Fin.elim0 j))) i
    have yes := (nr_same_rule_l (one := one) ext pair ew ref ωA (rows n h) ff ts (.bin b)
      (fun i p r hp c => keys n h _ p r (typed i) hp c)).mpr ?_
    · intro r ht
      rcases List.mem_cons.mp ht with eq | ht
      · exact eq.symm ▸ yes
      · rcases List.mem_append.mp ht with q | q
        · exact ih s l U c hl tl check.1 store.2.1 r q
        · exact jh v m V a hr tr check.2.1 store.2.2 r q
    · intro p hp
      refine (store.1 p hp).trans ((check.2.2 p hp).trans ?_)
      have left := (nr_stores_root_l φ store.2.1 p hp).symm
      have right := (nr_stores_root_l ψ store.2.2 p hp).symm
      cases b
      · exact and_congr left right
      · exact or_congr left right
      · exact imp_congr left right
      · exact iff_congr left right
  | @ex n φ ih =>
    obtain_dep ⟨⟨s,l⟩,w⟩ := l
    obtain_dep ⟨⟨U,c⟩,W⟩ := c
    have hh : n + (φ.height_l+1) ≤ d := height
    have h : n ≤ d := by omega
    have h' : n+1 ≤ d := by omega
    have hφ : n+1+φ.height_l ≤ d := by omega
    have wt := tw w (.tail _ (.head _))
    have st := tw s (.tail _ (.tail _ (l.root_tag_l φ s)))
    have yes := (nr_exists_rule_l (one := one) (t := t) (w := w) (s := s)
      ext pair ew ref ωA (rows n h) (rows (n+1) h')
      (fun p r hp c => keys n h t p r (tw t (.head _)) hp c)
      (fun p r hp c => keys n h w p r wt hp c)
      (fun p r hp c => keys (n+1) h' s p r st hp c) ff).mpr ?_
    · intro r hr
      rcases List.mem_cons.mp hr with eq | tail
      · exact eq.symm ▸ yes
      · exact ih s l U c hφ (fun x hx => tw x (.tail _ (.tail _ hx))) check.1 store.2.1 r tail
    · intro p hp x xw q hq c'
      have tail := nr_stores_root_l φ store.2.1 q hq
      have h := check.2.2 p hp x xw q c'
      exact ⟨fun qU => (store.1 p hp).mpr (h.1 (tail.mp qU)),
        fun pt px => tail.mpr (h.2 ((store.1 p hp).mp pt) ((store.2.2 p hp x).mp px))⟩

end YesMetaZFC.SetTheory.Internal
end _merged_0_NumericProgramCheck

section _merged_1_NumericProgramPack
/-! # 原子列及实际证书共同装配并通过全部节点 -/
namespace YesMetaZFC.SetTheory.Internal
open InnerModel
universe u
variable {M : Structure.{u}}

/-- 从实际原子图和逐子式证书构造单一全长实数。该实数逐列精确读回，并通过整个程序。 -/
theorem nr_program_pack_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z A E S k one dt rt D R P Q : M.Domain} {X Y : Nat → M.Domain}
    (ord : M.IsOrdinal ω) (zw : M.mem z ω) (ow : M.mem one ω) (ne : z ≠ one)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (prodA : ∀ p, M.mem p P ↔ ∃ a, M.mem a A ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x)
    (prodω : ∀ p, M.mem p Q ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x ω ∧ KPair_d M p i x)
    (grid : Nr_grid_d ω X Y) {d : Nat} (hd : 1 ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    {n} (φ : Nr_formula n) (t : M.Domain) (l : Nr_trace M φ) (T : M.Domain) (c : Nr_trace M φ)
    (height : n + φ.height_l ≤ d) (tw : ∀ s ∈ dt :: rt :: nr_tags_l M φ t l, M.mem s ω)
    (extra : List (Nr_column M))
    (extra_fn : ∀ a ∈ extra, Fn0_d a.source ω a.graph)
    (extra_keys : ∀ a ∈ extra, ∀ p r, M.mem p a.source → KPair_d M r a.tag p → M.mem r A)
    (distinct : (dt :: rt :: (nr_tags_l M φ t l ++ extra.map Nr_column.tag)).Nodup)
    (check : c.check_d ω D R X φ T) :
    ∃ f, Fn0_d ω ω f ∧ Nr_bits_read_d A k f one ω dt D ∧ Nr_bits_read_d A k f one (X 1) rt R ∧
      nr_stores_d A k f one X φ t l T c ∧ Nr_columns_read_d A k f extra ∧
      ∀ r ∈ nr_program_m ω A k one dt rt X φ t l, ¬ r.reject_d f := by
  obtain_dep ⟨G,g,hG⟩ := nr_bit_values_l (T := D) ext sep pair zw ow ne prodω
  obtain_dep ⟨H,h,hH⟩ := nr_bit_values_l (T := R) ext sep pair zw ow ne (grid.witness 1)
  obtain_dep ⟨cs,tags,fn,source,rec⟩ := nr_trace_columns_l (A := A) (k := k) ext sep pair zw ow ne grid φ t l T c check
  let a : Nr_column M := ⟨dt,ω,G⟩
  let b : Nr_column M := ⟨rt,X 1,H⟩
  have eq : ((a::b::(cs++extra)).map Nr_column.tag) = dt :: rt :: (nr_tags_l M φ t l ++ extra.map Nr_column.tag) := by
    simp only [List.map_cons,List.map_append,tags,a,b]
  have typed v (hv : v ∈ a::b::(cs++extra)) : Fn0_d v.source ω v.graph := by
    rcases List.mem_cons.mp hv with hv | hv
    · exact hv.symm ▸ g
    · exact (List.mem_cons.mp hv).elim (fun hv => hv.symm ▸ h)
        (fun hv => (List.mem_append.mp hv).elim (fn v) (extra_fn v))
  have cover v (hv : v ∈ a::b::(cs++extra)) (p r : M.Domain) (hp : M.mem p v.source)
      (c : KPair_d M r v.tag p) : M.mem r A := by
    rcases List.mem_cons.mp hv with eq | hv
    · subst v
      exact keys 0 (Nat.zero_le _) dt p r (tw dt (.head _)) (grid.start.symm ▸ hp) c
    · rcases List.mem_cons.mp hv with eq | hv
      · subst v
        exact keys 1 hd rt p r (tw rt (.tail _ (.head _))) hp c
      · rcases List.mem_append.mp hv with hv | hv
        · obtain_dep ⟨j,jd,src⟩ := source v hv
          have vw := tw v.tag (.tail _ (.tail _ (tags ▸ List.mem_map.mpr ⟨v,hv,rfl⟩)))
          exact keys j (Nat.le_trans jd height) v.tag p r vw (src ▸ hp) c
        · exact extra_keys v hv p r hp c
  obtain_dep ⟨f,ff,read⟩ := nr_columns_pack_l ext sep pair ord zw ew ref prodA prodω (a::b::(cs++extra))
    (eq.symm ▸ distinct) typed cover
  have dom p hp := (read a (.head _) p hp one).trans (hG p hp)
  have edge p hp := (read b (.tail _ (.head _)) p hp one).trans (hH p hp)
  have store := rec f (fun v hv => read v (.tail _ (.tail _ (List.mem_append_left _ hv))))
  exact_pack ⟨f,ff,dom,edge,store,fun v hv => read v (.tail _ (.tail _ (List.mem_append_right _ hv))),
    nr_program_check_l ext pair ew ref ωA ff grid hd rows keys
    (tw dt (.head _)) (tw rt (.tail _ (.head _))) dom edge φ t l T c height
    (fun s hs => tw s (.tail _ (.tail _ hs))) check store⟩

end YesMetaZFC.SetTheory.Internal
end _merged_1_NumericProgramPack
