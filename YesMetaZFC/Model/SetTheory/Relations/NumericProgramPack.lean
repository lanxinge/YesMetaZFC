import YesMetaZFC.Model.SetTheory.Relations.NumericProgramCheck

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
  obtain ⟨G,g,hG⟩ := nr_bit_values_l (T := D) ext sep pair zw ow ne prodω
  obtain ⟨H,h,hH⟩ := nr_bit_values_l (T := R) ext sep pair zw ow ne (grid.witness 1)
  obtain ⟨cs,tags,fn,source,rec⟩ := nr_trace_columns_l (A := A) (k := k) ext sep pair zw ow ne grid φ t l T c check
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
        · obtain ⟨j,jd,src⟩ := source v hv
          have vw := tw v.tag (.tail _ (.tail _ (tags ▸ List.mem_map.mpr ⟨v,hv,rfl⟩)))
          exact keys j (Nat.le_trans jd height) v.tag p r vw (src ▸ hp) c
        · exact extra_keys v hv p r hp c
  obtain ⟨f,ff,read⟩ := nr_columns_pack_l ext sep pair ord zw ew ref prodA prodω (a::b::(cs++extra))
    (eq.symm ▸ distinct) typed cover
  have dom p hp := (read a (.head _) p hp one).trans (hG p hp)
  have edge p hp := (read b (.tail _ (.head _)) p hp one).trans (hH p hp)
  have store := rec f (fun v hv => read v (.tail _ (.tail _ (List.mem_append_left _ hv))))
  exact ⟨f,ff,dom,edge,store,fun v hv => read v (.tail _ (.tail _ (List.mem_append_right _ hv))),
    nr_program_check_l ext pair ew ref ωA ff grid hd rows keys
    (tw dt (.head _)) (tw rt (.tail _ (.head _))) dom edge φ t l T c height
    (fun s hs => tw s (.tail _ (.tail _ hs))) check store⟩

end YesMetaZFC.SetTheory.Internal
