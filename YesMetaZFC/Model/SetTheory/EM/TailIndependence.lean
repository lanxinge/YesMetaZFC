import YesMetaZFC.Model.SetTheory.EM.TailRegression
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerSeed

/-! # 标准项在相隔尾列上的回归独立性 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

private noncomputable def ti_args_m {r n m k : Nat} (h : Fin r → Fin k) (v : Fin n → Fin k) :
    Fin (n+(r+m+1)+1) → Term (k+m+1+1) :=
  fun i => .bound (Fin.lastCases 0 (Fin.addCases (fun j => ((v j).castAdd m).castSucc.succ)
    (Fin.lastCases (Fin.last (k+m)).succ (Fin.addCases
      (fun j => ((h j).castAdd m).castSucc.succ) (fun j => (j.natAdd k).castSucc.succ)))) i)

private theorem ti_args_closed_l {r n m k : Nat} (h : Fin r → Fin k) (v : Fin n → Fin k)
    (i : Fin (n+(r+m+1)+1)) : ((ti_args_m (m := m) h v i).freeSupport = []) := rfl

private theorem ti_slot_l {n : Nat} (ρ : Env M n) (y : M.Domain) (i : Fin n) :
    (Definitional.Term.eval (ρ.push y) (.bound i.succ)) = ρ.bound i := rfl

private theorem ti_read_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {X R : M.Domain}
    (non : ∃ x, M.mem x X) {r n m k : Nat} (φ : Formula 1 (n+(r+m+1)+1)) (cl : φ.FreeClosed)
    (h : Fin r → Fin k) (v : Fin n → Fin k) (a : Fin k → M.Domain) (b : Fin m → M.Domain) (u : M.Domain)
    (y : (smdl_structure_l I (R := R) non).Domain)
    (ax : ∀ i, M.mem (a i) X) (bx : ∀ i, M.mem (b i) X) (ux : M.mem u X)
    (h₀ : Fin r → M.Domain) (v₀ : Fin n → M.Domain)
    (hx : ∀ i, M.mem (Pr_values_l h₀ b u i) X) (vx : ∀ i, M.mem (v₀ i) X)
    (hr : ∀ i, a (h i) = h₀ i) (vr : ∀ i, a (v i) = v₀ i) :
    Formula.satisfies ((pr_env_l I (R := R) non a b u ax bx ux).push y) (φ.bind (ti_args_m h v)) ↔
      Formula.satisfies (pr_env_l I (R := R) non v₀ (Pr_values_l h₀ b u) y.val vx hx y.property) φ := by
  rw [Formula.satisfies_bind]
  apply Formula.closed_env_l φ cl
  funext i
  apply Subtype.ext
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [ti_args_m,Fin.lastCases_last,Definitional.Env.substitute,pr_env_l,Pr_values_l]
    rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [ti_args_m,Fin.lastCases_castSucc,Fin.addCases_left,Definitional.Env.substitute]
      change Pr_values_l a b u ((v j).castAdd m).castSucc =
        Pr_values_l v₀ (Pr_values_l h₀ b u) y.val (j.castAdd (r+m+1)).castSucc
      simpa only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_left] using vr j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [ti_args_m,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.addCases_right,Definitional.Env.substitute]
        change Pr_values_l a b u (Fin.last (k+m)) = Pr_values_l v₀ (Pr_values_l h₀ b u) y.val
          ((Fin.last (r+m)).natAdd n).castSucc
        simp only [Pr_values_l,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.addCases_right]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp only [ti_args_m,Fin.lastCases_castSucc,Fin.addCases_right,Fin.addCases_left,Definitional.Env.substitute]
          change Pr_values_l a b u ((h j).castAdd m).castSucc = Pr_values_l v₀ (Pr_values_l h₀ b u) y.val
            (((j.castAdd m).castSucc).natAdd n).castSucc
          simpa only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_right,Fin.addCases_left] using hr j
        · simp only [ti_args_m,Fin.lastCases_castSucc,Fin.addCases_right,Definitional.Env.substitute]
          change Pr_values_l a b u (j.natAdd k).castSucc = Pr_values_l v₀ (Pr_values_l h₀ b u) y.val
            (((j.natAdd r).castSucc).natAdd n).castSucc
          simp only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_right]

private theorem ti_inc_join_l {r n : Nat} {h : Fin r → M.Domain} {a : Fin n → M.Domain}
    (ih : ∀ i j, i < j → M.mem (h i) (h j)) (ia : ∀ i j, i < j → M.mem (a i) (a j))
    (cross : ∀ i j, M.mem (h i) (a j)) :
    ∀ i j, i < j → M.mem (Fin.addCases h a i) (Fin.addCases h a j) := by
  intro i j
  refine Fin.addCases (fun i j => ?_) (fun i j => ?_) i j
  · refine Fin.addCases (fun j e => ?_) (fun j _ => ?_) j
    · simpa only [Fin.addCases_left] using ih i j (show i.val < j.val from e)
    · simpa only [Fin.addCases_left,Fin.addCases_right] using cross i j
  · refine Fin.addCases (fun j e => ?_) (fun j e => ?_) j
    · have bad : r + i.val < j.val := e
      omega
    · have lt : r + i.val < r + j.val := e
      simpa only [Fin.addCases_right] using ia i j (show i.val < j.val by omega)

private theorem ti_head_bound_l {r : Nat} {κ : M.Domain} (h : Fin r → M.Domain)
    (hh : ∀ i, M.mem (h i) κ) (inc : ∀ i j, i < j → M.mem (h i) (h j))
    (non : ∃ x, M.mem x κ) : ∃ δ, M.mem δ κ ∧ ∀ i, h i = δ ∨ M.mem (h i) δ := by
  cases r with
  | zero =>
    obtain ⟨δ,hδ⟩ := non
    exact ⟨δ,hδ,fun i => Fin.elim0 i⟩
  | succ r =>
    refine ⟨h (Fin.last r),hh (Fin.last r),fun i => ?_⟩
    by_cases eq : i = Fin.last r
    · exact Or.inl (congrArg h eq)
    · have lt : i < Fin.last r := by
        have ne : i.val ≠ r := fun e => eq (Fin.ext e)
        change i.val < r
        omega
      exact Or.inr (inc i (Fin.last r) lt)

/-- 在同一实际源层中，若一个尾列的值严格低于首点，则任何相隔的同形尾列
    都可以使用该值。头部坐标和全部基集常元逐字固定。 -/
theorem st_tail_independent_l (z : M.Models ZF) {ω κ U H c X R B u : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset κ X) (base : M.MemberSubset B X) (ux : M.mem u X)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (nc : Ed_nonprincipal_d U)
    (cp : Ed_complete_d κ κ U) (nm : Nm_normal_d κ U) (hH : M.mem H U)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B u H)
    {r n m : Nat} (φ : Formula 1 (n+1+(r+m+1)+1)) (cl : φ.FreeClosed)
    (h : Fin r → M.Domain) (a b : Fin (n+1) → M.Domain) (p : Fin m → M.Domain)
    (hh : ∀ i, M.mem (h i) H) (ha : ∀ i, M.mem (a i) H) (hb : ∀ i, M.mem (b i) H)
    (hp : ∀ i, M.mem (p i) B)
    (ih : ∀ i j, i < j → M.mem (h i) (h j)) (ia : ∀ i j, i < j → M.mem (a i) (a j))
    (ib : ∀ i j, i < j → M.mem (b i) (b j))
    (hₐ : ∀ i j, M.mem (h i) (a j)) (aᵦ : ∀ i j, M.mem (a i) (b j)) :
    let I := kp_pair_l (ZF.modelsKP z)
    let N := smdl_structure_l I (R := R) src.1.2.1
    let ax (v : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) H) i := sub _ (hU.1.1 H hH _ (hv i))
    let pv := Pr_values_l h p u
    let px : ∀ i, M.mem (pv i) X := fun i => (pr_env_l I (R := R) src.1.2.1 h p u
      (fun j => sub _ (hU.1.1 H hH _ (hh j))) (fun j => base _ (hp j)) ux).bound i |>.property
    let value (v : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) H) (y : N.Domain) :=
      Formula.satisfies (pr_env_l I (R := R) src.1.2.1 v pv y.val (ax v hv) px y.property) φ
    ((∃ y : N.Domain, M.mem y.val (a 0) ∧ value a ha y) ∨
      (∃ y : N.Domain, M.mem y.val (b 0) ∧ value b hb y)) →
      ∃ y : N.Domain, value a ha y ∧ value b hb y := by
  dsimp only
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) src.1.2.1
  have HK := hU.1.1 H hH
  let ax (v : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) H) i := sub _ (HK _ (hv i))
  let pv := Pr_values_l h p u
  let px : ∀ i, M.mem (pv i) X := fun i =>
    (pr_env_l I (R := R) src.1.2.1 h p u (fun j => sub _ (HK _ (hh j))) (fun j => base _ (hp j)) ux).bound i |>.property
  let value (v : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) H) (y : N.Domain) :=
    Formula.satisfies (pr_env_l I (R := R) src.1.2.1 v pv y.val (ax v hv) px y.property) φ
  change ((∃ y : N.Domain, M.mem y.val (a 0) ∧ value a ha y) ∨
    (∃ y : N.Domain, M.mem y.val (b 0) ∧ value b hb y)) → ∃ y : N.Domain, value a ha y ∧ value b hb y
  intro reg
  let hd (i : Fin r) := i.castAdd (n+1)
  let tl (i : Fin (n+1)) := i.natAdd r
  let χ : Formula 1 (r+(n+1)+m+1) := .existsE
    (.conj (.mem .newest (.bound (((tl 0).castAdd m).castSucc.succ))) (φ.bind (ti_args_m hd tl)))
  have χc : χ.FreeClosed := ⟨⟨rfl,rfl⟩,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (ti_args_closed_l hd tl) _).mpr cl⟩
  have joinMem (v : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) H) :
      ∀ i, M.mem (Fin.addCases h v i) H := Fin.addCases
        (fun i => by simpa only [Fin.addCases_left] using hh i)
        (fun i => by simpa only [Fin.addCases_right] using hv i)
  have χread (v : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) H) :
      Formula.satisfies (pr_env_l I (R := R) src.1.2.1 (Fin.addCases h v) p u
        (fun i => sub _ (HK _ (joinMem v hv i))) (fun i => base _ (hp i)) ux) χ ↔
        ∃ y : N.Domain, M.mem y.val (v 0) ∧ value v hv y := by
    simp only [χ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      ti_slot_l,Definitional.Term.eval_newest]
    apply exists_congr
    intro y
    have q := ti_read_l I (R := R) src.1.2.1 φ cl hd tl (Fin.addCases h v) p u y
      (fun i => sub _ (HK _ (joinMem v hv i))) (fun i => base _ (hp i)) ux h v px (ax v hv)
      (fun j => Fin.addCases_left j) (fun j => Fin.addCases_right j)
    refine and_congr ?_ q
    refine (smem_member_l I src.1 src.2 y _).trans ?_
    change M.mem y.val (Pr_values_l (Fin.addCases h v) p u ((tl 0).castAdd m).castSucc) ↔ M.mem y.val (v 0)
    simp only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_left,Fin.addCases_right,tl]
  have hb₀ (i : Fin r) (j : Fin (n+1)) : M.mem (h i) (b j) :=
    (ord.mem (HK _ (hb j))).transitive (a 0) (aᵦ 0 j) (h i) (hₐ i 0)
  have move (a v : Fin (n+1) → M.Domain) (ha : ∀ i, M.mem (a i) H) (hv : ∀ i, M.mem (v i) H)
      (ia : ∀ i j, i < j → M.mem (a i) (a j)) (iv : ∀ i j, i < j → M.mem (v i) (v j))
      (ca : ∀ i j, M.mem (h i) (a j)) (cv : ∀ i j, M.mem (h i) (v j))
      (reg : ∃ y : N.Domain, M.mem y.val (a 0) ∧ value a ha y) :
      ∃ y : N.Domain, M.mem y.val (v 0) ∧ value v hv y := by
    have is := ti_inc_join_l (h := h) (a := a) ih ia ca
    have it := ti_inc_join_l (h := h) (a := v) ih iv cv
    have comp := Mc_indiscernible_d.standard_l (M := M) z (R := R) hw ord src.1 sub base ux HK ind χ χc
      (Fin.addCases h a) (Fin.addCases h v) p (joinMem a ha) (joinMem v hv) hp is it
    exact (χread v hv).mp (comp.mp ((χread a ha).mpr reg))
  have regAll (v : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) H)
      (iv : ∀ i j, i < j → M.mem (v i) (v j)) (cross : ∀ i j, M.mem (h i) (v j)) :
      ∃ y : N.Domain, M.mem y.val (v 0) ∧ value v hv y :=
    reg.elim (move a v ha hv ia iv hₐ cross) (move b v hb hv ib iv hb₀ cross)
  obtain_dep ⟨δ,hδ,bd⟩ := ti_head_bound_l h (fun i => HK _ (hh i)) ih ⟨a 0,HK _ (ha 0)⟩
  obtain_dep ⟨J,hJ,tail⟩ := nu_tail_l z ord hU nc cp hδ
  obtain_dep ⟨L,inter⟩ := KP.intersection_exists_d k H J
  have hL := FilterZF.inter_mem_d hU.1 hH hJ inter
  have LH x (hx : M.mem x L) := ((inter x).mp hx).1
  have above (v : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) L) i j : M.mem (h i) (v j) := by
    have lt := ((tail _).mp ((inter _).mp (hv j)).2).2
    exact (bd i).elim (fun e => e.symm ▸ lt) (fun e => (ord.mem (HK _ (LH _ (hv j)))).transitive δ lt _ e)
  obtain_dep ⟨v,w,y,hv,hw',hy,iv,iw,vw,vval,wval⟩ :=
    st_separated_values_l z hw ord src tr sub hU nc cp nm hL φ cl pv px (by
      intro v hv iv
      obtain_dep ⟨y,hy,q⟩ := regAll v (fun i => LH _ (hv i)) iv (above v hv)
      exact ⟨y.val,hy,q⟩)
  let join (v w : Fin (n+1) → M.Domain) : Fin (r+((n+1)+(n+1))) → M.Domain :=
    Fin.addCases h (Fin.addCases v w)
  let hd₂ (i : Fin r) := i.castAdd ((n+1)+(n+1))
  let v₂ (i : Fin (n+1)) := (i.castAdd (n+1)).natAdd r
  let w₂ (i : Fin (n+1)) := (i.natAdd (n+1)).natAdd r
  let ε : Formula 1 (r+((n+1)+(n+1))+m+1) :=
    .existsE (.conj (φ.bind (ti_args_m hd₂ v₂)) (φ.bind (ti_args_m hd₂ w₂)))
  have εc : ε.FreeClosed := ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _ (ti_args_closed_l hd₂ v₂) _).mpr cl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (ti_args_closed_l hd₂ w₂) _).mpr cl⟩
  have jm (v w : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) H) (hw : ∀ i, M.mem (w i) H) :
      ∀ i, M.mem (join v w i) H := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [join,Fin.addCases_left] using hh i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa only [join,Fin.addCases_right,Fin.addCases_left] using hv i
      · simpa only [join,Fin.addCases_right] using hw i
  have εread (v w : Fin (n+1) → M.Domain) (hv : ∀ i, M.mem (v i) H) (hw : ∀ i, M.mem (w i) H) :
      Formula.satisfies (pr_env_l I (R := R) src.1.2.1 (join v w) p u
        (fun i => sub _ (HK _ (jm v w hv hw i))) (fun i => base _ (hp i)) ux) ε ↔
        ∃ y : N.Domain, value v hv y ∧ value w hw y := by
    simp only [ε,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff]
    apply exists_congr
    intro y
    have q f a (hV : ∀ i, M.mem (a i) H) (ef : ∀ i, join v w (f i) = a i) :=
      ti_read_l I (R := R) src.1.2.1 φ cl hd₂ f (join v w) p u y
        (fun i => sub _ (HK _ (jm v w hv hw i))) (fun i => base _ (hp i)) ux h a px (ax a hV)
        (fun i => Fin.addCases_left i) ef
    exact and_congr
      (q v₂ v hv (fun i => by simp only [v₂,join,Fin.addCases_left,Fin.addCases_right]))
      (q w₂ w hw (fun i => by simp only [w₂,join,Fin.addCases_right]))
  have jc {v w : Fin (n+1) → M.Domain} (iv : ∀ i j, i < j → M.mem (v i) (v j))
      (iw : ∀ i j, i < j → M.mem (w i) (w j)) (vw : ∀ i j, M.mem (v i) (w j))
      (hc : ∀ i j, M.mem (h i) (v j)) (hd : ∀ i j, M.mem (h i) (w j)) :=
    ti_inc_join_l (h := h) (a := Fin.addCases v w) ih (ti_inc_join_l (h := v) (a := w) iv iw vw) (fun i => Fin.addCases
      (fun j => by simpa only [Fin.addCases_left] using hc i j)
      (fun j => by simpa only [Fin.addCases_right] using hd i j))
  have vh i := LH _ (hv i)
  have wh i := LH _ (hw' i)
  have vi := jc (v := v) (w := w) iv iw vw (above v hv) (above w hw')
  have ai := jc (v := a) (w := b) ia ib aᵦ hₐ hb₀
  have compare := Mc_indiscernible_d.standard_l (M := M) z (R := R) hw ord src.1 sub base ux HK ind ε εc
    (join v w) (join a b) p (jm v w vh wh) (jm a b ha hb) hp vi ai
  exact (εread a b ha hb).mp (compare.mp ((εread v w vh wh).mpr ⟨⟨y,sub _ hy⟩,vval,wval⟩))

/-- 在极限指标以下，把整个有限尾列放到已用的头部指标之后。 -/
theorem ti_earlier_tuple_l (z : M.Models ZF) {κ H e β : M.Domain} (ord : M.IsOrdinal κ)
    (lim : M.IsLimitOrdinal β) (hβ : M.mem β κ)
    (enum : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (step : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ)
    {r n : Nat} (i : Fin r → M.Domain) (j : Fin (n+1) → M.Domain) (h : Fin r → M.Domain) (b : Fin (n+1) → M.Domain)
    (hi : ∀ k, M.mem (i k) β) (oi : ∀ k l, k < l → M.mem (i k) (i l))
    (nj : ∀ k, ¬ M.mem (j k) β)
    (eh : ∀ k, Rd_entry_d (i k) (h k) e) (eb : ∀ k, Rd_entry_d (j k) (b k) e) :
    ∃ a : Fin (n+1) → M.Domain, (∀ k, M.mem (a k) H) ∧
      (∀ k, ∃ ξ, M.mem ξ β ∧ Rd_entry_d ξ (a k) e) ∧ (∀ k l, k < l → M.mem (a k) (a l)) ∧
      (∀ k l, M.mem (h k) (a l)) ∧ ∀ k l, M.mem (a k) (b l) := by
  obtain_dep ⟨δ,hδ,bd⟩ := ti_head_bound_l i hi oi lim.2.1
  obtain_dep ⟨s,hs,ds⟩ := lim.2.2 δ hδ
  obtain_dep ⟨f,fs,inβ,inc⟩ := em_tail_exists_l (fun x hx => lim.1.mem hx) lim.2.2 n hs
  have fκ k := ord.transitive β hβ _ (inβ k)
  obtain_dep ⟨a,ha⟩ := wt_collect_l (fun k => enum.2.2 (f k) (fκ k))
  have head k l : M.mem (i k) (f l) := by
    have df : M.mem δ (f l) := by
      by_cases e : l = 0
      · rw [e,fs]
        exact ds
      · have h0 : (0 : Fin (n+1)) < l := Nat.pos_of_ne_zero (fun eq => e (Fin.ext eq))
        exact (lim.1.mem (inβ l)).transitive (f 0) (inc 0 l h0) δ (fs.symm ▸ ds)
    exact (bd k).elim (fun eq => eq.symm ▸ df) (fun e => (lim.1.mem (inβ l)).transitive δ df _ e)
  have before {x : M.Domain} (hx : M.mem x β) l : M.mem x (j l) := by
    rcases ord.wellOrder.linear.compare β hβ (j l) (enum.input_mem_of_pairMember (eb l)) with eq | lt | gt
    · exact (eq x).mp hx
    · exact (ord.mem (enum.input_mem_of_pairMember (eb l))).transitive β lt x hx
    · exact (nj l gt).elim
  exact_pack ⟨a,fun k => (ha k).1,fun k => ⟨f k,inβ k,(ha k).2⟩,
    fun k l kl => step.2 _ (fκ k) _ (fκ l) (inc k l kl) _ _ (ha k).2 (ha l).2,
    fun k l => step.2 _ (enum.input_mem_of_pairMember (eh k)) _ (fκ l) (head k l) _ _ (eh k) (ha l).2,
    fun k l => step.2 _ (fκ k) _ (enum.input_mem_of_pairMember (eb l)) (before (inβ k) l) _ _ (ha k).2 (eb l)⟩

end YesMetaZFC.SetTheory.Internal
