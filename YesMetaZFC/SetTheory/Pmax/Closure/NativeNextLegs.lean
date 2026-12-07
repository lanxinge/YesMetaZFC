import YesMetaZFC.SetTheory.Pmax.Closure.NativeTruth
import YesMetaZFC.SetTheory.Pmax.Closure.StageRoot

/-! # 在实际工作条件内收集共同后继的逐行完整初等图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

variable (K : W.Models KP) in
private set_predicate Cl_leg_pick_d / cl_leg_pick_m (ω N N' j i f) in W using K.1, (kp_pair_l K) :=
  ⟪∃ Y A c R d S, rd_entry0_sat_l(i,Y,N) ∧ rd_entry0_sat_l(i,A,N') ∧ Smem_d(c,Y,R) ∧ Smem_d(d,A,S) ∧
    smap_sat_l(ω,c,d,Y,A,f) ∧
    ∀ x y, rd_entry0_sat_l(x,y,f) ↔ x ∈ Y ∧ rd_entry0_sat_l(x,y,j)⟫

/-- 所有箭头是原共同箭头的实际限制。利用工作条件已有的幂集、分离和分支，
    逐行回收背景的完整初等性，再在同一条件内统一选取整列。 -/
theorem cl_native_next_legs_l (Z : M.Models ZF) (K : W.Models KP) (e : W.Domain → M.Domain)
    (ei : Function.Injective e) (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    (wf : WellFounded M.mem) (sep : Sep_schema_d W) {ω κ B C z E δ a F N J X β b F' N' J' V j : W.Domain}
    (hw : W.IsOmega ω) (nw : M.IsOmega (e ω)) (lim : W.IsLimitOrdinal κ) (branch : Mb_branch_schema_d W κ)
    (sub : W.MemberSubset ω κ) (power : W.IsPowerSetOf B κ) (codes : Scode_d (kp_pair_l K) ω C)
    (uniform : Sc_uniform_schema_d W ω) (old : Cl_countable_rows_native_d K ω z δ a E F N J X)
    (next : Cl_countable_rows_native_d K ω z β b E F' N' J' V)
    (ambient : ∀ i Y A c R d S, Rd_entry_d i Y N → Rd_entry_d i A N' →
      Smem_d (kp_pair_l K) c Y R → Smem_d (kp_pair_l K) d A S → ∃ f : W.Domain,
        Smap_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e c) (e d) (e Y) (e A) (e f) ∧
        ∀ x y, Rd_entry_d x y f ↔ W.mem x Y ∧ Rd_entry_d x y j) :
    ∃ H, W.IsSetFunction (kp_pair_l K) H ∧ W.IsDomainOf (kp_pair_l K) ω H ∧
      ∀ i Y A f c R d S, Rd_entry_d i Y N → Rd_entry_d i A N' → Rd_entry_d i f H →
        Smem_d (kp_pair_l K) c Y R → Smem_d (kp_pair_l K) d A S → Smap_d (kp_pair_l K) ω c d Y A f ∧
        ∀ x y, Rd_entry_d x y f ↔ W.mem x Y ∧ Rd_entry_d x y j := by
  let I := kp_pair_l K
  obtain_dep ⟨D,h,grid,index⟩ := co_ad_nat_index_l Z K sep e ei full hw nw
  have pair := (oc_grid_read_l K.1 (KP.exists_pair K)).mp grid
  obtain_dep ⟨_,_,nf,nd,_,_,_,_,union⟩ := old.1
  obtain_dep ⟨_,_,nf',nd',_,_,_,_,union'⟩ := next.1
  obtain_dep ⟨g,gi⟩ := old.2
  obtain_dep ⟨g',gi'⟩ := next.2
  let φ : BinarySchema 4 := {
    code := closedₛ cl_leg_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  let ρ : Env W 4 := ⟨fun k => [ω,N,N',j].get k,fun _ => ω⟩
  have sat i f : φ.denote ρ i f ↔ Cl_leg_pick_d K ω N N' j i f := readₛ cl_leg_pick_sat_l K ..
  obtain_dep ⟨H,_,fn,read⟩ := uniform φ ρ ω (fun _ h => h) (by
    intro i iw
    obtain_dep ⟨Y,iy⟩ := (nd i).mp iw
    obtain_dep ⟨A,ia⟩ := (nd' i).mp iw
    obtain_dep ⟨c,R,_,left,_,_⟩ := old.root_fields_l K iy
    obtain_dep ⟨d,S,_,right,_,_⟩ := next.root_fields_l K ia
    have sy : W.MemberSubset Y X := fun x hx => (union x).mpr ⟨i,iw,Y,iy,hx⟩
    have sa : W.MemberSubset A V := fun x hx => (union' x).mpr ⟨i,iw,A,ia,hx⟩
    obtain_dep ⟨P,space⟩ := cl_countable_space_l K pair index (co_injection_restrict_l K sy ((co_inj0_iff_l K).mp gi)) sub power
    obtain_dep ⟨Q,space'⟩ := cl_countable_space_l K pair index (co_injection_restrict_l K sa ((co_inj0_iff_l K).mp gi')) sub power
    obtain_dep ⟨f,map,edge⟩ := ambient i Y A c R d S iy ia left right
    exact ⟨f,(sat i f).mpr ⟨Y,A,c,R,d,S,iy,ia,left,right,
      cl_smap_pull_l K Z e ei full wf sep lim branch sub hw nw codes left.1 right.1 space space' map,edge⟩⟩)
  have hf := fn0_function_l K fn
  refine ⟨H,hf.1,hf.2.1,?_⟩
  intro i Y A f c R d S iy ia if₀ left right
  obtain_dep ⟨Y₀,A₀,c₀,R₀,d₀,S₀,iy₀,ia₀,left₀,right₀,map,edge⟩ := (sat i f).mp (read i f if₀)
  have ey := nf.2 i Y₀ Y iy₀ iy
  have ea := nf'.2 i A₀ A ia₀ ia
  subst Y₀ A₀
  obtain ⟨rfl,rfl⟩ := smem_unique_l I K.1 left left₀
  obtain ⟨rfl,rfl⟩ := smem_unique_l I K.1 right right₀
  exact ⟨map,edge⟩

end YesMetaZFC.SetTheory.Pmax
