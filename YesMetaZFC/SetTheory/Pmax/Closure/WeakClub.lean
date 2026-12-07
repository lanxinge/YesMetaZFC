import YesMetaZFC.SetTheory.KP.Iteration
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform

/-! # 弱工作模型内的实际函数闭点 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}}

/-- 对序数目标上的有界检验取最小成功指标，得到工作模型内的实际图。 -/
theorem cl_least_ordinal_l (K : M.Models KP) {n : Nat} (φ : Delta0BinarySchema n) (ρ : Env M n)
    {X κ : M.Domain} (ord : M.IsOrdinal κ)
    (total : ∀ x, M.mem x X → ∃ y, M.mem y κ ∧ φ.toBinarySchema.denote ρ x y) :
    ∃ F, Fn0_d X κ F ∧ ∀ x y, Rd_entry_d x y F → φ.toBinarySchema.denote ρ x y := by
  let ψ : Delta0BinarySchema (n + 1) := {
    code := closedₛ .conj (.mem .newest (.bound 2)) (.conj
      (binary_pred_m φ.toBinarySchema (fun i => .bound ⟨i.val + 3,by omega⟩) (.bound 1) .newest)
      (Formula.forallMem .newest (.neg
        (binary_pred_m φ.toBinarySchema (fun i => .bound ⟨i.val + 4,by omega⟩) (.bound 2) .newest))))
    delta0 := deltaₛ .conj (.mem ..) (.conj (φ.delta0.bind_l _) (.forallMem _ (.neg (φ.delta0.bind_l _)))) }
  have read x y : ψ.toBinarySchema.denote (ρ.push κ) x y ↔
      M.mem y κ ∧ φ.toBinarySchema.denote ρ x y ∧ ∀ z, M.mem z y → ¬ φ.toBinarySchema.denote ρ x z := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,binary_pred_sat_l]
    rfl
  obtain_dep ⟨F,fn,spec⟩ := co_bounded_graph_l K ψ (ρ.push κ) (A := X) (B := κ) (fun x hx => by
    let χ : Delta0UnarySchema (n + 1) := {
      code := closedₛ binary_pred_m φ.toBinarySchema (fun i => .bound ⟨i.val + 2,by omega⟩) (.bound 1) .newest
      delta0 := deltaₛ φ.delta0.bind_l _ }
    obtain_dep ⟨S,cut⟩ := KP.separation_exists_d K χ (ρ.push x) κ
    have sat y : M.mem y S ↔ M.mem y κ ∧ φ.toBinarySchema.denote ρ x y := by
      refine (cut y).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, χ,binary_pred_sat_l]
      rfl
    obtain_dep ⟨y,yκ,xy⟩ := total x hx
    obtain_dep ⟨v,vS,min⟩ := ord.wellOrder.least S (fun u hu => ((sat u).mp hu).1) ⟨y,(sat y).mpr ⟨yκ,xy⟩⟩
    obtain ⟨vκ,xv⟩ := (sat v).mp vS
    refine ⟨v,vκ,(read x v).mpr ⟨vκ,xv,fun u uv xu => ?_⟩⟩
    rcases min u ((sat u).mpr ⟨ord.transitive v vκ u uv,xu⟩) with eq | vu
    · exact KP.mem_irrefl_d K u (K.1.eq_of_same_members v u eq ▸ uv)
    · exact KP.mem_irrefl_d K v ((ord.mem vκ).transitive u uv v vu))
    (fun x _ y z hy hz => by
      obtain_dep ⟨yκ,xy,my⟩ := (read x y).mp hy
      obtain_dep ⟨zκ,xz,mz⟩ := (read x z).mp hz
      rcases ord.wellOrder.linear.compare y yκ z zκ with eq | yz | zy
      · exact K.1.eq_of_same_members y z eq
      · exact (mz y yz xy).elim
      · exact (my z zy xz).elim)
  exact ⟨F,fn,fun x y xy => ((read x y).mp ((spec x y).mp xy).2).2.1⟩

private set_predicate Cl_prefix_bound_d / cl_prefix_bound_m (κ F γ δ) in M using (Extensional M) :=
  ⟪γ ∈ δ ∧ ∀ x ∈ γ, ∀ y ∈ κ, rd_entry0_sat_l(x,y,F) → y ∈ δ⟫

private theorem cl_prefix_bound_delta_l {n} (κ F γ δ : Term n) :
    (cl_prefix_bound_m κ F γ δ).IsDelta0 :=
  .conj (.mem ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))

private theorem cl_advance_l (K : M.Models KP) {κ F : M.Domain} (lim : M.IsLimitOrdinal κ)
    (fn : Fn0_d κ κ F)
    (bounded : ∀ {α f}, M.mem α κ → Fn0_d α κ f →
      ∃ β, M.mem β κ ∧ ∀ i y, Rd_entry_d i y f → M.mem y β) :
    ∃ G, Fn0_d κ κ G ∧ ∀ γ δ, Rd_entry_d γ δ G →
      M.mem γ δ ∧ ∀ x y, M.mem x γ → Rd_entry_d x y F → M.mem y δ := by
  let ψ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have entry x y : ψ.toBinarySchema.denote ρ x y ↔ Rd_entry_d x y F := readₛ rd_entry0_sat_l K.1 ..
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ cl_prefix_bound_m (.bound 2) (.bound 3) (.bound 1) .newest
    delta0 := deltaₛ cl_prefix_bound_delta_l .. }
  let η : Env M 2 := ⟨Fin.cases κ (fun _ => F),fun _ => F⟩
  have spec γ δ : φ.toBinarySchema.denote η γ δ ↔ Cl_prefix_bound_d κ F γ δ := readₛ cl_prefix_bound_sat_l K.1 ..
  have total γ (γk : M.mem γ κ) : ∃ δ, M.mem δ κ ∧ φ.toBinarySchema.denote η γ δ := by
    obtain_dep ⟨f,ff,read⟩ := co_bounded_graph_l K ψ ρ (A := γ) (B := κ)
      (fun i hi => (fn.2.1 i (lim.1.transitive γ γk i hi)).imp fun y h => ⟨h.1,(entry i y).mpr h.2⟩)
      (fun i _ x y hx hy => (fn0_function_l K fn).1.2 i x y ((entry i x).mp hx) ((entry i y).mp hy))
    obtain_dep ⟨b,bk,cap⟩ := bounded γk ff
    obtain_dep ⟨δ,δk,γδ,sub⟩ : ∃ δ, M.mem δ κ ∧ M.mem γ δ ∧ M.MemberSubset b δ := by
      rcases lim.1.wellOrder.linear.compare γ γk b bk with eq | γb | bγ
      · obtain_dep ⟨δ,δk,bδ⟩ := lim.2.2 b bk
        exact ⟨δ,δk,(K.1.eq_of_same_members γ b eq).symm ▸ bδ,
          fun y yb => (lim.1.mem δk).transitive b bδ y yb⟩
      · exact ⟨b,bk,γb,fun _ h => h⟩
      · obtain_dep ⟨δ,δk,γδ⟩ := lim.2.2 γ γk
        exact ⟨δ,δk,γδ,fun y yb => (lim.1.mem δk).transitive γ γδ y ((lim.1.mem γk).transitive b bγ y yb)⟩
    exact ⟨δ,δk,(spec γ δ).mpr ⟨γδ,fun x xγ y _ xy => sub y (cap x y ((read x y).mpr ⟨xγ,(entry x y).mpr xy⟩))⟩⟩
  obtain_dep ⟨G,g,read⟩ := cl_least_ordinal_l K φ η lim.1 total
  refine ⟨G,g,fun γ δ gd => ?_⟩
  have h := (spec γ δ).mp (read γ δ gd)
  exact ⟨h.1,fun x y xγ xy => h.2 x xγ y (fn.bound_l xy).2 xy⟩

/-- 只用工作模型内的可数序数值有界性，构造函数的非零极限闭点集。 -/
theorem cl_function_club_l (K : M.Models KP) (sep : Sep_schema_d M)
    {ω κ F : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ) (lim : M.IsLimitOrdinal κ)
    (bounded : ∀ {α f}, M.mem α κ → Fn0_d α κ f →
      ∃ β, M.mem β κ ∧ ∀ i y, Rd_entry_d i y f → M.mem y β)
    (fn : Fn0_d κ κ F) :
    ∃ C, Oc_club_d κ C ∧ ∀ α, M.mem α C ↔
      M.mem α κ ∧ M.IsLimitOrdinal α ∧ ∀ x y, M.mem x α → Rd_entry_d x y F → M.mem y α := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .conj (KP.limit0_m .newest) (Formula.forallMem .newest (Formula.forallMem (.bound 2)
      (.imp (rd_entry0_m (.bound 1) .newest (.bound 4)) (.mem .newest (.bound 2)))))
    delta0 := deltaₛ .conj (KP.limit0_delta_l _) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))) }
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => F),fun _ => F⟩
  obtain_dep ⟨C,read⟩ := KP.separation_exists_d K φ ρ κ
  have spec α : M.mem α C ↔ M.mem α κ ∧ M.IsLimitOrdinal α ∧
      ∀ x y, M.mem x α → Rd_entry_d x y F → M.mem y α := by
    refine (read α).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ,Formula.satisfies_conj_iff,KP.limit0_sat_l K,Formula.satisfies_forallMem_iff,
      Formula.satisfies_imp_iff,rd_entry0_sat_l K.1,Formula.satisfies_mem_iff]
    exact and_congr Iff.rfl
      ⟨fun h x y xa xy => h x xa y (fn.bound_l xy).2 xy,fun h x xa y _ xy => h x y xa xy⟩
  refine ⟨C,⟨⟨fun α ha => ((spec α).mp ha).1,fun α aκ acc => ?_⟩,?_⟩,spec⟩
  · refine (spec α).mpr ⟨aκ,acc.limit_l (lim.1.mem aκ),fun x y xa xy => ?_⟩
    obtain_dep ⟨β,ba,xb,bC⟩ := acc.2 x xa
    exact (lim.1.mem aκ).transitive β ba y (((spec β).mp bC).2.2 x y xb xy)
  obtain_dep ⟨G,g,advance⟩ := cl_advance_l K lim fn (fun h f => bounded h f)
  intro β bκ
  obtain_dep ⟨b,bk,bb⟩ := lim.2.2 β bκ
  obtain_dep ⟨z,hz,_⟩ := hw.1.1
  obtain_dep ⟨H,hH,hzH,step⟩ := kp_iterate_l K sep hw hz bk g
  obtain_dep ⟨R,ran⟩ := rd_fun_exists_l K .range H H H
  obtain ⟨α,hα⟩ := KP.exists_union K R
  obtain_dep ⟨d,dk,cap⟩ := bounded wκ hH
  have below : M.MemberSubset α d := by
    intro x xa
    obtain_dep ⟨γ,gr,xg⟩ := (hα x).mp xa
    obtain_dep ⟨n,ng⟩ := (ran γ).mp gr
    exact (lim.1.mem dk).transitive γ (cap n γ ng) x xg
  have trans : M.TransitiveSet α := by
    intro x xa y yx
    obtain_dep ⟨γ,gr,xg⟩ := (hα x).mp xa
    obtain_dep ⟨n,ng⟩ := (ran γ).mp gr
    exact (hα y).mpr ⟨γ,gr,(lim.1.mem (hH.bound_l ng).2).transitive x xg y yx⟩
  have oa := Structure.IsOrdinal.of_transitive_subset (lim.1.mem dk) below trans
  have aκ := ordinal_down_l K oa lim.1 below dk
  have ba := (hα β).mpr ⟨b,(ran b).mpr ⟨z,hzH⟩,bb⟩
  have next γ (gr : M.mem γ R) : ∃ δ, M.mem δ R ∧ Rd_entry_d γ δ G := by
    obtain_dep ⟨n,ng⟩ := (ran γ).mp gr
    obtain_dep ⟨m,mn,mw⟩ := hw.1.2 n (hH.bound_l ng).1
    obtain_dep ⟨δ,_,md⟩ := hH.2.1 m mw
    exact ⟨δ,(ran δ).mpr ⟨m,md⟩,step n m γ δ mn ng md⟩
  have la : M.IsLimitOrdinal α := ⟨oa,⟨β,ba⟩,fun x xa => by
    obtain_dep ⟨γ,gr,xg⟩ := (hα x).mp xa
    obtain_dep ⟨δ,dr,gd⟩ := next γ gr
    exact ⟨γ,(hα γ).mpr ⟨δ,dr,(advance γ δ gd).1⟩,xg⟩⟩
  refine ⟨α,(spec α).mpr ⟨aκ,la,fun x y xa xy => ?_⟩,ba⟩
  obtain_dep ⟨γ,gr,xg⟩ := (hα x).mp xa
  obtain_dep ⟨δ,dr,gd⟩ := next γ gr
  exact (hα y).mpr ⟨δ,dr,(advance γ δ gd).2 x y xg xy⟩

/-- 在弱准备行内交两条俱乐部。使用同一个可数函数有界性实例。 -/
theorem cl_inter_club_l (K : M.Models KP) (sep : Sep_schema_d M)
    {ω κ C D : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ) (lim : M.IsLimitOrdinal κ)
    (bounded : ∀ {α f}, M.mem α κ → Fn0_d α κ f →
      ∃ β, M.mem β κ ∧ ∀ i y, Rd_entry_d i y f → M.mem y β)
    (hc : Oc_club_d κ C) (hd : Oc_club_d κ D) :
    ∃ B, Oc_club_d κ B ∧ ∀ t, M.mem t B → M.mem t C ∧ M.mem t D := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .conj (.mem .newest (.bound 3)) (Formula.existsMem (.bound 2)
      (.conj (.mem (.bound 2) .newest) (.mem .newest (.bound 1))))
    delta0 := deltaₛ .conj (.mem ..) (.existsMem _ (.conj (.mem ..) (.mem ..))) }
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => D),fun _ => C⟩
  have sat x y : φ.toBinarySchema.denote ρ x y ↔
      M.mem y D ∧ ∃ t, M.mem t C ∧ M.mem x t ∧ M.mem t y := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff]
    rfl
  obtain_dep ⟨F,ff,read⟩ := cl_least_ordinal_l K φ ρ lim.1 (X := κ) (by
    intro x xκ
    obtain_dep ⟨t,tC,xt⟩ := hc.2 x xκ
    obtain_dep ⟨y,yD,ty⟩ := hd.2 t (hc.1.1 t tC)
    exact ⟨y,hd.1.1 y yD,(sat x y).mpr ⟨yD,t,tC,xt,ty⟩⟩)
  obtain_dep ⟨B,club,closed⟩ := cl_function_club_l K sep hw wκ lim (fun a f => bounded a f) ff
  refine ⟨B,club,fun β βB => ?_⟩
  obtain_dep ⟨βκ,bl,bound⟩ := (closed β).mp βB
  have reach x (xb : M.mem x β) : ∃ y t, M.mem y β ∧ M.mem y D ∧ M.mem t C ∧ M.mem x t ∧ M.mem t y := by
    obtain_dep ⟨y,_,xy⟩ := ff.2.1 x (lim.1.transitive β βκ x xb)
    obtain_dep ⟨yD,t,tC,xt,ty⟩ := (sat x y).mp (read x y xy)
    exact_pack ⟨y,t,bound x y xb xy,yD,tC,xt,ty⟩
  refine ⟨hc.mem_of_limit_subset_l bl βκ (fun x xb => ?_),hd.mem_of_limit_subset_l bl βκ (fun x xb => ?_)⟩
  · obtain_dep ⟨y,t,yb,_,tC,xt,ty⟩ := reach x xb
    exact ⟨t,bl.1.transitive y yb t ty,xt,tC⟩
  · obtain_dep ⟨y,t,yb,yD,_,xt,ty⟩ := reach x xb
    exact ⟨y,yb,(bl.1.mem yb).transitive t ty x xt,yD⟩

end YesMetaZFC.SetTheory.Pmax
