import YesMetaZFC.SetTheory.LargeCardinal.Extender.RelativeTable
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Truncation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFactor

/-! # 有限元数和有界投影沿截断表传递
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' f P i x b A V n t H D μ E B Q s W : M.Domain}
variable {G K m : M.Domain}

set_predicate existing Ex_bp_d / ex_bp_m (d n i A B) in M :=
  ⟪∀ s, s ∈ B ↔ Fn0_d(n,d,s) ∧ ∃ x, Ex_bp_at_d(d,n,i,A,s,x)⟫

set_predicate Ek_typed_d / ek_typed_m (ω d d' E) in M :=
  ⟪∀ n ∈ ω, ∀ X Y, rd_entry0_sat_l(X,Y,E) → Eg_arity_d(d,n,X) → Eg_arity_d(d',n,Y)⟫

set_predicate Ek_projects_d / ek_projects_m (ω d d' E) in M using (Extensional M) :=
  ⟪∀ n ∈ ω, ∀ m ∈ ω, ∀ i ∈ n, ∀ A B X Y, KP.succ0_sat_l(m,n) →
    rd_entry0_sat_l(A,X,E) → rd_entry0_sat_l(B,Y,E) → Eg_arity_d(d,m,A) →
      Ex_bp_d(d,n,i,A,B) → Ex_bp_d(d',n,i,X,Y)⟫

theoremₛ Ek_typed_d.comp_l (comp : Ek_comp_d E H G)
    (one : Ek_typed_d ω d d' E) (two : Ek_typed_d ω d' μ H) : Ek_typed_d ω d μ G := by
  intro n nw X Y xy ar
  haveₛ⟨B,xb,by'⟩ := (comp _ _).mp xy
  exact two _ nw _ _ by' (one _ nw _ _ xb ar)

theoremₛ Ek_projects_d.comp_l (comp : Ek_comp_d E H G) (typed : Ek_typed_d ω d d' E)
    (one : Ek_projects_d ω d d' E) (two : Ek_projects_d ω d' μ H) : Ek_projects_d ω d μ G := by
  intro n nw m mw i hi A B X Y nm ax by' ar bp
  haveₛ⟨P,ap,px⟩ := (comp _ _).mp ax
  haveₛ⟨Q,bq,qy⟩ := (comp _ _).mp by'
  exact two _ nw _ mw _ hi _ _ _ _ nm px qy (typed _ mw _ _ ap ar)
    (one _ nw _ mw _ hi _ _ _ _ nm ap bq ar bp)

private set_predicate Ek_bound_d / ek_bound_m (d n i A B D) in M :=
  ⟪∀ s ∈ D, s ∈ B ↔ ∃ x ∈ d, Ex_bp_at_d(d,n,i,A,s,x)⟫

private theoremₛ ek_bound_delta_l {l} (d n i A B D : Term l) : (ek_bound_m d n i A B D).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (.existsMem _ (.conj (.mem ..) (.existsMem _ (.conj (.atom ..)
    (.conj (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (src : Eg_source_d ω d V)
    (map : Ra_delta_map_d k V W j) (db : Rd_entry_d d b j)
    (space : Fseq_space_d I ω d' K) (image : Ex_derived_d j K E)
include map db space image

omit map db image in
theoremₛ ek_arity_l (ar : Eg_arity_d b n H) (cut : ∀ t, M.mem t Y ↔ M.mem t K ∧ M.mem t H) :
    Eg_arity_d d' n Y := by
  intro t ty
  obtain ⟨tk,th⟩ := (cut _).mp ty
  haveₛ⟨m,_,fn⟩ := (space _).mp tk
  have f := fn0_of_function_l k fn
  obtain rfl := (ar _ th).domain_eq_l Z.1 f
  exact f

include hw src in
theoremₛ Ex_derived_d.typed_l : Ek_typed_d ω d d' E := by
  intro n nw X Y xy ar
  haveₛ⟨H,xh,cut⟩ := image _ _ xy
  have nn := map.natural_l Z hw src.transitive nw
    (src.closed.naturals_l Z hw (map.inject.1.input_mem_of_pairMember db) _ nw)
  have large : Eg_arity_d b n H := by
    transferₛ from ar via map.delta using [db,nn,xh,eg_arity_delta_l] reading eg_arity_sat_l
  exact ek_arity_l Z space large cut

include hw src in
/-- 有界投影在截断后仍然精确。像中的末坐标小于一个已经落在 d' 的坐标，
其余坐标来自原列，所以整个延长列仍在截断空间。 -/
theoremₛ Ex_derived_d.projects_l (tr : M.TransitiveSet d') (low : M.MemberSubset d' b) :
    Ek_projects_d ω d d' E := by
  intro n nw m mw i hi A B X Y nm ax by' ar bp
  haveₛ⟨P,ap,sx⟩ := image _ _ ax
  haveₛ⟨Q,bq,sy⟩ := image _ _ by'
  have nat r (rw : M.mem r ω) := map.natural_l Z hw src.transitive rw
    (src.closed.naturals_l Z hw (map.inject.1.input_mem_of_pairMember db) _ rw)
  have nn := nat _ nw
  have mm := nat _ mw
  have ii := nat _ (hw.transitive k _ nw _ hi)
  have large : Eg_arity_d b m P := by
    transferₛ from ar via map.delta using [db,mm,ap,eg_arity_delta_l] reading eg_arity_sat_l
  haveₛ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw map db nw
  have small : Ek_bound_d d n i A B D := by
    intro s sd
    exact (bp s).trans ⟨fun h => h.2.imp fun _ hx => ⟨hx.1,hx⟩,
      fun ⟨x,_,hx⟩ => ⟨(sp _).mp sd,x,hx⟩⟩
  have big : Ek_bound_d b n i P Q D' := by
    transferₛ from small via map.delta using [db,nn,ii,ap,bq,dd,ek_bound_delta_l] reading ek_bound_sat_l
  have out := image.typed_l Z hw src map db space _ nw _ _ by' (fun _ h => ((bp _).mp h).1)
  intro s
  constructor
  · intro sY
    have f := out s sY
    have sd := (sp' _).mpr (f.mono_target_l low)
    haveₛ⟨x,_,_,t,tp,st,nx,y,_,iy,xy⟩ := (big s sd).mp ((sy _).mp sY).2
    have yd := (f.bound_l iy).2
    have xd := tr _ yd _ xy
    have ft := large t tp
    have ext : Fn0_d m d' t := by
      apply ft.retarget_l
      intro r a ra
      rcases (nm r).mp (ft.bound_l ra).1 with rn | eq
      · haveₛ⟨u,ud,ru⟩ := f.2.1 _ rn
        have ru' : Rd_entry_d r u t := ru.imp fun p h => ⟨h.1,st p h.2⟩
        exact (fn0_function_l k ft).1.2 _ _ _ ru' ra ▸ ud
      obtain rfl := Z.1.eq_of_same_members _ _ eq
      exact (fn0_function_l k ft).1.2 _ _ _ nx ra ▸ xd
    have tk := (space _).mpr ⟨m,mw,fn0_function_l k ext⟩
    exact ⟨f,x,xd,t,(sx _).mpr ⟨tk,tp⟩,st,nx,y,yd,iy,xy⟩
  rintro ⟨f,x,xd,t,tx,st,nx,y,yd,iy,xy⟩
  have sb := (sp' _).mpr (f.mono_target_l low)
  exact (sy _).mpr ⟨(space _).mpr ⟨n,nw,fn0_function_l k f⟩,
    (big s sb).mpr ⟨x,low _ xd,low _ xd,t,((sx _).mp tx).2,st,nx,y,low _ yd,iy,xy⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
