import Mask
import Mathlib.Data.Fintype.Prod
open Finset
namespace Filler

/- A concrete two-colour filler. The ambient coordinate is Fin (100*D).
Use ordinary integer differences in the graph. Modular equivalence on
the available interval and the choice of shift are proved separately. -/

abbrev Coord (D : ℕ) := Fin (100*D)
abbrev Vertex (D : ℕ) := Bool × Coord D
variable {D : ℕ}

def val (x : Coord D) : ℤ := x.val

def vertices (D : ℕ) : Finset (Coord D) :=
  univ.filter (fun x => 10*D ≤ x.val ∧ x.val < 90*D)

def allowed (D : ℕ) : Finset (Vertex D) := univ ×ˢ vertices D

def same (D : ℕ) : Finset ℤ :=
  {3,-3,(D:ℤ),-(D:ℤ),2*(D:ℤ),-(2*(D:ℤ)),3*(D:ℤ),-(3*(D:ℤ)),4*(D:ℤ),-(4*(D:ℤ))}

def cross (D : ℕ) : Finset ℤ :=
  {0,-3,(D:ℤ),(D:ℤ)-3,2*(D:ℤ),2*(D:ℤ)-3,3*(D:ℤ),3*(D:ℤ)-3,4*(D:ℤ),4*(D:ℤ)-3}

lemma same_card (D : ℕ) : (same D).card ≤ 10 := by
  unfold same
  repeat' first | apply (card_insert_le ..).trans; apply Nat.add_le_add_right
                | simp only [card_singleton, le_refl]

lemma cross_card (D : ℕ) : (cross D).card ≤ 10 := by
  unfold cross
  repeat' first | apply (card_insert_le ..).trans; apply Nat.add_le_add_right
                | simp only [card_singleton, le_refl]

lemma same_neg {x : ℤ} (h : x ∈ same D) : -x ∈ same D := by
  simp only [same, mem_insert, mem_singleton] at *
  omega

lemma same_zero (hd : 0 < D) : 0 ∉ same D := by
  simp only [same, mem_insert, mem_singleton]
  omega

lemma cross_bounds {x : ℤ} (hx : x ∈ cross D) : -3 ≤ x ∧ x ≤ 4*(D:ℤ) := by
  simp only [cross, mem_insert, mem_singleton] at hx
  omega

def label (u v : Vertex D) : Bool × ℤ :=
  (v.1, if u.1 then val u.2 - val v.2 else val v.2 - val u.2)

def tags (D : ℕ) (c : Bool) : Finset (Bool × ℤ) :=
  ({c} ×ˢ same D) ∪ ({!c} ×ˢ cross D)

def adj (u : Vertex D) : Finset (Vertex D) :=
  univ.filter (fun v => label u v ∈ tags D u.1)

lemma adj_iff (u v : Vertex D) :
    v ∈ adj u ↔ (v.1 = u.1 ∧ (label u v).2 ∈ same D) ∨
                  (v.1 = !u.1 ∧ (label u v).2 ∈ cross D) := by
  cases ha : u.1 <;> cases hb : v.1 <;> simp [adj,tags,label,ha,hb]

lemma degree (u : Vertex D) : (adj u).card ≤ 20 := by
  have h : (adj u).card ≤ (tags D u.1).card := by
    refine card_le_card_of_injOn (label u) (fun v hv => (mem_filter.mp hv).2) ?_
    intro x hx y hy he
    apply Prod.ext
    · have hf := congrArg Prod.fst he
      exact hf
    apply Fin.ext
    have h' := congrArg Prod.snd he
    simp only [label,val] at h'
    split at h' <;> omega
  refine h.trans ((card_union_le ..).trans ?_)
  simp only [card_product, card_singleton, one_mul]
  exact Nat.add_le_add (same_card D) (cross_card D)

lemma adj_symm (u v : Vertex D) (h : v ∈ adj u) : u ∈ adj v := by
  rcases u with ⟨a,x⟩
  rcases v with ⟨b,y⟩
  cases a <;> cases b <;> simp [adj_iff,label] at h ⊢
  · simpa using same_neg h
  · exact h
  · exact h
  · simpa using same_neg h

lemma adj_self (hd : 0 < D) (u : Vertex D) : u ∉ adj u := by
  rcases u with ⟨a,x⟩
  cases a <;> simp [adj_iff,label,same_zero hd]

def rot (j x : Coord D) : Coord D :=
  ⟨if x.val+j.val < 100*D then x.val+j.val else x.val+j.val-100*D,
    by split <;> omega⟩

lemma rot_inc (j x : Coord D) :
    val (rot j x) - val x = val j ∨
    val (rot j x) - val x = val j - 100*(D:ℤ) := by
  simp only [val,rot]
  split <;> omega

lemma rot_inj (j : Coord D) : Function.Injective (rot j) := by
  intro x y h
  have hh := congrArg Fin.val h
  apply Fin.ext
  simp only [rot] at hh
  split at hh <;> split at hh <;> omega

def back (j x : Coord D) : Coord D :=
  ⟨if x.val < j.val then x.val+100*D-j.val else x.val-j.val,
    by split <;> omega⟩

lemma rot_back (j x : Coord D) : rot j (back j x) = x := by
  apply Fin.ext
  simp only [rot,back]
  split_ifs <;> omega


def jobs (D : ℕ) : Finset (Coord D) :=
  univ.filter (fun j => val j ∉ cross D ∧ val j - 100*(D:ℤ) ∉ cross D)

def first (j : Coord D) :=
  vertices D ∩ (vertices D).image (back j)

def candidates (j : Coord D) : Finset (Vertex D) :=
  (first j).image (fun x => (false,x))

def mate (j : Coord D) (u : Vertex D) : Vertex D :=
  (true, rot j u.2)

lemma first_mem {j x : Coord D} (h : x ∈ first j) :
    x ∈ vertices D ∧ rot j x ∈ vertices D := by
  obtain ⟨hx,hb⟩ := mem_inter.mp h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  exact ⟨hx, by rwa [rot_back]⟩

lemma cand_mem {j : Coord D} {x : Vertex D} (h : x ∈ candidates j) :
    x.1 = false ∧ x.2 ∈ vertices D ∧ (mate j x).2 ∈ vertices D := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact ⟨rfl, first_mem hz⟩

lemma cand_degree (D : ℕ) :
    80*D ≤ (vertices D).card := by
  let f : Fin (80*D) → Coord D := fun x => ⟨10*D+x.val, by omega⟩
  have hi : Function.Injective f := by
    intro x y h
    have e := congrArg Fin.val h
    simp [f] at e
    exact Fin.ext e
  have hs : univ.image f ⊆ vertices D := by
    intro i h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,by unfold f; simp only; omega⟩
  have e := card_le_card hs
  rwa [card_image_of_injective _ hi, card_univ, Fintype.card_fin] at e

lemma cand_count (j : Coord D) : 60*D ≤ (candidates j).card := by
  have hbi : Function.Injective (back j) := by
    intro x y h
    have hc := congrArg (rot j) h
    rwa [rot_back,rot_back] at hc
  have hfu := card_union_add_card_inter (vertices D) ((vertices D).image (back j))
  rw [card_image_of_injective _ hbi] at hfu
  have hub := card_le_univ (vertices D ∪ (vertices D).image (back j))
  rw [Fintype.card_fin] at hub
  have hd := cand_degree D
  unfold candidates first
  rw [card_image_of_injective _ (by intro a b h; exact congrArg Prod.snd h)]
  omega

lemma mate_inj (j : Coord D) (u : Vertex D) (hu : u ∈ candidates j)
    (v : Vertex D) (hv : v ∈ candidates j) (e : mate j u = mate j v) : u = v := by
  apply Prod.ext
  · exact (cand_mem hu).1.trans (cand_mem hv).1.symm
  apply rot_inj j
  have hh := congrArg Prod.snd e
  exact hh

lemma pair_allowed (j : Coord D) (u : Vertex D) (hu : u ∈ candidates j) :
    ({u, mate j u} : Finset (Vertex D)) ⊆ ∅ ∪ allowed D := by
  obtain ⟨_,h₁,h₂⟩ := cand_mem hu
  intro y hy
  apply mem_union_right
  rcases mem_insert.mp hy with rfl | h
  · exact mem_product.mpr ⟨mem_univ _,h₁⟩
  rw [mem_singleton.mp h]
  exact mem_product.mpr ⟨mem_univ _,h₂⟩

lemma pair_indep (hd : 0 < D) (j : Coord D) (hj : j ∈ jobs D)
    (u : Vertex D) (hu : u ∈ candidates j) :
    Mask.Independent adj {u, mate j u} := by
  have hc := (cand_mem hu).1
  have hn : mate j u ∉ adj u := by
    simp [adj_iff,label,mate,hc]
    rcases rot_inc j u.2 with e|e
    · rw [e]
      exact (mem_filter.mp hj).2.1
    · rw [e]
      exact (mem_filter.mp hj).2.2
  intro x hx y hy hy'
  simp only [mem_insert, mem_singleton] at hx hy'
  rcases hx with hx|hx <;> rcases hy' with h|h <;> rw [hx,h] at hy
  · exact adj_self hd _ hy
  · exact hn hy
  · exact hn (adj_symm _ _ hy)
  · exact adj_self hd _ hy


def surv (W : Finset (Vertex D)) (j : Coord D) :=
  (candidates j).filter fun u => u ∈ W ∧ mate j u ∈ W

theorem raw_exists : ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ W : Finset (Vertex D), W ⊆ allowed D ∧ Mask.Independent adj W ∧
      ∀ j ∈ jobs D, 60*D ≤ 2*Mask.cost 20 2 2 * (surv W j).card := by
  obtain ⟨L₀,h⟩ := Mask.construction_scale 20 1
  refine ⟨L₀+1,?_⟩
  intro D hd
  have hp : 0 < D := by omega
  have hcount : (jobs D).card ≤ 1*(100*D)^10 := by
    rw [one_mul]
    have hz := card_le_univ (jobs D)
    rw [Fintype.card_fin] at hz
    exact hz.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨W,_,hw,hi,hm⟩ := h (100*D) (by omega) (Vertex D) (Coord D) adj (allowed D) ∅
    (jobs D) candidates mate degree adj_symm (by simp [Mask.Independent]) (by simp)
    (fun j _ => mate_inj j) (fun j _ => pair_allowed j) (pair_indep hp)
    hcount (fun j _ => by have := cand_count j; omega)
  rw [empty_union] at hw
  exact ⟨W,hw,hi,fun j hj => (cand_count j).trans (hm j hj)⟩


def Congr (D : ℕ) (x e : ℤ) : Prop :=
  ∃ k : ℤ, x = e + k*(100*(D:ℤ))

lemma small {x y : Coord D} {e : ℤ} (hx : x ∈ vertices D)
    (hy : y ∈ vertices D) (hl : -4*(D:ℤ) ≤ e) (hr : e ≤ 4*(D:ℤ))
    (hc : Congr D (val y - val x) e) : val y - val x = e := by
  obtain ⟨k,hk⟩ := hc
  obtain ⟨x₁,x₂⟩ := (mem_filter.mp hx).2
  obtain ⟨y₁,y₂⟩ := (mem_filter.mp hy).2
  have h₀ : 0 ≤ 100*(D:ℤ) := by omega
  rcases lt_trichotomy k 0 with h|h|h
  · have hh := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) h₀
    rw [neg_one_mul] at hh
    unfold val at *
    omega
  · rw [h,zero_mul,add_zero] at hk
    exact hk
  · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) h₀
    rw [one_mul] at hh
    unfold val at *
    omega

lemma jobs_iff (j : Coord D) :
    j ∈ jobs D ↔ ∀ e ∈ cross D, ¬ Congr D (val j) e := by
  constructor
  · intro hj e he hc
    obtain ⟨he₁,he₂⟩ := cross_bounds he
    obtain ⟨hn₁,hn₂⟩ := (mem_filter.mp hj).2
    obtain ⟨k,hk⟩ := hc
    have h₀ : 0 ≤ 100*(D:ℤ) := by omega
    rcases lt_trichotomy k 0 with h|h|h
    · have hh := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) h₀
      rw [neg_one_mul] at hh
      unfold val at *
      omega
    · rw [h,zero_mul,add_zero] at hk
      exact hn₁ (hk.symm ▸ he)
    · by_cases h₁ : k = 1
      · rw [h₁,one_mul] at hk
        exact hn₂ (by rw [hk,add_sub_cancel_right]; exact he)
      have hh := mul_le_mul_of_nonneg_right (show 2 ≤ k by omega) h₀
      unfold val at *
      omega
  intro h
  refine mem_filter.mpr ⟨mem_univ _, fun hc => h _ hc ⟨0, by simp⟩, ?_⟩
  exact fun hc => h _ hc ⟨1, by simp⟩

theorem repair (hd : 6 ≤ D) (a : Coord D) (ha : a.val ≠ 0) :
    ∃ j ∈ jobs D, ∃ e ∈ cross D, val j = val a + e := by
  by_cases h : val a ∈ cross D
  · have e := cross_bounds h
    let z : Coord D := ⟨a.val+4*D,by unfold val at e; omega⟩
    have hz : val z = val a + 4*(D:ℤ) := by unfold val z; simp
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,4*(D:ℤ), by simp [cross], hz⟩ <;>
      intro hc <;> have := cross_bounds hc <;> unfold val at * <;> omega
  by_cases h' : val a - 100*(D:ℤ) ∈ cross D
  · have e := cross_bounds h'
    let z : Coord D := ⟨a.val-3,by omega⟩
    have hz : val z = val a + (-3) := by unfold val z; simp only; unfold val at e; omega
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,-3, by simp [cross], hz⟩ <;>
      intro hc <;> have := cross_bounds hc <;> unfold val at * <;> omega
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,h,h'⟩,0,by simp [cross],by simp⟩


def colour (W : Finset (Vertex D)) (c : Bool) : Finset (Coord D) :=
  univ.filter (fun x => (c,x) ∈ W)

lemma colour_mem {W : Finset (Vertex D)} {c : Bool} {x : Coord D} :
    x ∈ colour W c ↔ (c,x) ∈ W := by simp [colour]

lemma colour_range {W : Finset (Vertex D)} (hw : W ⊆ allowed D) (c : Bool) :
    colour W c ⊆ vertices D :=
  fun _ hx => (mem_product.mp (hw (colour_mem.mp hx))).2

def hits (R S : Finset (Coord D)) (j : Coord D) : Finset (Coord D) :=
  R.filter (fun x => rot j x ∈ S)

lemma hits_bound (W : Finset (Vertex D)) (j : Coord D) :
    (surv W j).card ≤ (hits (colour W false) (colour W true) j).card := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro u hu
    obtain ⟨hc,h₁,h₂⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨colour_mem.mpr ?_,colour_mem.mpr h₂⟩
    rwa [← (cand_mem hc).1, Prod.mk.eta]
  intro x hx y hy he
  apply Prod.ext
  · exact (cand_mem (mem_filter.mp hx).1).1.trans (cand_mem (mem_filter.mp hy).1).1.symm
  exact he

def Avoid (R S : Finset (Coord D)) (E : Finset ℤ) : Prop :=
  ∀ x ∈ R, ∀ y ∈ S, ∀ e ∈ E, ¬ Congr D (val y - val x) e

lemma same_avoid {W : Finset (Vertex D)} (hd : 0 < D)
    (hw : W ⊆ allowed D) (hi : Mask.Independent adj W) (c : Bool) :
    Avoid (colour W c) (colour W c) (same D) := by
  intro x hx y hy e he h
  have hb : -4*(D:ℤ) ≤ e ∧ e ≤ 4*(D:ℤ) := by
    simp only [same,mem_insert,mem_singleton] at he
    omega
  have hdif := small (colour_range hw c hx) (colour_range hw c hy) hb.1 hb.2 h
  have hh : val y - val x ∈ same D := hdif.symm ▸ he
  refine hi _ (colour_mem.mp hx) (c,y) ((adj_iff _ _).mpr (Or.inl ⟨rfl,?_⟩)) (colour_mem.mp hy)
  cases c
  · exact hh
  · simp only [label,ite_true]
    simpa using same_neg hh

lemma cross_avoid {W : Finset (Vertex D)} (hd : 0 < D)
    (hw : W ⊆ allowed D) (hi : Mask.Independent adj W) :
    Avoid (colour W false) (colour W true) (cross D) := by
  intro x hx y hy e he h
  have hb := cross_bounds he
  have hdif := small (colour_range hw false hx) (colour_range hw true hy) (by omega) hb.2 h
  have hh : val y - val x ∈ cross D := hdif.symm ▸ he
  exact hi _ (colour_mem.mp hx) (true,y) ((adj_iff _ _).mpr (Or.inr ⟨rfl,hh⟩)) (colour_mem.mp hy)


def F (D : ℕ) : Finset ℤ := {0,(D:ℤ),2*(D:ℤ),3*(D:ℤ),4*(D:ℤ)}
def G : Finset ℤ := {0,3}

lemma cross_iff (e : ℤ) :
    e ∈ cross D ↔ ∃ f ∈ F D, ∃ g ∈ G, e = f - g := by
  simp only [cross,F,G,mem_insert,mem_singleton]
  constructor
  · intro h
    rcases h with h|h|h|h|h|h|h|h|h|h <;>
      first
      | exact ⟨0, by omega, 0, by omega, by omega⟩
      | exact ⟨0, by omega, 3, by omega, by omega⟩
      | exact ⟨D, by omega, 0, by omega, by omega⟩
      | exact ⟨D, by omega, 3, by omega, by omega⟩
      | exact ⟨2*(D:ℤ), by omega, 0, by omega, by omega⟩
      | exact ⟨2*(D:ℤ), by omega, 3, by omega, by omega⟩
      | exact ⟨3*(D:ℤ), by omega, 0, by omega, by omega⟩
      | exact ⟨3*(D:ℤ), by omega, 3, by omega, by omega⟩
      | exact ⟨4*(D:ℤ), by omega, 0, by omega, by omega⟩
      | exact ⟨4*(D:ℤ), by omega, 3, by omega, by omega⟩
  rintro ⟨f,hf,g,hg,rfl⟩
  omega

def Many (R S : Finset (Coord D)) (j : Coord D) : Prop :=
  60*D ≤ 2*Mask.cost 20 2 2 * (hits R S j).card

theorem filler_exists : ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ R S : Finset (Coord D), R ⊆ vertices D ∧ S ⊆ vertices D ∧
      Avoid R R (same D) ∧ Avoid S S (same D) ∧ Avoid R S (cross D) ∧
      (∀ j : Coord D, (∀ e ∈ cross D, ¬ Congr D (val j) e) → Many R S j) ∧
      ∀ a : Coord D, a.val ≠ 0 →
        ∃ f ∈ F D, ∃ g ∈ G, ∃ j : Coord D, val j = val a + f - g ∧ Many R S j := by
  obtain ⟨D₀,h⟩ := raw_exists
  refine ⟨D₀+6,?_⟩
  intro D hd
  obtain ⟨W,hw,hi,hm⟩ := h D (by omega)
  have hp : 0 < D := by omega
  have hhit : ∀ j ∈ jobs D, Many (colour W false) (colour W true) j :=
    fun j hj => (hm j hj).trans (Nat.mul_le_mul_left _ (hits_bound W j))
  refine ⟨colour W false,colour W true,colour_range hw _,colour_range hw _,
    same_avoid hp hw hi _, same_avoid hp hw hi _,cross_avoid hp hw hi,
    fun j hj => hhit j ((jobs_iff j).mpr hj),?_⟩
  intro a ha
  obtain ⟨j,hj,e,he,hje⟩ := repair (by omega) a ha
  obtain ⟨f,hf,g,hg,rfl⟩ := (cross_iff e).mp he
  exact ⟨f,hf,g,hg,j,by rw [hje,← add_sub_assoc],hhit j hj⟩

#print axioms filler_exists


lemma diff_mem {U : Finset ℤ} (hu : U = F D ∨ U = G) {f g : ℤ}
    (hf : f ∈ U) (hg : g ∈ U) (h : f ≠ g) : f-g ∈ same D := by
  rcases hu with rfl|rfl <;>
    simp only [F,G,same,mem_insert,mem_singleton] at hf hg ⊢ <;> omega

/-- Every filler sum R+F, R+G, S+F and S+G is separately direct modulo p. -/
theorem direct {R : Finset (Coord D)} (hr : R ⊆ vertices D)
    (ha : Avoid R R (same D)) {U : Finset ℤ} (hu : U = F D ∨ U = G)
    {x y : Coord D} {f g : ℤ} (hx : x ∈ R) (hy : y ∈ R) (hf : f ∈ U) (hg : g ∈ U)
    (hc : Congr D (val x + f) (val y + g)) : x = y ∧ f = g := by
  have he : Congr D (val x - val y) (g - f) := by
    obtain ⟨k,hk⟩ := hc
    exact ⟨k,by omega⟩
  have hfg : g = f := by
    by_contra hh
    exact ha y hy x hx _ (diff_mem hu hg hf hh) he
  rw [hfg,sub_self] at he
  have hd := small (hr hy) (hr hx) (by omega) (by omega) he
  unfold val at hd
  exact ⟨Fin.ext (by omega),hfg.symm⟩

lemma hits_sound {R S : Finset (Coord D)} {j x : Coord D} (h : x ∈ hits R S j) :
    x ∈ R ∧ rot j x ∈ S ∧ Congr D (val (rot j x) - val x) (val j) := by
  obtain ⟨hx,hrot⟩ := mem_filter.mp h
  refine ⟨hx,hrot,?_⟩
  rcases rot_inc j x with he|he
  · exact ⟨0,by simpa using he⟩
  exact ⟨-1,by rw [neg_one_mul]; omega⟩

#print axioms direct
#print axioms hits_sound


/-- For any integral target with the given low residue and any red copy
index, one can lift a matching blue digit to one of K copies modulo p*K. -/
theorem copy_lift {R S : Finset (Coord D)} {j x : Coord D} (h : x ∈ hits R S j)
    {a : ℤ} (ha : Congr D a (val j)) {K : ℕ} (l : Fin K) :
    ∃ r : Fin K, ∃ t : ℤ,
      (val (rot j x) + 100*(D:ℤ)*r.val) - (val x + 100*(D:ℤ)*l.val)
        = a + t*(100*(D:ℤ)*K) := by
  obtain ⟨u,hu⟩ := (hits_sound h).2.2
  obtain ⟨v,hv⟩ := ha
  let b : ℤ := v - u + l.val
  have hk : 0 < (K:ℤ) := by have := l.isLt; omega
  have hn := Int.emod_nonneg b (ne_of_gt hk)
  have hb := Int.emod_lt_of_pos b hk
  let r : Fin K := ⟨(b % (K:ℤ)).toNat,by omega⟩
  have hr : (r.val:ℤ) = b - (K:ℤ)*(b / K) := by
    unfold r
    simp only [Int.toNat_of_nonneg hn]
    exact Int.emod_def b K
  refine ⟨r,-(b / K),?_⟩
  rw [hr,hv,show val (rot j x) = val j + u*(100*(D:ℤ)) + val x by omega]
  unfold b
  ring

#print axioms copy_lift

#print axioms cand_count
#print axioms raw_exists
end Filler
