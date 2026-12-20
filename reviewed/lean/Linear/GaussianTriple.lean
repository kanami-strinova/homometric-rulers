import GaussianThreshold
open Finset
noncomputable section
namespace LinearCode.Gauss
open LinearCode.Law
variable {k r n : ℕ}

def take (f : Array2 (Vec k r)) (p : Coord k r) := f p.1.val p.2
def extend (x : Space (Coord k r)) (u y : Vec k r) : ℝ :=
  if h : u ∈ rows (Vec k r) then x (⟨u,h⟩,y) else 0

lemma take_extend (x : Space (Coord k r)) : take (extend x) = x := by
  funext i
  simp only [take,extend,dif_pos i.1.property]

lemma idx (f : Array2 (Vec k r)) :
    ∑ i : Coord k r, f i.1.val i.2 = ∑ u ∈ rows (Vec k r), ∑ y, f u y := by
  rw [Fintype.sum_prod_type]
  exact sum_coe_sort _ (fun u => ∑ y, f u y)

def draw (t : ℝ) (a : Mat k r) (b : Noise k r) := take (obs t a b)

def Hard (k r n : ℕ) (t : ℝ) : Prop :=
  Nonempty (Noise k r) ∧
  (∀ a : Mat k r, ∀ i : Coord k r,
    (∑ b, draw t a b i) / num (Noise k r) = vertices t a i) ∧
  (∀ (a : Mat k r) (x : Space (Coord k r)),
    (∑ b, (dot (fun i => draw t a b i - vertices t a i) x)^2) / num (Noise k r) ≤ norm x) ∧
  (∀ est : Space (Fin n × Coord k r) → Space (Coord k r), ∃ a : Mat k r,
    (2:ℝ)^r/64 ≤ (∑ z : Fin n → Noise k r, err (vertices t a)
      (est (fun p => draw t a (z p.1) p.2))) / (num (Noise k r))^n)

lemma restrict_loss (t : ℝ) (a : Mat k r) (x : Space (Coord k r)) :
    err (vertices t a) x = loss (target t a) (extend x) := by
  refine Eq.trans ?_ (idx (fun u y => (target t a u y-extend x u y)^2))
  exact sum_congr rfl fun i _ => by simp [vertices,extend,i.1.property]

theorem triple (hk : 4 ≤ k) (hr : 2 ≤ r) (hn : 0 < n)
    (hlo : 1+(r*r+2)*n ≤ (k+r)*(k+r)) (hhi : (k+r)*(k+r) ≤ 16*(r+1)^2*n) :
    ∃ t s : ℝ, 0 < t ∧ t^2*2^r = dim k r - 2 ∧ 0 < s ∧ s^2 = 2^r ∧
      Hard k r n t ∧ Comparison k r n t s := by
  obtain ⟨hne,t,ht,he,_,hmean,hvar,hard⟩ := rank_risk hk hr hlo
  obtain ⟨s,hs,hq⟩ := positive_root (show (0:ℝ) < 2^r by positivity)
  refine ⟨t,s,ht,he,hs,hq,?_,models hk hr hn hhi ht he hs hq⟩
  refine ⟨hne,fun a i => hmean a _ i.1.property _,?_,?_⟩
  · intro a x
    have e (b : Noise k r) : dot (fun i => draw t a b i - vertices t a i) x =
        ∑ u ∈ rows (Vec k r), ∑ y, (obs t a b u y-target t a u y)*extend x u y := by
      refine Eq.trans ?_ (idx (fun u y => (obs t a b u y-target t a u y)*extend x u y))
      exact sum_congr rfl fun i _ => by simp [draw,vertices,take,extend,i.1.property]
    have f : norm x = ∑ u ∈ rows (Vec k r), ∑ y, (extend x u y)^2 := by
      refine Eq.trans ?_ (idx (fun u y => (extend x u y)^2))
      exact sum_congr rfl fun i _ => by simp [extend,i.1.property]
    simp only [e,f]
    exact hvar a _
  · intro est
    obtain ⟨a,ha⟩ := hard (fun z => extend (est (fun p => take (z p.1) p.2)))
    refine ⟨a,?_⟩
    simp only [restrict_loss]
    exact ha

#print axioms triple
end LinearCode.Gauss
