import Blueprint
import TilePart

/-!
The fixed high-digit layout for every admissible MA(1) low digit system.
TileCore separates the high indices both over the integers and modulo 75600.
TilePart lifts their membership, directness, and the two clean windows.
-/
open Finset DirectPair Digits

namespace Pack
open Stamp
open scoped Classical

theorem tile_exists {M D n : ℕ} {R S : Finset (Filler.Coord D)}
    (H : Digits.Good M D R S) (co : BudgetMask.Colours D R S)
    (size : n=100*D*M^4) : ∃ V X Y, Tile M D n R S V X Y := by
  refine ⟨Stamp.top D n,red M n R,blue M n S,?_,topSpan (room H size).2,
    start,finish,dx H co size,dy H co size,?_,?_,redIn H size,blueIn H size,
    ?_,?_,xPart,yPart,xPure H size,yPure H size⟩
  · exact ⟨labels,letter D,rfl,spanLabels,fun j _ => letterOpt D j,injLabel,nearLabel⟩
  · exact sumRange H size fun _ hx => (mem_filter.mp hx).1
  · exact sumRange H size fun _ hx => (mem_filter.mp hx).1
  · intro J l u f hf
    exact topSpec.mpr ⟨High.first J,0,f,Or.inl ⟨J,l,u,rfl,rfl,hf⟩,by ring⟩
  · intro x hx j l u f hf
    exact topSpec.mpr ⟨High.second x (Clean.idx x),j,f,Or.inr ⟨x,hx,rfl,l,u,hf⟩,by ring⟩

#print axioms tile_exists
end Pack

