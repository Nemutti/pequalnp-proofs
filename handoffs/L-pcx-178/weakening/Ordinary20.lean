import NormalComplete
import OrbitComplete
-- afe8e04e408577f7a7528a448dcabad2b52482463801e0e16761699841ff0f5c,2aab430a1ecb785877bf09b06bfe8f741bfd3ba6cb682ffee6faf92847ada5d2
namespace PEqualNP.Outside.Ordinary10ProfileNormalization
open OrdinaryPackedSearch.Isomorphism.Orbit10And11Packed
private def within (i : Fin 9) : Fin 48 := ⟨i.val,by have hi := i.isLt; omega⟩
private theorem fuel_equal : ∀ i : Fin 9,startFuel (within i)=10 := by decide
private theorem stock_equal : ∀ (i : Fin 9) (q : Query),startStock (within i) q=logProfile i q.2 q.1 := by decide
theorem eleven_questions {qs : List Query} (s : RectangleSearch.Solves RectangleSearch.rect RectangleSearch.asks initialLeaves qs) : 11≤qs.length := by
  apply eleven_of_profiles _ s
  intro i qs solved supplies length
  apply no_solution (within i) solved
  · intro q
    rw [stock_equal]
    exact supplies q
  · rw [fuel_equal,length]
end PEqualNP.Outside.Ordinary10ProfileNormalization
/-!
Glue from the 39 certified eleven-question stocks to the 12-question
three-hole lower bound, followed by the restriction and W≤2 budget.
Place after Ordinary11Orbit.part, Orbit10And11PackedCertificate.lean, and
MixedGame104Orbit.lean.
-/

namespace PEqualNP.Outside.Ordinary11Orbit

open PEqualNP.Outside.RectangleSearch

def RejectsElevenProfiles : Prop :=
  ∀ i : Fin 39, ∀ qs : List TraceQuery,
    RectangleSearch.Solves RectangleSearch.rect RectangleSearch.asks
      PEqualNP.Outside.Ordinary10ProfileNormalization.initialLeaves qs →
    PEqualNP.Outside.OrdinaryStockSearch.supplies
      (fun q : TraceQuery => logProfile i q.2 q.1) qs →
    qs.length = 11 → False

theorem twelve_of_profiles (reject : RejectsElevenProfiles) {qs : List TraceQuery}
    (s : RectangleSearch.Solves RectangleSearch.rect RectangleSearch.asks
      PEqualNP.Outside.Ordinary10ProfileNormalization.initialLeaves qs) :
    12 ≤ qs.length := by
  have lower := PEqualNP.Outside.Ordinary10ProfileNormalization.eleven_questions s
  by_contra! short
  have len : qs.length = 11 := by omega
  have transfer {gs : List (TracePoint → Prop)} {vs : List TraceQuery}
      (p : RectangleSearch.Solves RectangleSearch.rect RectangleSearch.asks gs vs) :
      PEqualNP.Outside.Small10.Solves PEqualNP.Outside.Small10.rect gs vs := by
    induction p with
    | done mem full => exact .done mem full
    | use v l r shape yes no tail ih => exact .use v l r shape yes no ih
  have support := PEqualNP.Outside.Small10.each_hole_three_distinct (transfer s)
  obtain ⟨i,qs',size,proof,cap⟩ := normalize_eleven_trace s len support
  exact reject i qs' proof cap size

theorem twenty_of_profiles (reject : RejectsElevenProfiles) {qs : List RectangleSearch.BigCell}
    (s : RectangleSearch.Solves RectangleSearch.rect RectangleSearch.asks
      (List.ofFn (fun i : Fin 5 =>
        (RectangleSearch.absent i : RectangleSearch.BigPoint → Prop))) qs) :
    20 ≤ qs.length := by
  apply PEqualNP.Outside.RestrictionBudgets.twenty_queries
  intro c
  have m := twelve_of_profiles reject (RectangleSearch.restrict_missing c qs s)
  rw [RectangleSearch.project_length] at m
  exact m

end PEqualNP.Outside.Ordinary11Orbit

namespace PEqualNP.Outside.Ordinary11Orbit

open PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism.Orbit10And11Packed

def certificateIndex (i : Fin 39) : Fin 48 := ⟨i.val + 9, by omega⟩

theorem certificate_fuel : ∀ i : Fin 39, startFuel (certificateIndex i) = 11 := by
  decide

theorem certificate_stock_matches_log :
    ∀ i : Fin 39, ∀ q : TraceQuery,
      startStock (certificateIndex i) q = logProfile i q.2 q.1 := by
  decide

theorem rejects_eleven_profiles : RejectsElevenProfiles := by
  intro i qs proof cap len
  have stockCap :
      PEqualNP.Outside.OrdinaryStockSearch.supplies
        (startStock (certificateIndex i)) qs := by
    intro q
    rw [certificate_stock_matches_log]
    exact cap q
  have fuelBound : qs.length ≤ startFuel (certificateIndex i) := by
    rw [certificate_fuel]
    omega
  exact no_solution (certificateIndex i) proof stockCap fuelBound

end PEqualNP.Outside.Ordinary11Orbit

