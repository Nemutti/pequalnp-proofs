import OrbitData
-- cfa808178bc3fae291745f9a239408427cb5c63d077593688a6609d6254fd778
namespace PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism.Orbit10And11Packed
open OrdinaryProfileChecker OrdinaryStockSearch CompactReplay
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem b0 : ∀ j : Fin 24, accept (0+j.val) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem b1 : ∀ j : Fin 24, accept (24+j.val) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem b2 : ∀ j : Fin 24, accept (48+j.val) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem b3 : ∀ j : Fin 24, accept (72+j.val) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem b4 : ∀ j : Fin 24, accept (96+j.val) := by decide +kernel

end PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism.Orbit10And11Packed
