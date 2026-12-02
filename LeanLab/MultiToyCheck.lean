import LeanLab.Multi
set_option maxRecDepth 8000000
set_option maxHeartbeats 1000000000
namespace MultiToyCheck
open Multi Wow40
def G : BitGraph where
  n := 5
  adj := [30, 29, 27, 23, 15]
theorem G_toy : violatesToy G = true := by decide
theorem G_violatesN : violatesN 42 G = false := by decide
#print axioms G_toy
end MultiToyCheck
