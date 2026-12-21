import WideOR.Upper.Families
import WideOR.Upper.BlockPass
import WideOR.Upper.Word
import WideOR.Upper.Leaf
import WideOR.Upper.Schedules
import WideOR.Upper.Compression
import WideOR.Upper.AllLengths

/-! Ensure the constructive error results are included in the default build. -/
open WideOR.Upper
#print axioms clean_block
#print axioms assembled
#print axioms bell_composed
#print axioms exact_compression
#print axioms fourier_or
#print axioms all_lengths
#print axioms block_family
#print axioms bell_family
#print axioms depth_budgets
#print axioms Layers.block_schedule
#print axioms Layers.port_frame
#print axioms Layers.ordered
#print axioms Layers.mask_pairs
#print axioms Layers.weight_pairs
#print axioms Layers.parity_fan
#print axioms Layers.leaf_budget
#print axioms Layers.dyadic_control
#print axioms Layers.dyadic_cost
#print axioms Graph.greedy_ok
#print axioms Layers.block_result
#print axioms Layers.bell_result
