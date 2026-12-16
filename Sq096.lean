import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq096 : run [15178486401, 14835483601, 14498327281, 14166950625] es = true := by decide +kernel
end SqLite
