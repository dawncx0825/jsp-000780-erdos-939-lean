import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq118 : run [937890625, 895745041, 855036081, 815730721] es = true := by decide +kernel
end SqLite
