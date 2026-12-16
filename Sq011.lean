import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq011 : run [10556231283, 3874403907, 257298363, 2767921875] es = true := by decide +kernel
end SqLite
