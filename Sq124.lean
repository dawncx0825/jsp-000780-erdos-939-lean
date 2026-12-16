import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq124 : run [260144641, 244140625, 228886641, 214358881] es = true := by decide +kernel
end SqLite
