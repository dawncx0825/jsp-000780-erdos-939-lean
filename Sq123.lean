import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq123 : run [332150625, 312900721, 294499921, 276922881] es = true := by decide +kernel
end SqLite
