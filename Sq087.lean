import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq087 : run [3364539363, 2944518723, 2565108243, 2223601875] es = true := by decide +kernel
end SqLite
