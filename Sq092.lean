import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq092 : run [47258883, 31668003, 20295603, 12301875] es = true := by decide +kernel
end SqLite
