import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq128 : run [81450625, 74805201, 68574961, 62742241] es = true := by decide +kernel
end SqLite
