import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq017 : run [3281866875, 2593609227, 2019740427, 1546823547] es = true := by decide +kernel
end SqLite
