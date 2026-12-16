import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq054 : run [6956883693, 6240321451, 5584059449, 4984209207] es = true := by decide +kernel
end SqLite
