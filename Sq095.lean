import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq095 : run [16610312161, 16243247601, 15882300625, 15527402881] es = true := by decide +kernel
end SqLite
