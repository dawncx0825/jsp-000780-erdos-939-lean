import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq122 : run [418161601, 395254161, 373301041, 352275361] es = true := by decide +kernel
end SqLite
