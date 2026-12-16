import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq015 : run [14795494587, 12607619787, 10671862347, 8968066875] es = true := by decide +kernel
end SqLite
