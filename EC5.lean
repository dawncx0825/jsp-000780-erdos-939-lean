import CertStep
namespace Erdos939.C62
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
def group37 : GridC := [(32, 128, 13778)]
theorem s37_1 : Good 32 128 1 769 := seg_good (by decide +kernel)
theorem s37_769 : Good 32 128 769 1537 := seg_good (by decide +kernel)
theorem s37_1537 : Good 32 128 1537 2305 := seg_good (by decide +kernel)
theorem s37_2305 : Good 32 128 2305 3073 := seg_good (by decide +kernel)
theorem s37_3073 : Good 32 128 3073 3841 := seg_good (by decide +kernel)
theorem s37_3841 : Good 32 128 3841 4609 := seg_good (by decide +kernel)
theorem s37_4609 : Good 32 128 4609 5377 := seg_good (by decide +kernel)
theorem s37_5377 : Good 32 128 5377 6145 := seg_good (by decide +kernel)
theorem s37_6145 : Good 32 128 6145 6913 := seg_good (by decide +kernel)
theorem s37_6913 : Good 32 128 6913 7681 := seg_good (by decide +kernel)
theorem s37_7681 : Good 32 128 7681 8449 := seg_good (by decide +kernel)
theorem s37_8449 : Good 32 128 8449 9217 := seg_good (by decide +kernel)
theorem s37_9217 : Good 32 128 9217 9985 := seg_good (by decide +kernel)
theorem s37_9985 : Good 32 128 9985 10753 := seg_good (by decide +kernel)
theorem s37_10753 : Good 32 128 10753 11521 := seg_good (by decide +kernel)
theorem s37_11521 : Good 32 128 11521 12289 := seg_good (by decide +kernel)
theorem s37_12289 : Good 32 128 12289 13057 := seg_good (by decide +kernel)
theorem s37_13057 : Good 32 128 13057 13778 := seg_good (by decide +kernel)
theorem covers37 : allC group37 := one_cert (complete_seg (stop := 13778) (by decide) (combine (combine (combine (combine s37_1 s37_769) (combine s37_1537 s37_2305)) (combine (combine s37_3073 s37_3841) (combine s37_4609 (combine s37_5377 s37_6145)))) (combine (combine (combine s37_6913 s37_7681) (combine s37_8449 s37_9217)) (combine (combine s37_9985 s37_10753) (combine s37_11521 (combine s37_12289 s37_13057))))))
#print axioms covers37
end Erdos939.C62
