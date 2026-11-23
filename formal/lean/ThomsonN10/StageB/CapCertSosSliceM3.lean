import ThomsonN10.StageB.CapCertSosData

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace ThomsonN10.StageB.CapCertSosSliceM3

open ThomsonN10.StageB.CapCertSosData

theorem kron_t_m3 : checkKronCapAtT (wForT (-3 : Int)) (-3 : Int) = true := by decide +kernel

end ThomsonN10.StageB.CapCertSosSliceM3
