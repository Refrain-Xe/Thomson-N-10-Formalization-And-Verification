import ThomsonN10.StageB.CapCertSosData

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace ThomsonN10.StageB.CapCertSosSliceM2

open ThomsonN10.StageB.CapCertSosData

theorem kron_t_m2 : checkKronCapAtT (wForT (-2 : Int)) (-2 : Int) = true := by decide +kernel

end ThomsonN10.StageB.CapCertSosSliceM2
