import ThomsonN10.StageB.CapCertSosData

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace ThomsonN10.StageB.CapCertSosSlice2

open ThomsonN10.StageB.CapCertSosData

theorem kron_t_2 : checkKronCapAtT (wForT 2) 2 = true := by decide +kernel

end ThomsonN10.StageB.CapCertSosSlice2
