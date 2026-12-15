import Proofs.BlsAggregateKeys.RISCVBlockPath
namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)

set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

def initTrace (s : CPU) := initXTrace s ++ initYTrace (initX s) ++ initZTrace (initY (initX s))

theorem init_path (entry s : CPU) (loaded : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (pc : s.pc = entry.pc + 44#64)
    (g : InitSpace (s.reg 2#5) (entry.pc + 24208#64))
    (r : Read s (entry.pc+24208#64) 6) (x : Write s (s.reg 2#5) 6)
    (y : Write s (s.reg 2#5+48#64) 6) (z : Write s (s.reg 2#5+96#64) 6) :
    Replay (imagesAt entry) s (initTrace s) (prepared s) := by
  have lit : s.pc + 24164#64 = entry.pc + 24208#64 := by rw [pc,BitVec.add_assoc];rfl
  obtain ⟨mx,sx,px,ox,kx,nx⟩ := initX_effect s (by rw [lit];exact g.valid)
    (by rw [BitVec.add_zero];exact g.first) (by rw [lit,BitVec.add_zero];exact g.x)
  have mid : (initX s).pc + 24128#64 = entry.pc + 24208#64 := by
    rw [px,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my,sy,py,oy,ky,ny⟩ := initY_effect (initX s) (by rw [mid];exact g.valid)
    (by rw [sx];exact g.second) (by rw [mid,sx];exact g.y)
  have X := initX_path entry s loaded exec pc (by rw [lit];exact r) (by rw [BitVec.add_zero];exact x)
  have Y := initY_path entry (initX s) (X.keeps_code loaded) (X.keeps_exec exec)
    (by rw [px,pc,BitVec.add_assoc];rfl)
    (by rw [mid];exact fun i lt => X.keeps_access _ (r i lt))
    (by rw [sx];exact fun i lt => X.keeps_access _ (y i lt))
  have XY := X.append Y
  have Z := initZ_path entry (initY (initX s)) (XY.keeps_code loaded) (XY.keeps_exec exec)
    (by rw [py,px,pc,BitVec.add_assoc,BitVec.add_assoc];rfl)
    (by rw [sy,sx];exact fun i lt => XY.keeps_access _ (z i lt))
  exact XY.append Z

end Crypto.BlsAggregateKeys.RISCV64
