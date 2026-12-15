import Proofs.Secp256k1PointDouble.RISCVCopy

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants DataGrants fragment_replay
  callerEnter callerLeave caller_return_pc caller_return_stack caller_return_memory)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

def loadPoint (s : CPU) : CPU := execute inputCopies (openFrame s)
def storePoint (s : CPU) : CPU := execute outputCopies s
def closeFrame (s : CPU) : CPU := execute (callerLeave 288) s

theorem load_path {base : Addr} {s : CPU}
    (pc : s.pc = base) (code : loaded image base s) (exec : CodeGrants image base s)
    (save : DataGrants (callerEnter 288 ++ setup) s) (copy : DataGrants inputCopies (openFrame s)) :
    ∃ saveEvents copyEvents,
      Replay image base s (callerEnter 288 ++ setup) saveEvents (openFrame s) ∧
      Replay image base (openFrame s) inputCopies copyEvents (loadPoint s) := by
  have atEntry : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨first, opened⟩ := fragment_replay frame_checked.1 atEntry code exec save
  have preserved := opened.keeps_code code exec
  have atCopy : (openFrame s).pc = base + BitVec.ofNat 64 46 := by
    change (openFrame s).pc = base + 46#64
    exact (open_frame_effect s).pc.trans (congrArg (fun a => a + 46#64) pc)
  obtain ⟨second, loadedPoint⟩ :=
    fragment_replay frame_checked.2.1 atCopy preserved.1 preserved.2 copy
  exact ⟨first, second, opened, loadedPoint⟩

theorem load_point_effect (s : CPU)
    (src : (source copyIn (openFrame s)).Valid) (dst : (destination copyIn (openFrame s)).Valid)
    (apart : (destination copyIn (openFrame s)).Disjoint (source copyIn (openFrame s))) :
    Copied copyIn (openFrame s) (loadPoint s) 12 := by
  unfold loadPoint
  rw [← input_copy_shape]
  exact copy_prefix _ _ _ (by decide) src dst apart

theorem store_point_effect (s : CPU)
    (src : (source copyOut s).Valid) (dst : (destination copyOut s).Valid)
    (apart : (destination copyOut s).Disjoint (source copyOut s)) :
    Copied copyOut s (storePoint s) 12 := by
  unfold storePoint
  rw [← output_copy_shape]
  exact copy_prefix _ _ _ (by decide) src dst apart

theorem store_path {base : Addr} {s : CPU}
    (pc : s.pc = base + 334#64) (work : Resources base s)
    (write : DataGrants outputCopies s) (restore : DataGrants (callerLeave 288) (storePoint s))
    (src : (source copyOut s).Valid) (dst : (destination copyOut s).Valid)
    (apart : (destination copyOut s).Disjoint (source copyOut s)) :
    ∃ writeEvents restoreEvents,
      Replay image base s outputCopies writeEvents (storePoint s) ∧
      Replay image base (storePoint s) (callerLeave 288) restoreEvents (closeFrame (storePoint s)) := by
  obtain ⟨first, wrote⟩ := fragment_replay frame_checked.2.2.1
    (show s.pc = base + BitVec.ofNat 64 334 from pc) work.parent work.parentExec write
  have preserves := wrote.keeps_code work.parent work.parentExec
  have advanced := (store_point_effect s src dst apart).pc
  have closePC : (storePoint s).pc = base + BitVec.ofNat 64 406 := by
    rw [advanced, pc]
    change base + 334#64 + 72#64 = base + 406#64
    bv_omega
  obtain ⟨second, returned⟩ :=
    fragment_replay frame_checked.2.2.2 closePC preserves.1 preserves.2 restore
  exact ⟨first, second, wrote, returned⟩

theorem close_frame_effect (s : CPU) :
    (closeFrame s).reg 2#5 = s.reg 2#5 + 400#64 ∧
      (closeFrame s).pc = s.mem.read64 (s.reg 2#5 + 288#64) &&& ~~~(1#64) ∧
      (closeFrame s).mem = s.mem :=
  ⟨caller_return_stack _ _, caller_return_pc _ _, caller_return_memory _ _⟩

end Crypto.Secp256k1.PointDouble.RISCV64
