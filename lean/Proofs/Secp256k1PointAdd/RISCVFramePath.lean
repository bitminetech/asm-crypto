import Proofs.Secp256k1PointAdd.RISCVCopy

namespace Crypto.Secp256k1.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants DataGrants fragment_replay
  callerEnter callerLeave caller_return_pc caller_return_stack caller_return_memory)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

def loadFirst (s : CPU) : CPU := execute firstCopies (openFrame s)

def loadPoint (s : CPU) : CPU := execute inputCopies (openFrame s)
def storePoint (s : CPU) : CPU := execute outputCopies s
def closeFrame (s : CPU) : CPU := execute leaveCode s

theorem load_path {base : Addr} {s : CPU}
    (pc : s.pc = base) (code : loaded image base s) (exec : CodeGrants image base s)
    (save : DataGrants (enterCode ++ setup) s) (copy : DataGrants inputCopies (openFrame s)) :
    ∃ saveEvents copyEvents,
      Replay image base s (enterCode ++ setup) saveEvents (openFrame s) ∧
      Replay image base (openFrame s) inputCopies copyEvents (loadPoint s) := by
  have atEntry : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨first, opened⟩ := fragment_replay frame_checked.1 atEntry code exec save
  have preserved := opened.keeps_code code exec
  have atCopy : (openFrame s).pc = base + BitVec.ofNat 64 58 := by
    change (openFrame s).pc = base + 58#64
    exact (open_frame_effect s).pc.trans (congrArg (fun a => a + 58#64) pc)
  obtain ⟨second, loadedPoint⟩ :=
    fragment_replay frame_checked.2.1 atCopy preserved.1 preserved.2 copy
  exact ⟨first, second, opened, loadedPoint⟩

structure InputGeometry (s : CPU) : Prop where
  firstSource : (source copyIn (openFrame s)).Valid
  firstDestination : (destination copyIn (openFrame s)).Valid
  firstApart : (destination copyIn (openFrame s)).Disjoint (source copyIn (openFrame s))
  secondSource : (source copySecond (openFrame s)).Valid
  secondDestination : (destination copySecond (openFrame s)).Valid
  secondApart : (destination copySecond (openFrame s)).Disjoint (source copySecond (openFrame s))

structure InputsCopied (s : CPU) : Prop where
  first : Copied copyIn (openFrame s) (loadFirst s) 12
  second : Copied copySecond (loadFirst s) (loadPoint s) 12

theorem InputsCopied.registers {s : CPU} (copy : InputsCopied s) (r : Reg) (h : r ≠ 5#5) :
    (loadPoint s).reg r = (openFrame s).reg r :=
  (copy.second.registers r h).trans (copy.first.registers r h)

theorem InputsCopied.secondSource {s : CPU} (copy : InputsCopied s) :
    source copySecond (loadFirst s) = source copySecond (openFrame s) := by
  unfold source
  rw [copy.first.registers _ copySecond.notSource]

theorem InputsCopied.secondDestination {s : CPU} (copy : InputsCopied s) :
    destination copySecond (loadFirst s) = destination copySecond (openFrame s) := by
  unfold destination
  rw [copy.first.registers _ copySecond.notTarget]

theorem InputsCopied.outside {s : CPU} (copy : InputsCopied s) (geometry : InputGeometry s)
    {p : Addr} (first : ¬(destination copyIn (openFrame s)).Contains p)
    (second : ¬(destination copySecond (openFrame s)).Contains p) :
    (loadPoint s).mem.cells p = (openFrame s).mem.cells p := by
  have last := copied_outside copy.second (copy.secondDestination.symm ▸ geometry.secondDestination)
    (copy.secondDestination.symm ▸ second)
  exact last.trans (copied_outside copy.first geometry.firstDestination first)

theorem load_point_effect (s : CPU) (geometry : InputGeometry s) : InputsCopied s := by
  have first : Copied copyIn (openFrame s) (loadFirst s) 12 := by
    unfold loadFirst
    rw [← input_copy_shape]
    exact copy_prefix _ _ _ (by decide) geometry.firstSource geometry.firstDestination geometry.firstApart
  have src : source copySecond (loadFirst s) = source copySecond (openFrame s) := by
    unfold source
    rw [first.registers _ copySecond.notSource]
  have dst : destination copySecond (loadFirst s) = destination copySecond (openFrame s) := by
    unfold destination
    rw [first.registers _ copySecond.notTarget]
  refine ⟨first, ?_⟩
  unfold loadPoint inputCopies
  rw [execute_append, ← second_copy_shape]
  exact copy_prefix _ _ _ (by decide) (src.symm ▸ geometry.secondSource)
    (dst.symm ▸ geometry.secondDestination) (src.symm ▸ dst.symm ▸ geometry.secondApart)

theorem store_point_effect (s : CPU)
    (src : (source copyOut s).Valid) (dst : (destination copyOut s).Valid)
    (apart : (destination copyOut s).Disjoint (source copyOut s)) :
    Copied copyOut s (storePoint s) 12 := by
  unfold storePoint
  rw [← output_copy_shape]
  exact copy_prefix _ _ _ (by decide) src dst apart

theorem store_path {base : Addr} {s : CPU}
    (pc : s.pc = base + 598#64) (work : Resources base s)
    (write : DataGrants outputCopies s) (restore : DataGrants leaveCode (storePoint s))
    (src : (source copyOut s).Valid) (dst : (destination copyOut s).Valid)
    (apart : (destination copyOut s).Disjoint (source copyOut s)) :
    ∃ writeEvents restoreEvents,
      Replay image base s outputCopies writeEvents (storePoint s) ∧
      Replay image base (storePoint s) leaveCode restoreEvents (closeFrame (storePoint s)) := by
  obtain ⟨first, wrote⟩ := fragment_replay frame_checked.2.2.1
    (show s.pc = base + BitVec.ofNat 64 598 from pc) work.parent work.parentExec write
  have preserves := wrote.keeps_code work.parent work.parentExec
  have advanced := (store_point_effect s src dst apart).pc
  have closePC : (storePoint s).pc = base + BitVec.ofNat 64 670 := by
    rw [advanced, pc]
    change base + 598#64 + 72#64 = base + 670#64
    bv_omega
  obtain ⟨second, returned⟩ :=
    fragment_replay frame_checked.2.2.2 closePC preserves.1 preserves.2 restore
  exact ⟨first, second, wrote, returned⟩

theorem close_frame_effect (s : CPU) :
    (closeFrame s).reg 2#5 = s.reg 2#5 + 560#64 ∧
      (closeFrame s).pc = s.mem.read64 (s.reg 2#5 + 448#64) &&& ~~~(1#64) ∧
      (closeFrame s).mem = s.mem :=
  by
    rw [closeFrame, leave_code_effect]
    exact ⟨caller_return_stack _ _, caller_return_pc _ _, caller_return_memory _ _⟩

end Crypto.Secp256k1.PointAdd.RISCV64
