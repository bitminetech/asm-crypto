import Proofs.KzgBitReversal.ARM64Trace
import Proofs.KzgBitReversal.ARM64Outside

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay)
open Crypto.KzgCellIndices.ARM64 (observations)
open Crypto.ChaCha20.ARM64 (execute)

def entered (s : Arm64.State) : Arm64.State :=
  ((s.writeReg64 .x1 (s.mem.read64 (s.readReg64 .x1))).writeReg64 .x2
    (s.mem.read64 (s.readReg64 .x2))).setPC (s.pc + 8)

theorem enter_effect (s : Arm64.State)
    (n : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (stride : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    runDecoded prepareInputs s = entered s := by
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at n
  change s.mem.canRead (s.regs.regs 2#5) 8 = true at stride
  simp [prepareInputs, entered, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.MemWidth.bytes, Arm64.State.advancePC, Arm64.State.setPC,
    BitVec.add_assoc, n, stride] at *

theorem enter_registers (s : Arm64.State) :
    (entered s).readReg64 .x0 = s.readReg64 .x0 ∧
    (entered s).readReg64 .x1 = s.mem.read64 (s.readReg64 .x1) ∧
    (entered s).readReg64 .x2 = s.mem.read64 (s.readReg64 .x2) ∧
    (entered s).readReg64 .lr = s.readReg64 .lr := by
  simp [entered, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.lr]

theorem enter_replay {base : Word} (s : Arm64.State) (pc : s.pc = base)
    (live : s.status = .Running) (loaded : (image base).CodeLoaded s.mem)
    (n : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (stride : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    ∃ events, Replay (image base) s prepareInputs events (entered s) := by
  have ready : (entered s).status = .Running := live
  have physical : checkStraightLine image 0 prepareInputs = true := by decide +kernel
  have atStart : s.pc = base + 0#64 := by simpa using pc
  obtain ⟨events, run⟩ := fragment_replay physical atStart loaded (by rwa [enter_effect s n stride])
  exact ⟨events, (enter_effect s n stride) ▸ run⟩

def inputTrace (pc sp n stride : Word) : List InstructionObservation :=
  [⟨pc, pc + 4, sp, sp, [⟨false, n, 8⟩]⟩,
   ⟨pc + 4, pc + 8, sp, sp, [⟨false, stride, 8⟩]⟩]

theorem enter_trace (s : Arm64.State)
    (n : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (stride : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    observations prepareInputs s = inputTrace s.pc s.sp (s.readReg64 .x1) (s.readReg64 .x2) := by
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at n
  change s.mem.canRead (s.regs.regs 2#5) 8 = true at stride
  simp [prepareInputs, inputTrace, observations, instructionObservation, dataAccesses, execute,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalAddrMode, Arm64.State.readReg,
    Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.MemWidth.bytes, BitVec.add_assoc, n, stride] at *

end Crypto.KzgBitReversal.ARM64
