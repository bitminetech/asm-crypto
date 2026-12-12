import Proofs.KzgFrInverse.ARMWordCopy
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
open Crypto.Poly1305.ARM64 (Replay)

def copyPairEvents (pc sp src dst : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, src, 8⟩, ⟨false, src + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem pair_events (s : State)
    (read0 : s.mem.canRead (s.readReg64 .x11) 8 = true)
    (read1 : s.mem.canRead (s.readReg64 .x11 + 8#64) 8 = true)
    (write0 : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (write1 : s.mem.canWrite (s.readReg64 .x12 + 8#64) 8 = true) :
    decodedEvents copyPair s = copyPairEvents s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x12) := by
  have r0 : s.mem.canRead (s.regs.regs 11#5) 8 = true := read0
  have r1 : s.mem.canRead (s.regs.regs 11#5 + 8#64) 8 = true := read1
  have w0 : s.mem.canWrite (s.regs.regs 12#5) 8 = true := write0
  have w1 : s.mem.canWrite (s.regs.regs 12#5 + 8#64) 8 = true := write1
  simp (config := {decide := true}) [copyPair, copyPairEvents, decodedEvents, instructionObservation, dataAccesses,
    execInstWithSvc, execLdp, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
    Memory.readSized, Memory.writeSized, MemWidth.bytes, State.setMem, State.setPC, State.advancePC,
    State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    BitVec.add_assoc, r0, r1, w0, w1]

theorem copy_events (s : State) (read : ReadBlock s.mem (s.readReg64 .x11))
    (write : WriteBlock s.mem (s.readReg64 .x12)) :
    decodedEvents (copyPair ++ copyPair) s =
      copyPairEvents s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x12) ++
      copyPairEvents (s.pc + 8#64) s.sp (s.readReg64 .x11 + 16#64) (s.readReg64 .x12 + 16#64) := by
  let t := copiedPair s
  rcases pair_registers s with ⟨source, destination, pc, sp, _, mem⟩
  have r0 : t.mem.canRead (t.readReg64 .x11) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x11 = _ from source]
    exact writeWords_canRead _ _ _ _ _ _ read.third
  have r1 : t.mem.canRead (t.readReg64 .x11 + 8#64) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x11 = _ from source, BitVec.add_assoc]
    exact writeWords_canRead _ _ _ _ _ _ read.fourth
  have w0 : t.mem.canWrite (t.readReg64 .x12) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x12 = _ from destination, writeWords_canWrite]
    exact write.third
  have w1 : t.mem.canWrite (t.readReg64 .x12 + 8#64) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x12 = _ from destination,
      writeWords_canWrite, BitVec.add_assoc]
    exact write.fourth
  rw [decodedEvents_append, pair_events s read.first read.second write.first write.second,
    pair_effect s read.first read.second write.first write.second, pair_events t r0 r1 w0 w1, pc, sp, source, destination]

theorem copy_trace_eq {img : Program} {s t u v : State} {evS evT : List InstructionObservation}
    (left : Replay img s (copyPair ++ copyPair) evS u)
    (right : Replay img t (copyPair ++ copyPair) evT v)
    (rs : ReadBlock s.mem (s.readReg64 .x11)) (rt : ReadBlock t.mem (t.readReg64 .x11))
    (ws : WriteBlock s.mem (s.readReg64 .x12)) (wt : WriteBlock t.mem (t.readReg64 .x12))
    (known : PublicRegisters [11#5, 12#5] s t) : evS = evT := by
  rw [left.decoded_events, right.decoded_events, copy_events s rs ws, copy_events t rt wt, known.pc, known.stack]
  have src : s.readReg64 .x11 = t.readReg64 .x11 := known.values 11#5 (by decide)
  have dst : s.readReg64 .x12 = t.readReg64 .x12 := known.values 12#5 (by decide)
  rw [src, dst]

end Crypto.Kzg.FrInverse.ARM64
