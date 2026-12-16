import Proofs.KzgFrInverse.ARMWordCopy
import Proofs.KzgQuotientInDomain.ARMRegisters

namespace Crypto.Kzg.QuotientInDomain.ARM64

open Crypto.Kzg.BatchInverse (Stored residue stored_transfer)
open Crypto.BlsG1Neg (copiedMemory)
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000


open Arm64
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.Kzg.FrInverse.ARM64 (copyPair copiedPair pair_registers pair_effect four_effect copy_two_words)

def locate : List Instr := [.addSubImm .W64 .ADD .x11 .sp 32 false,
  .addSubImm .W64 .ADD .x12 .x19 0 false]

theorem copy_pairs : copy = locate ++ (copyPair ++ copyPair) := by decide +kernel

def located (s : State) :=
  ((s.writeReg64 .x11 (s.sp + 32#64)).writeReg64 .x12 (s.readReg64 .x19)).setPC (s.pc + 8#64)

theorem locate_effect (s : State) : runDecoded locate s = located s := by
  simp (config := {decide := true}) [located,locate,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem preserve (s : State) (read : ReadBlock s.mem (s.readReg64 .x11))
    (write : WriteBlock s.mem (s.readReg64 .x12)) (i : BitVec 5) (hi : 19 ≤ i.toNat) :
    (runDecoded (copyPair ++ copyPair) s).regs.regs i = s.regs.regs i := by
  let t := copiedPair s
  rcases pair_registers s with ⟨source, destination, pc, sp, status, mem⟩
  have read0 : t.mem.canRead (t.readReg64 .x11) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x11 = _ from source]
    exact writeWords_canRead _ _ _ _ _ _ read.third
  have read1 : t.mem.canRead (t.readReg64 .x11 + 8#64) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x11 = _ from source, BitVec.add_assoc]
    exact writeWords_canRead _ _ _ _ _ _ read.fourth
  have write0 : t.mem.canWrite (t.readReg64 .x12) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x12 = _ from destination, writeWords_canWrite]
    exact write.third
  have write1 : t.mem.canWrite (t.readReg64 .x12 + 8#64) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x12 = _ from destination,
      writeWords_canWrite, BitVec.add_assoc]
    exact write.fourth
  simp only [run_append, pair_effect s read.first read.second write.first write.second]
  rw [show runDecoded copyPair (copiedPair s) = copiedPair t from pair_effect t read0 read1 write0 write1]

  have a : i ≠ 9#5 := by rintro rfl; contradiction
  have b : i ≠ 10#5 := by rintro rfl; contradiction
  have c : i ≠ 11#5 := by rintro rfl; contradiction
  have d : i ≠ 12#5 := by rintro rfl; contradiction
  simp [t,copiedPair,State.writeReg64,State.setMem,State.setPC,RegFile.write,a,b,c,d]


structure Copied (s t : State) : Prop where
  pc : t.pc = s.pc + 24#64
  live : t.status = s.status
  stack : t.sp = s.sp
  stable : ∀ i : BitVec 5, 19 ≤ i.toNat → t.regs.regs i = s.regs.regs i
  memory : t.mem = writeLimbs s.mem (s.readReg64 .x19) (readLimbs s.mem (s.sp + 32#64))

theorem copy_effect (s : State)
    (input : Region.Valid ⟨s.sp + 32#64,32⟩)
    (output : Region.Valid ⟨s.readReg64 .x19,32⟩)
    (apart : Region.Disjoint ⟨s.sp + 32#64,32⟩ ⟨s.readReg64 .x19,32⟩)
    (r : ReadBlock s.mem (s.sp + 32#64)) (w : WriteBlock s.mem (s.readReg64 .x19)) :
    Copied s (runDecoded copy s) := by
  rw [copy_pairs,run_append,locate_effect]
  obtain ⟨mem,sp,pc,live,_⟩ := four_effect (located s) input output apart r w
  refine ⟨pc.trans ?_,live,sp,?_,mem⟩
  · change s.pc + 8#64 + 16#64 = _
    rw [BitVec.add_assoc]
    rfl
  · intro i hi
    rw [preserve (located s) r w i hi]
    have a : i ≠ 11#5 := by rintro rfl; contradiction
    have b : i ≠ 12#5 := by rintro rfl; contradiction
    simp [located,State.writeReg64,State.setPC,RegFile.write,a,b]

theorem Copied.stored {origin s t : State} (c : Copied s t)
    (r : Registers origin s) (l : Layout (request origin) (layoutAt origin)) :
    Stored (request origin).dest s.mem t.mem
      (residue s.mem (acc (layoutAt origin)).base) := by
  rw [c.memory,r.stack,r.dest]
  exact BatchInverse.stored_limbs s.mem (request origin).dest l.result.valid rfl
    (readLimbs s.mem (acc (layoutAt origin)).base)

end Crypto.Kzg.QuotientInDomain.ARM64
