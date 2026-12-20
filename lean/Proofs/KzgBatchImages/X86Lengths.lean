import Proofs.KzgBatchImages.X86Observations
import Proofs.KzgBatchImages.Counts
import Proofs.KzgBatchImages.X86Decode
import Proofs.ChaCha20.X86XorControl

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.BatchImages.X86_64.Lengths
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Keccak256 (byteLength)

structure Site where
  index : Nat
  offset : Nat
  ptr : GPR
  n : GPR
  width : Nat

def site : CountField → Site
  | .blobCommitments => ⟨16, 49, .rdx, .r13, 4⟩
  | .blobProofs => ⟨18, 59, .rcx, .r13, 4⟩
  | .cells => ⟨21, 71, .r13, .rax, 4⟩
  | .cellProofs => ⟨23, 81, .r14, .rax, 4⟩
  | .indices => ⟨25, 91, .r12, .rax, 5⟩
  | .receivedCells => ⟨21, 71, .r12, .rax, 5⟩

def failure : Wrapper → Nat × Nat
  | .blob => (566, 2308)
  | .cell => (470, 2352)
  | .recover => (294, 1374)

def bad (k : CountField) := BitVec.ofNat 64 ((failure k.wrapper).2 - (site k).offset)
def nextPC (k : CountField) : BitVec 64 := BitVec.ofNat 64 ((site k).width + 6)

def ops (k : CountField) : List Instr :=
  [⟨.bin .cmp .q (.mem (fromReg (site k).ptr 16)) (.reg (site k).n), (site k).width⟩,
   ⟨.jcc .ne (bad k - nextPC k), 6⟩]

def report : Instr := ⟨.mov .d (.reg .rax) (.imm 15), 5⟩

def bytes : Wrapper → List (Array UInt8)
  | .blob => Crypto.KzgVerifyBlobKzgProofBatch.Image.x86Instructions
  | .cell => Crypto.KzgVerifyCellKzgProofBatch.Image.x86Instructions
  | .recover => Crypto.KzgRecoverCellsAndKzgProofs.Image.x86Instructions

def adxBytes : Wrapper → List (Array UInt8)
  | .blob => Crypto.KzgVerifyBlobKzgProofBatch.Image.x86ADXInstructions
  | .cell => Crypto.KzgVerifyCellKzgProofBatch.Image.x86ADXInstructions
  | .recover => Crypto.KzgRecoverCellsAndKzgProofs.Image.x86ADXInstructions

def matchesImage (code : List (Array UInt8)) (k : CountField) : Prop :=
  let f := failure k.wrapper
  byteLength (code.take (site k).index) = (site k).offset ∧
  ((code.drop (site k).index).take 2).mapM decodeChunk =
    some (ops k) ∧
  byteLength (code.take f.1) = f.2 ∧
  ((code.drop f.1).take 1).mapM decodeChunk = some [report]

theorem linked (k : CountField) : matchesImage (bytes k.wrapper) k ∧ matchesImage (adxBytes k.wrapper) k := by
  cases k <;> unfold matchesImage <;> decide +kernel

def value (s : Cpu) (k : CountField) := s.mem.readSize .q (s.regs.get (site k).ptr + 16)
def n (s : Cpu) (k : CountField) := s.regs.get (site k).n

private theorem cmp_ne (a b : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, BitVec.sub_eq_iff_eq_add]

theorem effect (s : Cpu) (k : CountField) (live : s.ms = none)
    (target : canonical (s.rip + bad k) = true) :
    execute (ops k) s =
      {s with flags := Flags.sub .q (value s k) (n s k) s.flags,
              rip := s.rip + if value s k = n s k then nextPC k else bad k} := by
  have cmp : step ⟨.bin .cmp .q (.mem (fromReg (site k).ptr 16)) (.reg (site k).n), (site k).width⟩ s =
      {s with flags := Flags.sub .q (value s k) (n s k) s.flags,
              rip := s.rip + BitVec.ofNat 64 (site k).width} := by
    simp [value,n,fromReg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  have next : BitVec.ofNat 64 (site k).width + 6#64 = nextPC k := by cases k <;> rfl
  have dest : BitVec.ofNat 64 (site k).width + (6#64 + (bad k - nextPC k)) = bad k := by
    cases k <;> rfl
  simp only [ops,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc,dest]; exact target)]
  simp only [cmp_ne,BitVec.add_assoc,next]
  split <;> simp_all
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem branch (s : Cpu) (k : CountField) (live : s.ms = none)
    (target : canonical (s.rip + bad k) = true) :
    let t := execute (ops k) s
    t.rip = s.rip + (if value s k = n s k then nextPC k else bad k) ∧
    t.mem = s.mem ∧ t.ms = none := by
  dsimp only
  rw [effect s k live target]
  exact ⟨rfl,rfl,live⟩

theorem mismatch (s : Cpu) (k : CountField) (v : k.Request) (base : BitVec 64)
    (pc : s.rip = base + BitVec.ofNat 64 (site k).offset) (live : s.ms = none)
    (target : canonical (s.rip + bad k) = true)
    (space : k.Enough v) (actual : (value s k).toNat = k.observed v)
    (expected : (n s k).toNat = k.expected v) (diff : k.observed v ≠ k.expected v) :
    let t := execute (ops k) s
    t.rip = base + BitVec.ofNat 64 (failure k.wrapper).2 ∧
    k.Rejects v ((step report t).regs.get .rax) ∧ (step report t).mem = s.mem := by
  have ne : value s k ≠ n s k := fun eq => diff (actual.symm.trans ((congrArg BitVec.toNat eq).trans expected))
  obtain ⟨pos,mem,ok⟩ := branch s k live target
  rw [if_neg ne, pc, BitVec.add_assoc] at pos
  have landing : BitVec.ofNat 64 (site k).offset + bad k = BitVec.ofNat 64 (failure k.wrapper).2 := by
    cases k <;> rfl
  rw [landing] at pos
  dsimp only
  rw [report, step_mov_reg_imm .d .rax _ (show Live _ from ok)]
  exact ⟨pos,k.unequal v space diff,mem⟩

open Crypto.Kzg.BatchImages.X86_64 (rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem events (s : Cpu) (k : CountField) (live : s.ms = none) :
    rangeEvents (ops k) s = record s.rip (ops k) [[rd (s.regs.get (site k).ptr + 16)],[]] := by
  simp (config := {decide := true}) [ops,record,rangeEvents,rd,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,step,Cpu.stopped,live,
    Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.setRip]

theorem same_trace (s t : Cpu) (k : CountField) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get (site k).ptr = t.regs.get (site k).ptr) :
    rangeEvents (ops k) s = rangeEvents (ops k) t := by
  rw [events s k ls, events t k lt, pc, ptr]

#print axioms events
#print axioms same_trace
#print axioms linked
#print axioms effect
#print axioms branch
#print axioms mismatch
end Crypto.Kzg.BatchImages.X86_64.Lengths
