import Proofs.BlsAggregateKeys.ARMTransfer
import Proofs.BlsAggregateKeys.ARMIterate

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)

theorem pair_step (s : Arm64.State)
    (readLow : s.mem.canRead (pairSource s) 8 = true)
    (readHigh : s.mem.canRead (pairSource s + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (pairTarget s) 8 = true)
    (writeHigh : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    let out := runDecoded repeatPair s
    out.mem = (s.mem.write64 (pairTarget s) (s.mem.read64 (pairSource s))).write64
      (pairTarget s + 8#64) (s.mem.read64 (pairSource s + 8#64)) ∧
    pairSource out = pairSource s + 16#64 ∧ pairTarget out = pairTarget s + 16#64 ∧
    out.pc = (if s.readReg64 .x11 = 1#64 then s.pc + 16#64 else s.pc) ∧ out.status = s.status ∧ out.sp = s.sp ∧
    out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
    out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x11 = s.readReg64 .x11 - 1#64 := by
  let u := runDecoded copyPair s
  obtain ⟨mem,src,dst,pc,live,sp,out,key,count,i⟩ := copy_pair s readLow readHigh writeLow writeHigh
  obtain ⟨i',src',dst',pc',sp',mem',live',out',key',count',flag⟩ := lower_count u
  have shape : repeatPair = copyPair ++ ([subOne] ++ [.bCond .NE (-12#64)]) := rfl
  rw [shape,run_append,run_append,back_edge]
  refine ⟨mem'.trans mem,src'.trans src,dst'.trans dst,?_,live'.trans live,sp'.trans sp,
    out'.trans out,key'.trans key,count'.trans count, i'.trans (congrArg (· - 1#64) i)⟩
  have reg : u.readReg64 .x11 = s.readReg64 .x11 := i
  have pos : u.pc = s.pc + 8#64 := pc
  change (runDecoded [subOne] u).pc + (if (runDecoded [subOne] u).pstate.z then 4#64 else -12#64) = _
  rw [pc',pos,flag,reg]
  have zero (x : BitVec 64) : x - 1#64 = 0#64 ↔ x = 1#64 := by bv_omega
  simp only [beq_iff_eq,zero]
  split <;> bv_omega

end Crypto.BlsAggregateKeys.ARM64
