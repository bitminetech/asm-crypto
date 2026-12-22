import Proofs.P256PointLoad.X86Native
import Proofs.P256PointLoad.ARMField
import Proofs.P256ModMul.X86Frame

namespace Crypto.P256.PointLoad.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.X86_64.LocalReplay (Replay loaded checkFragment fragment_replay DataGrants)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModAdd (Words addLimbs subLimbs selectLimbs selectLimbs_value subtractResidues subtractResidues_value)
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs wordAt)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

def fieldRead (s : Cpu) (r : GPR) : Words := readLimbs s.mem (s.regs.get r)

private theorem field_read_limbs (m : Mem) (p : Val) :
    Crypto.P256.ModMul.X86_64.readLimbs m p = readLimbs m p := by
  simp only [Crypto.P256.ModMul.X86_64.readLimbs, readLimbs, byteView_read64]

structure MulFootprints (s : Cpu) : Prop where
  stack : (Crypto.P256.ModMul.X86_64.stackRegion s).Valid
  scratch : (Crypto.P256.ModMul.X86_64.scratchRegion s).Valid
  result : (Crypto.P256.ModMul.X86_64.resultRegion s).Valid
  left : (Crypto.P256.ModMul.X86_64.leftRegion s).Valid
  right : (Crypto.P256.ModMul.X86_64.rightRegion s).Valid
  table : (Crypto.P256.ModMul.X86_64.tableRegion s).Valid
  stackResult : (Crypto.P256.ModMul.X86_64.stackRegion s).Disjoint (Crypto.P256.ModMul.X86_64.resultRegion s)
  scratchLeft : (Crypto.P256.ModMul.X86_64.scratchRegion s).Disjoint (Crypto.P256.ModMul.X86_64.leftRegion s)
  scratchRight : (Crypto.P256.ModMul.X86_64.scratchRegion s).Disjoint (Crypto.P256.ModMul.X86_64.rightRegion s)
  scratchTable : (Crypto.P256.ModMul.X86_64.scratchRegion s).Disjoint (Crypto.P256.ModMul.X86_64.tableRegion s)

theorem mul_inputs (s : Cpu) (frame : MulFootprints s) (live : s.ms = none)
    (table : Crypto.P256.ModMul.Modulus (fieldRead s .rcx).value (s.mem.readSize .q (s.regs.get .rcx + 32#64)).toNat)
    (right : (fieldRead s .rdx).value < (fieldRead s .rcx).value) :
    Crypto.P256.ModMul.X86_64.InputValues s := by
  obtain ⟨m, _, b, inverse⟩ := Crypto.P256.ModMul.X86_64.initial_values s
    frame.left frame.right frame.table frame.scratch frame.scratchLeft frame.scratchRight frame.scratchTable
  refine ⟨live, ?_, ?_⟩
  · rw [m, inverse]
    simpa only [fieldRead, field_read_limbs, Crypto.P256.ModMul.X86_64.tableRegion] using table
  · rw [b, m]
    simpa only [fieldRead, field_read_limbs, Crypto.P256.ModMul.X86_64.rightRegion,
      Crypto.P256.ModMul.X86_64.tableRegion] using right

def fieldMemory (op : FieldOp) (s : Cpu) : Arm64.Memory :=
  let left := fieldRead s .rdi
  let right := fieldRead s .rsi
  match op with
  | .mul => byteView (pushedMemory s 6)
  | .add => writeLimbs (byteView s.mem) (s.regs.get .rcx) (addLimbs left right).1
  | .sub => writeLimbs (byteView s.mem) (s.regs.get .rcx) (subLimbs left right).1

end Crypto.P256.PointLoad.X86_64
