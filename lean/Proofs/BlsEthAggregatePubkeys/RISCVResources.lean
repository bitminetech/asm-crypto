import Proofs.BlsEthAggregatePubkeys.RISCVLaunch
import Proofs.BlsEthAggregatePubkeys.RISCVRestoreTrace
import Proofs.BlsEthAggregatePubkeys.Agreement
import Proofs.BlsAggregateKeys.RISCVEqual
import Proofs.BlsSkToPk.RISCVCompressShift
import Proofs.BlsSkToPk.RISCVChildRun

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsG1Compress.RISCV64 (SkData codeMember constantsMember)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.BlsEthAggregatePubkeys.Image
open Crypto.Keccak256 (byteLength CodeLoaded)

set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

def header (s : CPU) := BlsAggregateKeys.Header.read s.mem (s.reg 10#5)
def list (s : CPU) := (header s).keys s.mem
def wrapperArea (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩

def childRegisters (s : CPU) (rsp link : Addr) :=
  (((s.put 2#5 rsp).put 11#5 rsp).put 1#5 link).regs

def childAt (s : CPU) : CPU :=
  ⟨aggregateBase s.pc,childRegisters s (layoutAt s).low (Child.aggregate.link s.pc),s.mem⟩

theorem child_registers (s : CPU) (i : Crypto.RISCV64.Reg) :
    (childAt s).reg i =
      (((s.put 2#5 (layoutAt s).low).put 11#5 (layoutAt s).low).put 1#5 (Child.aggregate.link s.pc)).reg i := by
  simp only [CPU.reg,childAt,childRegisters]

def compressStatic (s : CPU) (p : Addr) := codeMember (compressBase s.pc) s p ∨
    constantsMember (compressBase s.pc) s p

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := ((wrapperArea base).Contains p ∨ compressStatic s p) ∨
    (BlsAggregateKeys.RISCV64.sc (childAt s)).shared p ∨ (header s).region.Contains p
  exclusive p := (layoutAt s).area.Contains p ∨ (output s).Contains p

structure Resources (base : Addr) (s : CPU) : Prop where
  good : (layoutAt s).Good
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  pc : s.pc = base
  inputValid : (header s).Valid
  out : Window (output s)
  noAlias : (output s).Disjoint (layoutAt s).area
  loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem
  readStack : ∀ p, (layoutAt s).area.Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (layoutAt s).area.Contains p → s.mem.canWrite p 1 = true
  readOutput : ∀ p, (output s).Contains p → s.mem.canRead p 1 = true
  writeOutput : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  wrapper : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base riscvInstructions
  wrapperSuffix : ∀ j (inside : j < riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + j))) = riscvFetchSuffix[j]
  placement : ChunkCodePlacement riscvInstructions base s.mem
  aligned : base.toNat % 8 = 0
  aggregate : BlsAggregateKeys.RISCV64.Resources (childAt s).pc (childAt s)
  addition : BlsAggregateKeys.RISCV64.AdditionImage (childAt s)
  compression : SkData (compressBase s.pc) s
  stackRAM : RAMWindow (compressStack s).base 1600
  resultRAM : RAMWindow (layoutAt s).low 144
  separated : ∀ p, (scopeAt base s).exclusive p → (scopeAt base s).shared p → False
  ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1
  link : (s.reg 1#5).toNat % 2 = 0

end Crypto.BlsEthAggregatePubkeys.RISCV64
