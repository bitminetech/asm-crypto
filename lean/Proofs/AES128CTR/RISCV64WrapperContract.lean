import Proofs.AES128CTR.RISCV64WrapperGeometry
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.HMACSHA256.EncodedByteList
import Proofs.AES128CTR.RISCV64SailLinked

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.Reference (AES128Key ByteList aes128Ctr aes128CtrRequired)
open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.ChaCha20 (atByte)

def wrapperScope (base : BitVec 64) (s : CPU) (m n : Nat) : BorrowScope where
  shared p := (expandInputRegion s).Contains p ∨ (ctrCounterRegion s).Contains p ∨ (wrapperInputRegion s m).Contains p ∨
    codeBytes base p ∨ (constantRegion base).Contains p
  exclusive p := (wrapperAllocation s).Contains p ∨ (wrapperOutputRegion s n).Contains p

structure WrapperInvocation (base : BitVec 64) where
  cpu : CPU
  key : AES128Key
  input : ByteList
  inputExtent : Nat
  outputExtent : Nat
  regions : WrapperCallRegions base cpu inputExtent outputExtent
  inputLayout : input.WellFormed
  inputSize : input.size ≤ inputExtent
  inputEncoding : EncodedByteList cpu.mem (cpu.reg 12#5) input
  keyEncoding : ∀ i : Fin 16, cpu.mem.read8 (atByte (cpu.reg 10#5) i.val) = key[i].toBitVec
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedPermissions (wrapperScope base cpu inputExtent outputExtent) cpu.mem
  platform : CtrBoard base cpu (wrapperScope base cpu inputExtent outputExtent)

def WrapperInvocation.scope {base : BitVec 64} (call : WrapperInvocation base) :=
  wrapperScope base call.cpu call.inputExtent call.outputExtent

def WrapperInvocation.Environment {base : BitVec 64} (call : WrapperInvocation base) := CtrEnvironment call.scope

def WrapperInvocation.capacity {base : BitVec 64} (call : WrapperInvocation base) := (wrapperOutputCapacity call.cpu).toNat

def WrapperInvocation.counter {base : BitVec 64} (call : WrapperInvocation base) : EthLib.Cryptography.Aes.Block :=
  Vector.ofFn (fun i : Fin 16 => UInt8.ofBitVec (call.cpu.mem.read8 (atByte (call.cpu.reg 11#5) i.val)))

def WrapperInvocation.reference {base : BitVec 64} (call : WrapperInvocation base) :=
  aes128Ctr call.key call.counter call.input call.capacity

def WrapperInvocation.bound {base : BitVec 64} (call : WrapperInvocation base) :=
  55 + expandBudget + (79 + (344 + encrypt4Budget) * ((call.input.bytes.size + 63) / 64))

def WrapperInvocation.written {base : BitVec 64} (call : WrapperInvocation base) : Region :=
  ⟨wrapperHeaderBase call.cpu, if call.capacity < aes128CtrRequired call.input then 0 else 16 + call.input.bytes.size⟩

structure WrapperResult {base : BitVec 64} (call : WrapperInvocation base) (out : CPU) : Prop where
  returns : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Crypto.RISCV64.Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  status : out.reg 10#5 = BitVec.ofNat 64 call.reference.1
  output : ∀ value : ByteList, call.reference.2 = some value →
    value.WellFormed ∧ value.size ≤ call.outputExtent ∧ EncodedByteList out.mem (call.cpu.reg 13#5) value
  frame : ∀ p, call.scope.protected p → ¬(wrapperAllocation call.cpu).Contains p → ¬call.written.Contains p →
    out.mem.cells p = call.cpu.mem.cells p

end Crypto.AES128CTR.RISCV64
