import Proofs.AES128CTR.ARM64RegionsConformance
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference (AES128Key ByteList aes128Ctr aes128CtrRequired)
open EthLib.Cryptography.Aes (Block)

def wrapperScope (base : BitVec 64) (s : Arm64.State) (inputExtent outputExtent : Nat) : BorrowScope where
  shared p :=
    (wrapperKeyRegion s).Contains p ∨ (wrapperCounterRegion s).Contains p ∨ (wrapperInputRegion s inputExtent).Contains p ∨
      (∃ r : CtrRoutine, (⟨r.address base, 4 * r.bytes.length⟩ : Region).Contains p) ∨
      (⟨literalAddress base, literals.size⟩ : Region).Contains p
  exclusive p := (wrapperStackRegion s).Contains p ∨ (wrapperOutputRegion s outputExtent).Contains p

structure WrapperInvocation (base : BitVec 64) where
  cpu : Arm64.State
  key : AES128Key
  counter : Block
  input : ByteList
  inputExtent : Nat
  outputExtent : Nat
  regions : WrapperSuccessRegions cpu inputExtent outputExtent
  outputHeader : 8 ≤ outputExtent
  inputLayout : input.WellFormed
  inputSize : input.size ≤ inputExtent
  inputEncoding : EncodedByteList cpu.mem (cpu.readReg64 .x2) input
  keyEncoding : ∀ i : Fin 16, cpu.mem.read8 (cpu.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec
  counterEncoding : ∀ i : Fin 16, cpu.mem.read8 (cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = counter[i].toBitVec
  pc : cpu.pc = CtrRoutine.wrapper.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedPermissions (wrapperScope base cpu inputExtent outputExtent) cpu.mem

def WrapperInvocation.scope {base : BitVec 64} (call : WrapperInvocation base) :=
  wrapperScope base call.cpu call.inputExtent call.outputExtent

def WrapperInvocation.Environment {base : BitVec 64} (call : WrapperInvocation base) :=
  BorrowEnvironment call.scope (fun _ => True)

def WrapperInvocation.capacity {base : BitVec 64} (call : WrapperInvocation base) := (outputCapacity call.cpu).toNat

def WrapperInvocation.reference {base : BitVec 64} (call : WrapperInvocation base) :=
  aes128Ctr call.key call.counter call.input call.capacity

def WrapperInvocation.bound {base : BitVec 64} (call : WrapperInvocation base) :=
  wrapperSuccessBudget call.input.bytes.size

def WrapperInvocation.written {base : BitVec 64} (call : WrapperInvocation base) : Region :=
  ⟨call.cpu.readReg64 .x3 + 8#64, if call.capacity < aes128CtrRequired call.input then 0 else 16 + call.input.bytes.size⟩

structure WrapperResult {base : BitVec 64} (call : WrapperInvocation base) (out : Arm64.State) : Prop where
  abi : NativeReturn call.cpu out
  status : out.readReg64 .x0 = BitVec.ofNat 64 call.reference.1
  output : ∀ value : ByteList, call.reference.2 = some value →
    value.WellFormed ∧ value.size ≤ call.outputExtent ∧ EncodedByteList out.mem (call.cpu.readReg64 .x3) value
  frame : ∀ p, call.scope.protected p → ¬(wrapperStackRegion call.cpu).Contains p → ¬call.written.Contains p →
    out.mem.cells p = call.cpu.mem.cells p

end Crypto.AES128CTR.ARM64
