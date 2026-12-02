import Proofs.AES128CTR.X86WrapperGeometry
import Proofs.AES128CTR.X86Schedule
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (AES128Key ByteList aes128Ctr aes128CtrRequired)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView savedReg)
open Crypto.ChaCha20 (atByte)

def wrapperScope (base : Val) (s : Cpu) (m n : Nat) : BorrowScope where
  shared p := (expandKeyRegion s).Contains p ∨ (ctrCounterRegion s).Contains p ∨ (wrapperInputRegion s m).Contains p ∨
    codeBytes base p ∨ (literalRegion base).Contains p
  exclusive p := (wrapperAllocation s).Contains p ∨ (wrapperOutputRegion s n).Contains p

structure WrapperInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  key : AES128Key
  input : ByteList
  inputExtent : Nat
  outputExtent : Nat
  regions : WrapperCallRegions base authority cpu inputExtent outputExtent
  inputLayout : input.WellFormed
  inputSize : input.size ≤ inputExtent
  inputEncoding : EncodedByteList (byteView cpu.mem) (cpu.regs.get .rdx) input
  keyEncoding : ∀ i : Fin 16, cpu.mem.read (atByte (cpu.regs.get .rdi) i.val) = key[i].toBitVec
  pc : cpu.rip = wrapperPC base 0
  live : cpu.ms = none
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeRights : CtrCodeAuthority base authority
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedAuthority (wrapperScope base cpu inputExtent outputExtent) authority

def WrapperInvocation.scope {base : Val} (call : WrapperInvocation base) :=
  wrapperScope base call.cpu call.inputExtent call.outputExtent

def WrapperInvocation.Environment {base : Val} (call : WrapperInvocation base) :=
  Crypto.X86_64.Environment call.scope

def WrapperInvocation.capacity {base : Val} (call : WrapperInvocation base) := (wrapperOutputCapacity call.cpu).toNat

def WrapperInvocation.counter {base : Val} (call : WrapperInvocation base) : EthLib.Cryptography.Aes.Block :=
  Vector.ofFn (fun i : Fin 16 => UInt8.ofBitVec (call.cpu.mem.read (atByte (call.cpu.regs.get .rsi) i.val)))

def WrapperInvocation.reference {base : Val} (call : WrapperInvocation base) :=
  aes128Ctr call.key call.counter call.input call.capacity

def WrapperInvocation.bound {base : Val} (call : WrapperInvocation base) :=
  40 + expandBudget + (26 + (229 + encrypt4Budget) * ((call.input.bytes.size + 63) / 64))

def WrapperInvocation.written {base : Val} (call : WrapperInvocation base) : Region :=
  ⟨wrapperHeaderBase call.cpu, if call.capacity < aes128CtrRequired call.input then 0 else 16 + call.input.bytes.size⟩

structure WrapperResult {base : Val} (call : WrapperInvocation base) (out : Cpu) : Prop where
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  status : out.regs.get .rax = BitVec.ofNat 64 call.reference.1
  output : ∀ value : ByteList, call.reference.2 = some value →
    value.WellFormed ∧ value.size ≤ call.outputExtent ∧ EncodedByteList (byteView out.mem) (call.cpu.regs.get .rcx) value
  frame : ∀ p, call.scope.protected p → ¬(wrapperAllocation call.cpu).Contains p → ¬call.written.Contains p →
    out.mem.read p = call.cpu.mem.read p

end Crypto.AES128CTR.X86_64
