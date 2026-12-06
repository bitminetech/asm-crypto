import Proofs.AES128GCMAD.X86Fragments
import Proofs.AES128GCMAE.X86Contract
import Proofs.AES128CTR.X86Literals
import Proofs.HMACSHA256.EncodedByteList
import Reference.AES128GCMAD

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice stackRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (byteView platformState savedReg)
open Crypto.AES128CTR.X86_64 (CtrLiteralsLoaded CtrLiteralsAuthority canonicalSpan literalRegion literalsOffset literals)
open Crypto.Reference (AES128Key GcmIv ByteList gcmAD)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperOutputCapacity keyBuffer ivBuffer inputBuffer aadBuffer outputBuffer
  callStack returnSlot ReadRegion WriteRegion)

def imageRegion (base : Val) (image : Image) : Region := ⟨image.address base, byteLength image.bytes⟩

def callScope (base : Val) (s : Cpu) (inputExtent aadExtent outputExtent : Nat) : BorrowScope where
  shared p := (keyBuffer s).Contains p ∨ (ivBuffer s).Contains p ∨ (inputBuffer s inputExtent).Contains p ∨
    (aadBuffer s aadExtent).Contains p ∨ (returnSlot s).Contains p ∨ (literalRegion (aesBase base)).Contains p ∨
    ∃ image, (imageRegion base image).Contains p
  exclusive p := (callStack s).Contains p ∨ (outputBuffer s outputExtent).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  inputExtent : Nat
  aadExtent : Nat
  outputExtent : Nat
  key : AES128Key
  iv : GcmIv
  sealed : ByteList
  associated : ByteList
  pc : cpu.rip = wrapperPC base 0
  live : cpu.ms = none
  direction : cpu.flags.df = false
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  images : ImagesLoaded base cpu
  imagesAllowed : ImagesAllowed base authority
  imageValid : ∀ image, (imageRegion base image).Valid
  aesSpan : canonicalSpan (aesBase base) (literalsOffset + literals.size)
  literalsLoaded : CtrLiteralsLoaded (aesBase base) cpu.mem
  literalsAllowed : CtrLiteralsAuthority (aesBase base) authority
  inputLayout : sealed.WellFormed
  aadLayout : associated.WellFormed
  inputSize : sealed.size ≤ inputExtent
  aadSize : associated.size ≤ aadExtent
  inputEncoding : EncodedByteList (byteView cpu.mem) (inputBuffer cpu inputExtent).base sealed
  aadEncoding : EncodedByteList (byteView cpu.mem) (aadBuffer cpu aadExtent).base associated
  keyEncoding : ∀ i : Fin 16, cpu.mem.read ((keyBuffer cpu).base + BitVec.ofNat 64 i.val) = key[i].toBitVec
  ivEncoding : ∀ i : Fin 12, cpu.mem.read ((ivBuffer cpu).base + BitVec.ofNat 64 i.val) = iv[i].toBitVec
  keyAccess : ReadRegion authority (keyBuffer cpu)
  ivAccess : ReadRegion authority (ivBuffer cpu)
  inputAccess : ReadRegion authority (inputBuffer cpu inputExtent)
  aadAccess : ReadRegion authority (aadBuffer cpu aadExtent)
  returnAccess : ReadRegion authority (returnSlot cpu)
  outputAccess : WriteRegion authority (outputBuffer cpu outputExtent)
  stackAccess : WriteRegion authority (callStack cpu)
  headers : 8 ≤ outputExtent
  capacity : (wrapperOutputCapacity cpu).toNat ≤ outputExtent
  stackAvailable : 1536 ≤ (cpu.regs.get .rsp).toNat
  stackOutput : (callStack cpu).Disjoint (outputBuffer cpu outputExtent)
  separate : ∀ p, (callScope base cpu inputExtent aadExtent outputExtent).exclusive p →
    ¬(callScope base cpu inputExtent aadExtent outputExtent).shared p
  permissions : ScopedAuthority (callScope base cpu inputExtent aadExtent outputExtent) authority
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8

def Invocation.scope {base : Val} (call : Invocation base) :=
  callScope base call.cpu call.inputExtent call.aadExtent call.outputExtent

def Invocation.reference {base : Val} (call : Invocation base) :=
  gcmAD call.key call.iv call.sealed call.associated (wrapperOutputCapacity call.cpu).toNat

def Invocation.written {base : Val} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8
    (if call.reference.1 = 0 then 16 + (call.sealed.bytes.size - 16) else 0)

structure SamePublic {base : Val} (a b : Invocation base) : Prop where
  registers : ∀ r ∈ ([GPR.rdi, .rsi, .rdx, .rcx, .r8, .rsp] : List GPR), a.cpu.regs.get r = b.cpu.regs.get r
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  capacity : wrapperOutputCapacity a.cpu = wrapperOutputCapacity b.cpu
  inputCount : a.sealed.bytes.size = b.sealed.bytes.size
  inputOffset : a.sealed.offset = b.sealed.offset
  aadCount : a.associated.bytes.size = b.associated.bytes.size
  aadOffset : a.associated.offset = b.associated.offset
  tagOutcome : a.reference.1 = 0 ↔ b.reference.1 = 0

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  status : out.regs.get .rax = BitVec.ofNat 64 call.reference.1
  output : ∀ value, call.reference.2 = some value → value.WellFormed ∧ value.size ≤ call.outputExtent ∧
    EncodedByteList (byteView out.mem) (outputBuffer call.cpu call.outputExtent).base value
  frame : ∀ p, call.scope.protected p → ¬(callStack call.cpu).Contains p → ¬call.written.Contains p →
    out.mem.read p = call.cpu.mem.read p

end Crypto.AES128GCMAD.X86_64
