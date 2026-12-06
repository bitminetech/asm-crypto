import Proofs.AES128GCMAE.X86Fragments
import Proofs.AES128CTR.X86Literals
import Proofs.HMACSHA256.EncodedByteList
import Reference.AES128GCMAE

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice stackRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (byteView platformState savedReg)
open Crypto.AES128CTR.X86_64 (CtrLiteralsLoaded CtrLiteralsAuthority canonicalSpan literalRegion literalsOffset literals)
open Crypto.Reference (AES128Key GcmIv ByteList gcmAE gcmRequired)

def keyBuffer (s : Cpu) : Region := ⟨s.regs.get .rdi, 16⟩
def ivBuffer (s : Cpu) : Region := ⟨s.regs.get .rsi, 12⟩
def inputBuffer (s : Cpu) (extent : Nat) : Region := ⟨s.regs.get .rdx, extent⟩
def aadBuffer (s : Cpu) (extent : Nat) : Region := ⟨s.regs.get .rcx, extent⟩
def outputBuffer (s : Cpu) (extent : Nat) : Region := ⟨s.regs.get .r8, extent⟩
def callStack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 1536
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def imageRegion (base : Val) (image : Image) : Region := ⟨image.address base, byteLength image.bytes⟩

def callScope (base : Val) (s : Cpu) (inputExtent aadExtent outputExtent : Nat) : BorrowScope where
  shared p := (keyBuffer s).Contains p ∨ (ivBuffer s).Contains p ∨ (inputBuffer s inputExtent).Contains p ∨
    (aadBuffer s aadExtent).Contains p ∨ (returnSlot s).Contains p ∨ (literalRegion (aesBase base)).Contains p ∨
    ∃ image, (imageRegion base image).Contains p
  exclusive p := (callStack s).Contains p ∨ (outputBuffer s outputExtent).Contains p

structure ReadRegion (a : Authority) (r : Region) : Prop where
  valid : r.Valid
  read : ∀ p, r.Contains p → Readable a p

structure WriteRegion (a : Authority) (r : Region) : Prop extends ReadRegion a r where
  write : ∀ p, r.Contains p → Writable a p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  inputExtent : Nat
  aadExtent : Nat
  outputExtent : Nat
  key : AES128Key
  iv : GcmIv
  plaintext : ByteList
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
  inputLayout : plaintext.WellFormed
  aadLayout : associated.WellFormed
  inputSize : plaintext.size ≤ inputExtent
  aadSize : associated.size ≤ aadExtent
  inputEncoding : EncodedByteList (byteView cpu.mem) (inputBuffer cpu inputExtent).base plaintext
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
  gcmAE call.key call.iv call.plaintext call.associated (wrapperOutputCapacity call.cpu).toNat

def Invocation.written {base : Val} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8
    (if (wrapperOutputCapacity call.cpu).toNat < gcmRequired call.plaintext then 0 else 32 + call.plaintext.bytes.size)

structure SamePublic {base : Val} (a b : Invocation base) : Prop where
  registers : ∀ r ∈ ([GPR.rdi, .rsi, .rdx, .rcx, .r8, .rsp] : List GPR), a.cpu.regs.get r = b.cpu.regs.get r
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  capacity : wrapperOutputCapacity a.cpu = wrapperOutputCapacity b.cpu
  inputCount : a.plaintext.bytes.size = b.plaintext.bytes.size
  inputOffset : a.plaintext.offset = b.plaintext.offset
  aadCount : a.associated.bytes.size = b.associated.bytes.size
  aadOffset : a.associated.offset = b.associated.offset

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

end Crypto.AES128GCMAE.X86_64
