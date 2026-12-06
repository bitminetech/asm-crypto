import Proofs.AES128GCMAE.ARMImages
import Proofs.AES128CTR.ARM64WrapperContract
import Reference.AES128GCMAE

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (CtrRoutine NativeReturn literalAddress)
open Crypto.Reference (AES128Key GcmIv ByteList gcmAE gcmRequired)

abbrev Addr := BitVec 64

def keyBuffer (s : State) : Region := ⟨s.readReg64 .x0, 16⟩
def ivBuffer (s : State) : Region := ⟨s.readReg64 .x1, 12⟩
def inputBuffer (s : State) (extent : Nat) : Region := ⟨s.readReg64 .x2, extent⟩
def aadBuffer (s : State) (extent : Nat) : Region := ⟨s.readReg64 .x3, extent⟩
def outputBuffer (s : State) (extent : Nat) : Region := ⟨s.readReg64 .x4, extent⟩
def callStack (s : State) : Region := stackRegion s.sp 1536

def executable (base : Addr) (p : Addr) : Prop :=
  (⟨base, 4 * instructions.length⟩ : Region).Contains p ∨
    (∃ r : CtrRoutine, (⟨r.address (aesBase base), 4 * r.bytes.length⟩ : Region).Contains p) ∨
    (⟨literalAddress (aesBase base), Crypto.AES128CTR.ARM64.literals.size⟩ : Region).Contains p ∨
    (⟨hashBase base, 212⟩ : Region).Contains p

def scope (base : Addr) (s : State) (inputExtent aadExtent outputExtent : Nat) : BorrowScope where
  shared p := (keyBuffer s).Contains p ∨ (ivBuffer s).Contains p ∨
    (inputBuffer s inputExtent).Contains p ∨ (aadBuffer s aadExtent).Contains p ∨ executable base p
  exclusive p := (callStack s).Contains p ∨ (outputBuffer s outputExtent).Contains p

structure Readable (m : Arm64.Memory) (r : Region) : Prop where
  valid : r.Valid
  bytes : ∀ p, r.Contains p → m.canRead p 1 = true

structure Writable (m : Arm64.Memory) (r : Region) : Prop extends Readable m r where
  writes : ∀ p, r.Contains p → m.canWrite p 1 = true

structure Invocation (base : Addr) where
  cpu : State
  inputExtent : Nat
  aadExtent : Nat
  outputExtent : Nat
  key : AES128Key
  iv : GcmIv
  plaintext : ByteList
  associated : ByteList
  pc : cpu.pc = base
  live : cpu.status = .Running
  images : CodeLoaded base cpu.mem
  inputLayout : plaintext.WellFormed
  aadLayout : associated.WellFormed
  inputSize : plaintext.size ≤ inputExtent
  aadSize : associated.size ≤ aadExtent
  inputEncoding : EncodedByteList cpu.mem (inputBuffer cpu inputExtent).base plaintext
  aadEncoding : EncodedByteList cpu.mem (aadBuffer cpu aadExtent).base associated
  keyEncoding : ∀ i : Fin 16, cpu.mem.read8 ((keyBuffer cpu).base + BitVec.ofNat 64 i.val) = key[i].toBitVec
  ivEncoding : ∀ i : Fin 12, cpu.mem.read8 ((ivBuffer cpu).base + BitVec.ofNat 64 i.val) = iv[i].toBitVec
  keyAccess : Readable cpu.mem (keyBuffer cpu)
  ivAccess : Readable cpu.mem (ivBuffer cpu)
  inputAccess : Readable cpu.mem (inputBuffer cpu inputExtent)
  aadAccess : Readable cpu.mem (aadBuffer cpu aadExtent)
  outputAccess : Writable cpu.mem (outputBuffer cpu outputExtent)
  stackAccess : Writable cpu.mem (callStack cpu)
  headers : 8 ≤ outputExtent
  capacity : (entryCapacity cpu).toNat ≤ outputExtent
  stackAvailable : 1536 ≤ cpu.sp.toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackOutput : (callStack cpu).Disjoint (outputBuffer cpu outputExtent)
  separate : ∀ p, (scope base cpu inputExtent aadExtent outputExtent).exclusive p →
    ¬(scope base cpu inputExtent aadExtent outputExtent).shared p
  permissions : ScopedPermissions (scope base cpu inputExtent aadExtent outputExtent) cpu.mem

def Invocation.scope {base : Addr} (call : Invocation base) :=
  ARM64.scope base call.cpu call.inputExtent call.aadExtent call.outputExtent

def Invocation.reference {base : Addr} (call : Invocation base) :=
  gcmAE call.key call.iv call.plaintext call.associated (entryCapacity call.cpu).toNat

def Invocation.written {base : Addr} (call : Invocation base) : Region :=
  ⟨(outputBuffer call.cpu call.outputExtent).base + 8#64,
    if (entryCapacity call.cpu).toNat < gcmRequired call.plaintext then 0 else 32 + call.plaintext.bytes.size⟩

structure SamePublic {base : Addr} (a b : Invocation base) : Prop where
  registers : ∀ r ∈ ([Reg.x0, .x1, .x2, .x3, .x4, .lr] : List Reg), a.cpu.readReg64 r = b.cpu.readReg64 r
  stack : a.cpu.sp = b.cpu.sp
  capacity : entryCapacity a.cpu = entryCapacity b.cpu
  inputCount : a.plaintext.bytes.size = b.plaintext.bytes.size
  inputOffset : a.plaintext.offset = b.plaintext.offset
  aadCount : a.associated.bytes.size = b.associated.bytes.size
  aadOffset : a.associated.offset = b.associated.offset

structure Result {base : Addr} (call : Invocation base) (out : State) : Prop where
  abi : NativeReturn call.cpu out
  status : out.readReg64 .x0 = BitVec.ofNat 64 call.reference.1
  output : ∀ value, call.reference.2 = some value → value.WellFormed ∧ value.size ≤ call.outputExtent ∧
    EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base value
  frame : ∀ p, call.scope.protected p → ¬(callStack call.cpu).Contains p → ¬call.written.Contains p →
    out.mem.cells p = call.cpu.mem.cells p

end Crypto.AES128GCMAE.ARM64
