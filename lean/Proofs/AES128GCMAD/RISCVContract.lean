import Proofs.AES128GCMAD.RISCVSailPath
import Proofs.AES128GCMAE.RISCVEntry
import Proofs.AES128CTR.RISCV64Literals
import Proofs.HMACSHA256.EncodedByteList
import Reference.AES128GCMAD

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree ChunkCodePlacement RAMWindow)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress)
open Crypto.Reference (AES128Key GcmIv ByteList gcmAD)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperOutputCapacity)

set_option maxRecDepth 10000

def constantRegion (base : Addr) : Region := ⟨literalAddress base 0, 30⟩

def aesBase (base : Addr) : Addr := base - 0x340#64
def hashBase (base : Addr) : Addr := base + BitVec.ofNat 64 ghashOffset

def keyBuffer (s : CPU) : Region := ⟨s.reg 10#5, 16⟩
def ivBuffer (s : CPU) : Region := ⟨s.reg 11#5, 12⟩
def inputBuffer (s : CPU) (extent : Nat) : Region := ⟨s.reg 12#5, extent⟩
def aadBuffer (s : CPU) (extent : Nat) : Region := ⟨s.reg 13#5, extent⟩
def outputBuffer (s : CPU) (extent : Nat) : Region := ⟨s.reg 14#5, extent⟩
def callStack (s : CPU) : Region := stackRegion (s.reg 2#5) 1600

def wrapperRegion (base : Addr) : Region := ⟨base, byteLength instructions + 2⟩
def hashRegion (base : Addr) : Region := ⟨hashBase base, byteLength AES128GHASH.RV64.imageBytes + 2⟩
def cipherRegion (base : Addr) (r : CtrRoutine) : Region := ⟨r.address (aesBase base), byteLength r.bytes + 2⟩

def callScope (base : Addr) (s : CPU) (inputExtent aadExtent outputExtent : Nat) : BorrowScope where
  shared p := (keyBuffer s).Contains p ∨ (ivBuffer s).Contains p ∨ (inputBuffer s inputExtent).Contains p ∨
    (aadBuffer s aadExtent).Contains p ∨ (wrapperRegion base).Contains p ∨ (hashRegion base).Contains p ∨
    (constantRegion (aesBase base)).Contains p ∨ ∃ r, (cipherRegion base r).Contains p
  exclusive p := (callStack s).Contains p ∨ (outputBuffer s outputExtent).Contains p

structure Readable (m : Arm64.Memory) (r : Region) : Prop where
  valid : r.Valid
  bytes : ∀ p, r.Contains p → m.canRead p 1 = true

structure Writable (m : Arm64.Memory) (r : Region) : Prop extends Readable m r where
  writes : ∀ p, r.Contains p → m.canWrite p 1 = true

structure Invocation (base : Addr) where
  cpu : CPU
  machine : Machine
  inputExtent : Nat
  aadExtent : Nat
  outputExtent : Nat
  key : AES128Key
  iv : GcmIv
  sealed : ByteList
  associated : ByteList
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  board : ScalarBoard machine
  view : StateAgrees machine cpu
  wrapperCode : Code base cpu
  cipherCode : CtrCodeLoaded (aesBase base) cpu.mem
  hashCode : AES128GHASH.RV64.loaded (hashBase base) cpu
  constants : CtrLiteralsLoaded (aesBase base) cpu.mem
  wrapperPlacement : ChunkCodePlacement instructions base cpu.mem
  cipherPlacement : ∀ r : CtrRoutine, ChunkCodePlacement r.bytes (r.address (aesBase base)) cpu.mem
  hashPlacement : ChunkCodePlacement AES128GHASH.RV64.imageBytes (hashBase base) cpu.mem
  wrapperValid : (wrapperRegion base).Valid
  cipherValid : ∀ r : CtrRoutine, (cipherRegion base r).Valid
  hashValid : (hashRegion base).Valid
  ram : ∀ p, (callScope base cpu inputExtent aadExtent outputExtent).protected p → RAMWindow p 1
  inputLayout : sealed.WellFormed
  aadLayout : associated.WellFormed
  inputSize : sealed.size ≤ inputExtent
  aadSize : associated.size ≤ aadExtent
  inputEncoding : EncodedByteList cpu.mem (inputBuffer cpu inputExtent).base sealed
  aadEncoding : EncodedByteList cpu.mem (aadBuffer cpu aadExtent).base associated
  keyEncoding : ∀ i : Fin 16, cpu.mem.read8 ((keyBuffer cpu).base + BitVec.ofNat 64 i.val) = key[i].toBitVec
  ivEncoding : ∀ i : Fin 12, cpu.mem.read8 ((ivBuffer cpu).base + BitVec.ofNat 64 i.val) = iv[i].toBitVec
  keyAccess : Readable cpu.mem (keyBuffer cpu)
  ivAccess : Readable cpu.mem (ivBuffer cpu)
  inputAccess : Readable cpu.mem (inputBuffer cpu inputExtent)
  aadAccess : Readable cpu.mem (aadBuffer cpu aadExtent)
  outputAccess : Writable cpu.mem (outputBuffer cpu outputExtent)
  stackAccess : Writable cpu.mem (callStack cpu)
  constantAligned : (constantRegion (aesBase base)).base.toNat % 8 = 2
  constantAccess : Readable cpu.mem (constantRegion (aesBase base))
  keyAligned : (cpu.reg 10#5).toNat % 8 = 0
  ivAligned : (cpu.reg 11#5).toNat % 8 = 0
  inputAligned : (cpu.reg 12#5).toNat % 8 = 0
  aadAligned : (cpu.reg 13#5).toNat % 8 = 0
  outputAligned : (cpu.reg 14#5).toNat % 8 = 0
  headers : 8 ≤ outputExtent
  capacity : (wrapperOutputCapacity cpu).toNat ≤ outputExtent
  stackAvailable : 1600 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackOutput : (callStack cpu).Disjoint (outputBuffer cpu outputExtent)
  separate : ∀ p, (callScope base cpu inputExtent aadExtent outputExtent).exclusive p →
    ¬(callScope base cpu inputExtent aadExtent outputExtent).shared p
  permissions : ScopedPermissions (callScope base cpu inputExtent aadExtent outputExtent) cpu.mem

def Invocation.scope {base : Addr} (call : Invocation base) :=
  callScope base call.cpu call.inputExtent call.aadExtent call.outputExtent

def Invocation.reference {base : Addr} (call : Invocation base) :=
  gcmAD call.key call.iv call.sealed call.associated (wrapperOutputCapacity call.cpu).toNat

def Invocation.written {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8
    (if call.reference.1 = 0 then 16 + (call.sealed.bytes.size - 16) else 0)

structure Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule call.scope.protected
  event : Nat → Machine × CPU → AccessEvent
  allowed : ∀ tick state, EnvironmentAccess call.scope (event tick state)

structure SamePublic {base : Addr} (a b : Invocation base) : Prop where
  registers : ∀ r ∈ ([1#5, 2#5, 10#5, 11#5, 12#5, 13#5, 14#5] : List Reg), a.cpu.reg r = b.cpu.reg r
  capacity : wrapperOutputCapacity a.cpu = wrapperOutputCapacity b.cpu
  inputCount : a.sealed.bytes.size = b.sealed.bytes.size
  inputOffset : a.sealed.offset = b.sealed.offset
  aadCount : a.associated.bytes.size = b.associated.bytes.size
  aadOffset : a.associated.offset = b.associated.offset
  tagOutcome : a.reference.1 = 0 ↔ b.reference.1 = 0

structure Result {base : Addr} (call : Invocation base) (out : CPU) (final : Machine) : Prop where
  returned : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  view : StateAgrees final out
  system : SystemRegistersAgree call.machine final
  status : out.reg 10#5 = BitVec.ofNat 64 call.reference.1
  output : ∀ value : ByteList, call.reference.2 = some value →
    value.WellFormed ∧ value.size ≤ call.outputExtent ∧ EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base value
  frame : ∀ p, call.scope.protected p → ¬(callStack call.cpu).Contains p → ¬call.written.Contains p →
    out.mem.cells p = call.cpu.mem.cells p

end Crypto.AES128GCMAD.RISCV64
