import Proofs.AES128GCMAD.ARMGuardReplay
import Proofs.AES128GCMAE.ARMContract

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded NativeReturn literalAddress)
open Crypto.AES128GCMAE.ARM64 (Addr Readable Writable keyBuffer ivBuffer inputBuffer aadBuffer outputBuffer
  callStack entryCapacity entryCount)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.Reference (AES128Key GcmIv ByteList gcmAD)

def aesBase (base : Addr) : Addr := base - 0x240#64
def hashBase (base : Addr) : Addr := base + BitVec.ofNat 64 ghashOffset

structure CodeLoaded (base : Addr) (memory : Arm64.Memory) : Prop where
  wrapper : ((routineImage instructions) base).CodeLoaded memory
  aes : CtrCodeLoaded (aesBase base) memory
  literals : CtrLiteralsLoaded (aesBase base) memory
  hash : (AES128GHASH.ARM64.image (hashBase base)).CodeLoaded memory

theorem linked_addresses (base : Addr) :
    CtrRoutine.expand.address (aesBase base) = base + BitVec.ofNat 64 expandOffset ∧
    CtrRoutine.encrypt.address (aesBase base) = base + BitVec.ofNat 64 encryptOffset ∧
    CtrRoutine.xor.address (aesBase base) = base + BitVec.ofNat 64 ctrOffset := by
  change base - 0x240#64 + 0x3f0#64 = base + 0x1b0#64 ∧
    base - 0x240#64 + 0x5f0#64 = base + 0x3b0#64 ∧
    base - 0x240#64 + 0x4f0#64 = base + 0x2b0#64
  bv_omega

def executable (base : Addr) (p : Addr) : Prop :=
  (⟨base, 4 * instructions.length⟩ : Region).Contains p ∨
    (∃ r : CtrRoutine, (⟨r.address (aesBase base), 4 * r.bytes.length⟩ : Region).Contains p) ∨
    (⟨literalAddress (aesBase base), Crypto.AES128CTR.ARM64.literals.size⟩ : Region).Contains p ∨
    (⟨hashBase base, 212⟩ : Region).Contains p

def scope (base : Addr) (s : State) (sealedExtent aadExtent outputExtent : Nat) : BorrowScope where
  shared p := (keyBuffer s).Contains p ∨ (ivBuffer s).Contains p ∨
    (inputBuffer s sealedExtent).Contains p ∨ (aadBuffer s aadExtent).Contains p ∨ executable base p
  exclusive p := (callStack s).Contains p ∨ (outputBuffer s outputExtent).Contains p

structure Invocation (base : Addr) where
  cpu : State
  sealedExtent : Nat
  aadExtent : Nat
  outputExtent : Nat
  key : AES128Key
  iv : GcmIv
  sealed : ByteList
  associated : ByteList
  pc : cpu.pc = base
  live : cpu.status = .Running
  images : CodeLoaded base cpu.mem
  sealedLayout : sealed.WellFormed
  aadLayout : associated.WellFormed
  sealedSize : sealed.size ≤ sealedExtent
  aadSize : associated.size ≤ aadExtent
  sealedEncoding : EncodedByteList cpu.mem (inputBuffer cpu sealedExtent).base sealed
  aadEncoding : EncodedByteList cpu.mem (aadBuffer cpu aadExtent).base associated
  keyEncoding : ∀ i : Fin 16, cpu.mem.read8 ((keyBuffer cpu).base + BitVec.ofNat 64 i.val) = key[i].toBitVec
  ivEncoding : ∀ i : Fin 12, cpu.mem.read8 ((ivBuffer cpu).base + BitVec.ofNat 64 i.val) = iv[i].toBitVec
  keyAccess : Readable cpu.mem (keyBuffer cpu)
  ivAccess : Readable cpu.mem (ivBuffer cpu)
  sealedAccess : Readable cpu.mem (inputBuffer cpu sealedExtent)
  aadAccess : Readable cpu.mem (aadBuffer cpu aadExtent)
  outputAccess : Writable cpu.mem (outputBuffer cpu outputExtent)
  stackAccess : Writable cpu.mem (callStack cpu)
  headers : 8 ≤ outputExtent
  capacity : (entryCapacity cpu).toNat = outputExtent
  stackAvailable : 1536 ≤ cpu.sp.toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackOutput : (callStack cpu).Disjoint (outputBuffer cpu outputExtent)
  separate : ∀ p, (scope base cpu sealedExtent aadExtent outputExtent).exclusive p →
    ¬(scope base cpu sealedExtent aadExtent outputExtent).shared p
  permissions : ScopedPermissions (scope base cpu sealedExtent aadExtent outputExtent) cpu.mem

def Invocation.scope {base : Addr} (call : Invocation base) :=
  ARM64.scope base call.cpu call.sealedExtent call.aadExtent call.outputExtent

def Invocation.reference {base : Addr} (call : Invocation base) :=
  gcmAD call.key call.iv call.sealed call.associated (entryCapacity call.cpu).toNat

def Invocation.written {base : Addr} (call : Invocation base) : Region :=
  ⟨(outputBuffer call.cpu call.outputExtent).base + 8#64,
    if call.reference.1 = 0 then 16 + (call.sealed.bytes.size - 16) else 0⟩

structure SamePublic {base : Addr} (a b : Invocation base) : Prop where
  registers : ∀ r ∈ ([Reg.x0, .x1, .x2, .x3, .x4, .lr] : List Reg), a.cpu.readReg64 r = b.cpu.readReg64 r
  stack : a.cpu.sp = b.cpu.sp
  capacity : entryCapacity a.cpu = entryCapacity b.cpu
  sealedCount : a.sealed.bytes.size = b.sealed.bytes.size
  sealedOffset : a.sealed.offset = b.sealed.offset
  aadCount : a.associated.bytes.size = b.associated.bytes.size
  aadOffset : a.associated.offset = b.associated.offset
  tagOutcome : a.reference.1 = 0 ↔ b.reference.1 = 0

structure Result {base : Addr} (call : Invocation base) (out : State) : Prop where
  abi : NativeReturn call.cpu out
  status : out.readReg64 .x0 = BitVec.ofNat 64 call.reference.1
  output : ∀ value, call.reference.2 = some value → value.WellFormed ∧ value.size ≤ call.outputExtent ∧
    EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base value
  frame : ∀ p, call.scope.protected p → ¬(callStack call.cpu).Contains p → ¬call.written.Contains p →
    out.mem.cells p = call.cpu.mem.cells p

end Crypto.AES128GCMAD.ARM64
