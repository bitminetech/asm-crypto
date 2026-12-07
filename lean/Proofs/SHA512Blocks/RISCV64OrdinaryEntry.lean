import Proofs.SHA512OneShot.RISCV64MessageCodec
import Proofs.Keccak256.LogicalMemory
import Proofs.HMACSHA256.RISCV64Borrowing
import Proofs.HMACSHA256.EncodedByteList
import Models.SHA512CallerRebindImage
import Models.SHA512BlocksImage
import Models.RISCV64SailWindow
import Models.RISCV64SailStep
import Reference.SHA512

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (CallMemory logicalMemory byteLength)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Reference (ByteList sha512InitialWord)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512OneShot.RISCV64 (MessageBytes)

private abbrev blocks := Crypto.SHA512Blocks.Image.RISCV64

def callMemory (base : Addr) (cpu : CPU) (extent : Nat) : CallMemory where
  input := ⟨cpu.reg 10#5, extent⟩
  digest := ⟨cpu.reg 11#5, 64⟩
  frame := ⟨cpu.reg 2#5 - 1184#64, 1184⟩
  image := ⟨base, 3032⟩

def logicalState (memory : CallMemory) (message : ByteList) (cpu : CPU) : CPU :=
  {cpu with mem := logicalMemory memory message cpu.mem}

open Crypto.SHA512CallerRebindImage.RISCV64 in
structure LinkedImage (base : Addr) (s : CPU) : Prop where
  entryCode : loaded entry base s
  initCode : loaded init (base + 96#64) s
  updateCode : loaded update (base + 176#64) s
  finalCode : loaded final (base + 464#64) s
  blocksCode : loaded blocks (base + 784#64) s
  entryFetch : s.mem.read16 (base + BitVec.ofNat 64 (byteLength entry)) = entryFetchSuffix
  initFetch : s.mem.read16 (base + 96#64 + BitVec.ofNat 64 (byteLength init)) = initFetchSuffix
  updateFetch : s.mem.read16 (base + 176#64 + BitVec.ofNat 64 (byteLength update)) = updateFetchSuffix
  finalFetch : s.mem.read16 (base + 464#64 + BitVec.ofNat 64 (byteLength final)) = finalFetchSuffix
  blocksFetch : s.mem.read16 (base + 784#64 + BitVec.ofNat 64 (byteLength blocks)) = 0x0001#16
  initial : ∀ i : Fin 8, s.mem.read64 (base + 2968#64 + wordOffset i.val) = sha512InitialWord i
  constants : ∀ i : Fin 80, s.mem.read64 (base + 2328#64 + wordOffset i.val) = roundConstant i

open Crypto.SHA512CallerRebindImage.RISCV64 in
def instructionSections : List (Nat × List (Array UInt8)) :=
  [(0, entry), (96, init), (176, update), (464, final), (784, blocks)]

structure CallerEntry (base : Addr) (cpu : CPU) (message : ByteList) (extent : Nat) (authority : Authority) : Prop where
  memory : (callMemory base cpu extent).Valid message authority
  input : EncodedByteList cpu.mem (cpu.reg 10#5) message
  inputAligned : (cpu.reg 10#5).toNat % 8 = 0
  imageAligned : base.toNat % 8 = 0
  executable : ∀ fragment ∈ instructionSections, ∀ i < byteLength fragment.2 + 2,
    authority.executable (base + BitVec.ofNat 64 (fragment.1 + i))
  code : LinkedImage base cpu
  pc : cpu.pc = base
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1184 ≤ (cpu.reg 2#5).toNat
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0

structure Invocation (base : Addr) where
  cpu : CPU
  message : ByteList
  extent : Nat
  authority : Authority
  caller : CallerEntry base cpu message extent authority
  machine : Machine
  board : ScalarBoard machine
  agreement : StateAgrees machine (logicalState (callMemory base cpu extent) message cpu)
  borrowWindow : ∀ p, (callMemory base cpu extent).scope.protected p → RAMWindow p 1
  imageWindow : RAMWindow base 3032

def Invocation.view {base : Addr} (call : Invocation base) : CPU :=
  logicalState (callMemory base call.cpu call.extent) call.message call.cpu

theorem Invocation.scoped {base : Addr} (call : Invocation base) :
    ScopedPermissions (callMemory base call.cpu call.extent).scope call.view.mem := by
  have arm := Crypto.Keccak256.scoped_memory (m := call.cpu.mem) call.caller.memory
  exact ⟨arm.read, arm.execute, arm.write⟩

theorem Invocation.encoded {base : Addr} (call : Invocation base) :
    EncodedByteList call.view.mem (call.view.reg 10#5) call.message := by
  have projection := Crypto.Keccak256.logical_read64 (callMemory base call.cpu call.extent) call.message call.cpu.mem
  refine ⟨(projection _).trans call.caller.input.size, (projection _).trans call.caller.input.offset,
    (projection _).trans call.caller.input.count, call.caller.input.bytes⟩

theorem Invocation.messageBytes {base : Addr} (call : Invocation base) :
    MessageBytes call.view.mem (call.view.reg 10#5 + BitVec.ofNat 64 call.message.offset) call.message.bytes.data := by
  intro i extent
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, call.encoded.bytes ⟨i, extent⟩]
  change UInt8.ofBitVec (call.message.bytes[i]!.toBitVec) = _
  rw [show call.message.bytes[i]! = call.message.bytes.data[i] from getElem!_pos call.message.bytes i extent]

theorem Invocation.blockCount {base : Addr} (call : Invocation base) :
    BitVec.ofNat 64 call.message.bytes.size >>> 7 =
      BitVec.ofNat 64 (Crypto.Reference.SHA512Digest.messageBlocks call.message.bytes.data).length :=
  by
    have fit := call.caller.memory.countFits
    apply BitVec.eq_of_toNat_eq
    rw [Crypto.Reference.SHA512Digest.messageBlocks_length, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.shiftRight_eq_div_pow]
    change call.message.bytes.size / 128 = (call.message.bytes.size / 128) % 2^64
    rw [Nat.mod_eq_of_lt (by omega : call.message.bytes.size / 128 < 2^64)]

end Crypto.SHA512Blocks.RISCV64.Caller
