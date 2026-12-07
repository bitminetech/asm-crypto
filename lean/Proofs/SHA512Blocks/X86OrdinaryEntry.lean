import Models.SHA512CallerRebindImage
import Models.SHA512BlocksImage
import Proofs.Keccak256.MemoryContract
import Proofs.HMACSHA256.EncodedByteList
import Proofs.X86_64.Memory64
import Proofs.X86_64.FieldReplay
import Reference.SHA512Block

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.Reference (ByteList sha512InitialWord)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Keccak256 (CallMemory)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512CallerRebindImage.X86_64 (entry init update final)

private abbrev blocks := Crypto.SHA512Blocks.Image.X86_64

def callMemory (base : Val) (s : Cpu) (extent : Nat) : CallMemory where
  input := ⟨s.regs.get .rdi, extent⟩
  digest := ⟨s.regs.get .rsi, 64⟩
  frame := ⟨s.regs.get .rsp - 1032#64, 1032⟩
  image := ⟨base, 2624⟩

def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def callScope (base : Val) (s : Cpu) (extent : Nat) : BorrowScope where
  shared p := (callMemory base s extent).scope.shared p ∨ (returnRegion s).Contains p
  exclusive := (callMemory base s extent).scope.exclusive

structure LinkedImage (base : Val) (s : Cpu) : Prop where
  wrapper : loaded entry base s
  initCode : loaded init (base + 80#64) s
  stream : loaded update (base + 176#64) s
  finish : loaded final (base + 496#64) s
  compress : loaded blocks (base + 784#64) s
  initial : ∀ i : Fin 8, s.mem.readSize .q (base + 2560#64 + BitVec.ofNat 64 (8 * i.val)) = sha512InitialWord i
  constants : ∀ i : Fin 80, s.mem.readSize .q (base + 1920#64 + BitVec.ofNat 64 (8 * i.val)) = roundConstant i

structure CallerEntry (base : Val) (s : Cpu) (message : ByteList) (extent : Nat) (authority : Authority) : Prop where
  memory : (callMemory base s extent).Valid message authority
  input : EncodedByteList (byteView s.mem) (s.regs.get .rdi) message
  image : LinkedImage base s
  executable : ∀ p, (callMemory base s extent).image.Contains p → authority.executable p
  canonical : ∀ p, (callScope base s extent).protected p → X86.canonical p = true
  stackSpace : 1032 ≤ (s.regs.get .rsp).toNat
  stackAlignment : (s.regs.get .rsp).toNat % 16 = 8
  linkValid : (returnRegion s).Valid
  linkRead : ∀ p, (returnRegion s).Contains p → authority.readable p
  linkFrame : (returnRegion s).Disjoint (callMemory base s extent).frame
  linkDigest : (returnRegion s).Disjoint (callMemory base s extent).digest
  linkCanonical : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  entry : s.rip = base
  running : s.ms = none

def logicalAuthority (base : Val) (s : Cpu) (message : ByteList) (extent : Nat) : Authority where
  readable p := (callMemory base s extent).reads message p ∨ (returnRegion s).Contains p
  writable := (callScope base s extent).exclusive
  executable p := (callMemory base s extent).image.Contains p

theorem caller_granted {base : Val} {s : Cpu} {message : ByteList} {extent : Nat} {authority : Authority}
    (call : CallerEntry base s message extent authority) :
    let granted := logicalAuthority base s message extent
    (∀ p, granted.readable p → authority.readable p) ∧
    (∀ p, granted.writable p → authority.writable p) ∧
    (∀ p, granted.executable p → authority.executable p) := by
  let memory := callMemory base s extent
  refine ⟨?_, ?_, call.executable⟩
  · intro p h
    rcases h with (header | payload | frame | image) | link
    · exact call.memory.inputRead p (call.memory.header_inside header)
    · exact call.memory.inputRead p (call.memory.payload_inside payload)
    · exact call.memory.frameRead p frame
    · exact call.memory.imageRead p image
    · exact call.linkRead p link
  · intro p h
    rcases h with digest | frame
    · exact call.memory.digestWrite p digest
    · exact call.memory.frameWrite p frame

end Crypto.SHA512Blocks.X86_64.Caller
