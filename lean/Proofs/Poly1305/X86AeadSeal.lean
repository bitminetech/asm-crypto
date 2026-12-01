import Proofs.Poly1305.X86AeadOutput
import Proofs.Poly1305.ARM64AeadSeal

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline Crypto.Reference
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell address_delta bv_add_sub_add_left)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (pushedMemory store64_outside)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.ARM64 (aeadOutputHeader copyTagMemory tag_storage copied_tag payload_beyond_tag)
open EthLib.Base (packBytes)

attribute [local irreducible] execute

def SealFinishTrace {base} (call : AeadInvocation base .seal) (events : List Event) : Prop :=
  let p := (aeadOutput call.cpu call.capacity).base
  let tag := tagPayload call
  let src := aeadTagAddress call.cpu
  FragmentTrace sealOutput (routineAddress base .seal + 0x103#64)
    [readWord src, writeWord tag, readWord (src + 8#64), writeWord (tag + 8#64),
     writeWord (p + 8#64), writeWord (p + 16#64)] events

set_option maxRecDepth 8192 in
set_option maxHeartbeats 17000000 in
theorem aead_finish_seal {base s first ciphertext} (call : AeadInvocation base .seal)
    (prior : AeadReplay .seal base call.authority call.cpu first s) (ready : TagReady call ciphertext s)
    (ok : aeadGate .seal call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay .seal base call.authority call.cpu (first ++ events) out ∧ AeadExitReady call out ∧ SealFinishTrace call events := by
  let n := cipherCount call
  let p := (aeadOutput call.cpu call.capacity).base
  let tail := tagPayload call
  let src := aeadTagAddress call.cpu
  let packet := ciphertext ++ packBytes (expectedTag call ciphertext)
  have capacity : 40 + n ≤ call.capacity := accepted_has_room call ok
  have limit : 40 + n < 2 ^ 64 := capacity.trans_lt call.capacityFits
  have length : packet.size = n + 16 := by
    change (ciphertext ++ packBytes (expectedTag call ciphertext)).size = n + 16
    rw [ByteArray.size_append, ready.inputs.length]
    exact congrArg (n + ·) (Vector.size_toArray (expectedTag call ciphertext))
  have tailAddress : tail = p + 24#64 + BitVec.ofNat 64 n := rfl
  have dstReg : s.regs.get .r14 = p := ready.inputs.registers.2.2.2.2.1
  have countReg : s.regs.get .r15 = BitVec.ofNat 64 n := ready.inputs.registers.2.2.2.2.2
  have rawPtr : s.regs.get .r14 + 24#64 + s.regs.get .r15 = tail := by rw [dstReg, countReg, tailAddress]
  have localAddr : localTag s = src := by rw [localTag, ready.inputs.stack]; rfl
  have tailWrite (off : Nat) (hi : off + 8 ≤ 16) : DataPermitted call.authority (writeWord (tail + BitVec.ofNat 64 off)) := by
    rw [tailAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact aead_output_write call (24 + (n + off)) (by omega)
  have grants : DataGrants call.authority sealOutput s := by
    apply data_grants_of_events (seal_output_accesses s ready.inputs.live)
    rw [rawPtr]
    simp only [localAddr, dstReg]
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [BitVec.add_zero] using tag_region_read call 0 (by decide)
    · simpa only [BitVec.add_zero] using tailWrite 0 (by decide)
    · exact tag_region_read call 8 (by decide)
    · exact tailWrite 8 (by decide)
    · exact aead_output_write call 8 (by omega)
    · exact aead_output_write call 16 (by omega)
  let tagged := (s.mem.writeSize .q tail (s.mem.readSize .q src)).writeSize .q (tail + 8#64)
    (s.mem.readSize .q (src + 8#64))
  have tagged_eq : byteView tagged = copyTagMemory (byteView s.mem) src tail := by
    change byteView ((s.mem.writeSize .q tail (s.mem.readSize .q src)).writeSize .q (tail + 8#64)
      (s.mem.readSize .q (src + 8#64))) = _
    rw [byteView_write64, byteView_write64, byteView_read64, byteView_read64, tag_storage]
  have highUnchanged : (s.mem.writeSize .q tail (s.mem.readSize .q src)).readSize .q (src + 8#64) =
      s.mem.readSize .q (src + 8#64) := by
    apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    apply store64_outside
    have byteInStack : (aeadStack call.cpu).Contains (src + 8#64 + BitVec.ofNat 64 i) := by
      rw [show src = aeadTagAddress call.cpu from rfl, tag_address_offset, BitVec.add_assoc,
        BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.stackExtent _ (by change 280 + (8 + i) < 352; omega)
    have away := caller_outside_delta _ call.outputExtent (src + 8#64 + BitVec.ofNat 64 i)
      (fun h => call.stackOutput _ ⟨byteInStack, h⟩)
    change call.capacity ≤ (src + 8#64 + BitVec.ofNat 64 i - p).toNat at away
    have target : tail = p + BitVec.ofNat 64 (24 + n) := by
      rw [tailAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [target, copy_offset_distance _ _ (24 + n) (by omega)]
    omega
  obtain ⟨next, live, rsp, status, written⟩ := seal_output_effect s ready.inputs.live
  have checked : checkFragment encryptInstructions 0x103 sealOutput = true := by decide +kernel
  obtain ⟨events, run, fragment⟩ := prior.fragment call checked ready.pc grants live
  let out := execute sealOutput s
  have atExit : out.rip = routineAddress base .seal + 0x134#64 := by
    change (execute sealOutput s).rip = _
    rw [next, ready.pc, BitVec.add_assoc]
    rfl
  have actual : byteView out.mem = aeadOutputHeader (byteView tagged) p (BitVec.ofNat 64 packet.size) := by
    change byteView (execute sealOutput s).mem = _
    rw [written, localAddr, rawPtr, highUnchanged, dstReg, countReg, length, BitVec.ofNat_add]
    rw [byteView_write64, byteView_write64]
    rfl
  have tagFrame (a : Word) (away : 16 ≤ (a - tail).toNat) : tagged.read a = s.mem.read a := by
    have upper : 8 ≤ (a - (tail + 8#64)).toNat := by
      rw [copy_offset_distance a tail 8 (by omega)]
      omega
    have low : 8 ≤ (a - tail).toNat := by omega
    calc
      tagged.read a = (s.mem.writeSize .q tail (s.mem.readSize .q src)).read a :=
        store64_outside (s.mem.writeSize .q tail (s.mem.readSize .q src)) (tail + 8#64)
          (s.mem.readSize .q (src + 8#64)) a upper
      _ = _ := store64_outside s.mem tail (s.mem.readSize .q src) a low
  have beforeCipher : messageAt (byteView tagged) (targetAddr call) n = ciphertext := by
    rw [← ready.inputs.contents]
    apply messageAt_congr
    intro i hi
    simp only [Crypto.X86_64.byteView_read]
    exact tagFrame _ (payload_beyond_tag (targetAddr call) n i limit hi)
  have payload : messageAt (byteView tagged) (targetAddr call) packet.size = packet := by
    have tagEq := (copied_tag (byteView s.mem) src tail).trans ready.tag
    have copiedTag : Crypto.ChaCha20.readBytes (byteView tagged) tail 16 = expectedTag call ciphertext := by
      rwa [tagged_eq]
    have tailMessage : messageAt (byteView tagged) tail 16 = packBytes (expectedTag call ciphertext) :=
      congrArg (fun v : Vector UInt8 16 => (⟨v.toArray⟩ : ByteArray)) copiedTag
    have left := messageAt_extract (byteView tagged) (targetAddr call) packet.size 0 n
    have right := messageAt_extract (byteView tagged) (targetAddr call) packet.size n packet.size
    rw [Nat.min_eq_left (by omega : n ≤ packet.size), Nat.sub_zero, BitVec.add_zero, beforeCipher] at left
    have delta : packet.size - n = 16 := by omega
    rw [Nat.min_self, delta, show targetAddr call + BitVec.ofNat 64 n = tail from rfl, tailMessage] at right
    have joined := ByteArray.extract_eq_extract_append_extract (a := messageAt (byteView tagged) (targetAddr call) packet.size)
      (i := 0) (k := packet.size) n (by omega) (by omega)
    rw [show (messageAt (byteView tagged) (targetAddr call) packet.size).extract 0 packet.size =
      messageAt (byteView tagged) (targetAddr call) packet.size by simpa only [messageAt_size] using
        (ByteArray.extract_zero_size (b := messageAt (byteView tagged) (targetAddr call) packet.size)),
      left, right] at joined
    exact joined
  have cap : (byteView tagged).read64 p = BitVec.ofNat 64 call.capacity := by
    apply initial_capacity_word call
    intro i hi
    let a := p + BitVec.ofNat 64 i
    have far : 16 ≤ (a - tail).toNat := by
      rw [show a = p + BitVec.ofNat 64 i from rfl, tailAddress, BitVec.add_assoc, ← BitVec.ofNat_add,
        bv_add_sub_add_left]
      change 16 ≤ (2 ^ 64 - (24 + n) % 2 ^ 64 + i % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : 24 + n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      omega
    have away : n ≤ (a - targetAddr call).toNat := by
      rw [show a = p + BitVec.ofNat 64 i from rfl, targetAddr, show (aeadOutput call.cpu call.capacity).base = p from rfl,
        bv_add_sub_add_left]
      change n ≤ (2 ^ 64 - 24 + i % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      omega
    exact (tagFrame a far).trans (ready.frame a ((by decide : 304 ≤ 352).trans
      (output_cap_off_stack call (by have := call.capacityHeader; omega))) (fun _ => away))
  have before (a : Word) (outside : 304 ≤ (a - (aeadStack call.cpu).base).toNat)
      (away : packet.size ≤ (a - targetAddr call).toNat) :
      tagged.read a = (pushedMemory call.cpu 6).read a := by
    have far : 16 ≤ (a - tail).toNat := by
      rw [show tail = targetAddr call + BitVec.ofNat 64 n from rfl, copy_offset_distance _ _ n (by omega)]
      omega
    exact (tagFrame a far).trans (ready.frame a outside (fun _ => by omega))
  have limits := AeadMode.valid_lengths .seal call.aad.bytes call.text.bytes call.aad_count_fits call.counter
  have room : chachaSealRequired call.text.bytes ≤ call.capacity := by
    change 24 + n + 16 ≤ call.capacity
    omega
  have ref : aeadReference call = .ok ⟨call.capacity, 24, packet⟩ :=
    seal_from_calls call.key call.nonce call.text call.aad call.capacity room limits
      ciphertext (ready.encrypted rfl) _ rfl
  refine ⟨out, events, run, aead_output_ready call tagged atExit live (rsp.trans ready.inputs.stack) status
    packet (by omega) payload ref cap actual before, ?_⟩
  apply FragmentTrace.of_replay fragment ready.pc live
  rw [seal_output_accesses _ ready.inputs.live, rawPtr, localAddr, dstReg]

end Crypto.Poly1305.X86_64
