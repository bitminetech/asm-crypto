import Proofs.SHA512OneShot.RISCV64CallerUpdateSail
import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdateAdmission
import Proofs.Ed25519PublicKey.RISCV64SHAUpdateDescriptorAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (execute callerEnter caller_enter_execution execute_grants execute_append aligned_add)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText SHAUpdateDescriptorMemory seedUpdateDescriptor_fromMemory seedWrapperUpdateEntry_execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_read_of_bytes)
open Crypto.Keccak256 (logical_read_one)

private def toDescriptor := (callerEnter 208 ++ seedWrapperInit ++ Crypto.SHA512.rvOps ++ seedWrapperUpdate) ++ callerEnter 0

private theorem descriptor_execute (s : CPU) :
    seedUpdateEntered (seedWrapperUpdateEntry s) = execute toDescriptor s := by
  rw [toDescriptor, execute_append, ← seedWrapperUpdateEntry_execute]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem descriptorMemory_fromCaller {base : Addr} (call : Invocation base) :
    SHAUpdateDescriptorMemory (base + 176#64) (seedUpdateEntered (seedWrapperUpdateEntry call.view)) := by
  let s := call.view
  let update := seedWrapperUpdateEntry s
  let entered := seedUpdateEntered update
  let root := call.memory.frame.base
  let src := call.memory.input.base
  have view := wrapperUpdateEntry_view s (callerInit call)
  have saved := updateSaveMemory_fromCaller call
  have pc := updateEntryPC call
  have updateText : CallerText Crypto.SHA512SeedImage.RISCV64.update (base + 176#64) 208 update := pc ▸ saved.text
  have text := updateText.segment (updateSaveSail_fromCaller call) (by decide +kernel) rfl
  have pos : entered.pc = base + 176#64 + 28#64 := (caller_enter_execution update 0).2.1.trans (congrArg (· + 28#64) pc)
  have even : entered.pc.toNat % 2 = 0 := by
    rw [show entered.pc = update.pc + 28#64 from (caller_enter_execution update 0).2.1, BitVec.toNat_add]
    have h : update.pc.toNat % 2 = 0 := saved.pcEven
    change (update.pc.toNat + 28) % 2^64 % 2 = 0
    omega
  have source : entered.reg 11#5 = src := view.src
  have count : entered.reg 10#5 + 64#64 = root + 928#64 := by
    rw [view.ctx]
    change s.reg 2#5 - 320#64 + 64#64 = s.reg 2#5 - 1184#64 + 928#64
    rw [show 1184#64 = 320#64 + 864#64 from rfl, ← BitVec.sub_sub,
      show 928#64 = 864#64 + 64#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have inputAlignment : src.toNat % 8 = 0 := call.caller.inputAligned
  have stackAlignment : root.toNat % 8 = 0 := by
    have align : (s.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (s.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have size : 24 ≤ call.memory.input.bytes := by
    have well := call.caller.memory.layout.1
    have used : call.message.offset + call.message.bytes.size ≤ call.memory.input.bytes := call.caller.memory.usedExtent
    omega
  have inputRAM := call.spanRAM call.memory.input call.caller.memory.inputValid (by omega)
    (fun _ h => .inl (.inl h))
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun _ h => .inr (.inr h))
  have read (p : Addr) (fits : ∀ j < 8, call.memory.reads call.message (p + BitVec.ofNat 64 j)) :
      entered.mem.canRead p 8 = true := by
    rw [show entered.mem = _ from congrArg CPU.mem (descriptor_execute s)]
    apply (execute_grants toDescriptor s p 8).2
    exact caller_read_of_bytes _ _ _ (fun j h => logical_read_one call.caller.memory (fits j h))
  have header (k : Nat) (lo : 8 ≤ k) (hi : k ≤ 16) (align : (BitVec.ofNat 64 k).toNat % 8 = 0) :
      (Access.read (src + BitVec.ofNat 64 k) .double).permitted entered.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨aligned_add _ _ inputAlignment align, ?_⟩
    apply read
    intro j hj
    apply Or.inl
    have inside := caller_region_contains_offset _ call.caller.memory.header_valid (k - 8 + j) (by change k - 8 + j < 16; omega)
    change call.memory.header.Contains (src + 8#64 + BitVec.ofNat 64 (k - 8 + j)) at inside
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
      ← BitVec.ofNat_add, show 8 + (k - 8 + j) = k + j by omega] at inside
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have frameIn (j : Nat) (fit : j < 8) :
      call.memory.frame.Contains (root + 928#64 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 928 = 928#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.caller.memory.frameValid _ (by change 928 + j < 1184; omega)
  have countRead : (Access.read (root + 928#64) .double).permitted entered.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned_add _ _ stackAlignment (by decide), read _ (fun j h => .inr (.inr (.inl (frameIn j h))))⟩
  have countWrite : (Access.write (root + 928#64) .double).permitted entered.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨aligned_add _ _ stackAlignment (by decide), ?_⟩
    rw [show entered.mem = _ from congrArg CPU.mem (descriptor_execute s),
      (execute_grants toDescriptor s _ 8).1]
    let field := regionSlice call.memory.frame 928 8
    have fit : 928 + 8 ≤ call.memory.frame.bytes := by change 928 + 8 ≤ 1184; decide
    have valid := regionSlice_valid _ 928 8 call.caller.memory.frameValid fit
    exact call.spanWrite field valid (fun p h => .inr (regionSlice_inside _ _ _ call.caller.memory.frameValid fit p h))
  refine ⟨text, pos, even, ?_, ?_, count.symm ▸ countRead, count.symm ▸ countWrite, ?_, ?_, ?_⟩
  · rw [source]
    exact header 8 (by decide) (by decide) (by decide)
  · rw [source]
    exact header 16 (by decide) (by decide) (by decide)
  · rw [source]
    exact inputRAM.offset (k := 8) (size := 8) (by omega) (by decide)
  · rw [source]
    exact inputRAM.offset (k := 16) (size := 8) (by omega) (by decide)
  · rw [count]
    exact frameRAM.offset (k := 928) (size := 8) (by change 928 + 8 ≤ 1184; decide) (by decide)

def descriptorSail_fromCaller {base : Addr} (call : Invocation base) :=
  seedUpdateDescriptor_fromMemory (descriptorMemory_fromCaller call)

end Crypto.SHA512OneShot.RISCV64
