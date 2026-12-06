import Proofs.AES128GCMAD.RISCVContract
import Proofs.AES128GCMAD.RISCVFragments
import Proofs.AES128GCMAE.RISCVEntry

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.AES128GCMAE.RISCV64 (wrapperStack wrapperInputCount WrapperHeaderRead)
open Crypto.RISCV64 (Addr CPU Access Width memoryEvent)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (savedBase reservedStack)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write region_store_delta)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (CtrRoutine)

set_option maxRecDepth 9500

theorem input_header {base : Addr} (call : Invocation base) : 24 ≤ call.inputExtent := by
  obtain ⟨header, _, _, _⟩ := call.inputLayout
  have := call.inputSize
  omega

theorem aad_header {base : Addr} (call : Invocation base) : 24 ≤ call.aadExtent := by
  obtain ⟨header, _, _, _⟩ := call.aadLayout
  have := call.aadSize
  omega

theorem input_count {base : Addr} (call : Invocation base) : (wrapperInputCount call.cpu).toNat = call.sealed.bytes.size := by
  have valid := call.inputAccess.valid
  have smaller := call.inputSize
  obtain ⟨header, _, offset, size⟩ := call.inputLayout
  have bound : call.sealed.bytes.size < 2 ^ 64 := by
    change _ + call.inputExtent ≤ 2 ^ 64 at valid
    omega
  have count := call.inputEncoding.count
  simp only [inputBuffer] at count
  rw [wrapperInputCount, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem workspace_address (s : CPU) : wrapperStack s = (callStack s).base + 672#64 := by
  simp [wrapperStack, reservedStack, callStack, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem saved_address (s : CPU) : savedBase s = (callStack s).base + 1488#64 := by
  simp [savedBase, callStack, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem workspace_aligned {base : Addr} (call : Invocation base) : (wrapperStack call.cpu).toNat % 16 = 0 := by
  have enough : 928 ≤ (call.cpu.reg 2#5).toNat := by have := call.stackAvailable; omega
  exact stackRegion_aligned _ 928 call.stackAligned (by decide) enough

theorem aligned_offset (addr : Addr) (n k : Nat) (power : k ∣ 2 ^ 64)
    (left : addr.toNat % k = 0) (right : n % k = 0) : (addr + BitVec.ofNat 64 n).toNat % k = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ power, Nat.add_mod, Nat.mod_mod_of_dvd _ power,
    left, right, Nat.zero_add, Nat.zero_mod]

theorem stack_slot {base : Addr} (call : Invocation base) (off width : Nat) (fits : off + width ≤ 1600) :
    (regionSlice (callStack call.cpu) off width).Valid ∧
      ∀ p, (regionSlice (callStack call.cpu) off width).Contains p → (callStack call.cpu).Contains p :=
  ⟨regionSlice_valid _ _ _ call.stackAccess.valid fits, regionSlice_inside _ _ _ call.stackAccess.valid fits⟩

theorem saved_read {base : Addr} (call : Invocation base) (i : Fin 13) :
    call.cpu.mem.canRead (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [saved_address, BitVec.add_assoc, ← show BitVec.ofNat 64 1488 = 1488#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_read _ _ call.stackAccess.valid call.stackAccess.bytes _ 8
    (by change 1488 + 8 * i.val + 8 ≤ 1600; have := i.isLt; omega)

theorem saved_write {base : Addr} (call : Invocation base) (i : Fin 13) :
    call.cpu.mem.canWrite (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [saved_address, BitVec.add_assoc, ← show BitVec.ofNat 64 1488 = 1488#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_write _ _ call.stackAccess.valid call.stackAccess.writes _ 8
    (by change 1488 + 8 * i.val + 8 ≤ 1600; have := i.isLt; omega)

theorem outside_saved {base : Addr} (call : Invocation base) (p : Addr) (outside : ¬(callStack call.cpu).Contains p) :
    104 ≤ (p - savedBase call.cpu).toNat := by
  have around := caller_outside_delta _ call.stackAccess.valid p outside
  rw [saved_address]
  exact region_store_delta _ _ _ _ _ (by decide : 1488 + 104 ≤ 1600) around

theorem wrapper_header_read {base : Addr} (call : Invocation base) : WrapperHeaderRead call.cpu := by
  refine ⟨?_, ?_⟩
  · intro j
    apply outside_saved call
    intro stack
    have inside := caller_region_contains_offset _ call.inputAccess.valid (16 + j.val)
      (by have := input_header call; have := j.isLt; change 16 + j.val < call.inputExtent; omega)
    have input : (inputBuffer call.cpu call.inputExtent).Contains
        (call.cpu.reg 12#5 + 16#64 + BitVec.ofNat 64 j.val) := by
      simpa only [inputBuffer, BitVec.ofNat_add, ← BitVec.add_assoc] using inside
    exact call.separate _ (.inl stack) (.inr (.inr (.inl input)))
  · intro j
    have inside := caller_region_contains_offset _ call.outputAccess.valid j.val
      (by have := call.headers; have := j.isLt; change j.val < call.outputExtent; omega)
    exact outside_saved call _ (fun stack => call.stackOutput _ ⟨stack, inside⟩)

theorem wrapper_held {base : Addr} (call : Invocation base) (i : Nat) (fits : i < byteLength instructions + 2) :
    call.scope.protected (base + BitVec.ofNat 64 i) :=
  .inl (.inr (.inr (.inr (.inr (.inl (caller_region_contains_offset _ call.wrapperValid i fits))))))

theorem cipher_held {base : Addr} (call : Invocation base) (r : CtrRoutine) (i : Nat) (fits : i < byteLength r.bytes + 2) :
    call.scope.protected (r.address (aesBase base) + BitVec.ofNat 64 i) :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, caller_region_contains_offset _ (call.cipherValid r) i fits⟩)))))))

theorem hash_held {base : Addr} (call : Invocation base) (i : Nat) (fits : i < byteLength AES128GHASH.RV64.imageBytes + 2) :
    call.scope.protected (hashBase base + BitVec.ofNat 64 i) :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inl (caller_region_contains_offset _ call.hashValid i fits)))))))

end Crypto.AES128GCMAD.RISCV64
