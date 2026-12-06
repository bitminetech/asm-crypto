import Proofs.SHA512OneShot.RISCV64CallerUpdateTrace
import Proofs.SHA512OneShot.RISCV64CompressorAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64 (savedBase reservedStack aligned_add)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText shaReadFromBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm ScopedPermissions)
open Crypto.Keccak256 (logical_read_one logical_write_one)

private structure UpdateCompressorGeometry (base : Addr) (call : Invocation base) : Prop where
  pc : (fullCall call.updateBlockSite).pc = base + 704#64
  frame : localBase (fullCall call.updateBlockSite) = call.memory.frame.base
  hash : (fullCall call.updateBlockSite).reg 10#5 = call.memory.frame.base + 864#64
  source : (fullCall call.updateBlockSite).reg 11#5 = (call.memory.payload call.message).base

set_option maxRecDepth 8192 in
private theorem compressorGeometry {base : Addr} (call : Invocation base)
    (nonempty : (messageBlocks call.message.bytes.data).length ≠ 0) : UpdateCompressorGeometry base call := by
  let s := call.view
  let entry := call.updateEntered
  let data := call.updateBlockSite
  let gate := fullGate data
  let run := fullCall data
  have view := wrapperUpdateEntry_view s (callerInit call)
  have input := updateFromCaller call
  have front := emptyUpdate_effect entry _ input.abi.empty input.descriptor.count
  have select := fullBlockGate_effect data
  have launch := updateFullCall_effect gate
  have fit : (messageBlocks call.message.bytes.data).length < 2^64 := by
    rw [messageBlocks_length]
    have h : call.message.bytes.data.size < 2^64 := call.caller.memory.countFits
    omega
  have active : data.reg 18#5 >>> 7 ≠ 0#64 := by
    rw [callerBlockCount call]
    intro zero
    have n := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at n
    exact nonempty n
  have entryPC : entry.pc = base + 204#64 := by
    have shape := (descriptorMemory_fromCaller call).pc
    simpa only [BitVec.add_assoc] using shape
  have gatePC : gate.pc = base + 308#64 := by
    rw [show gate.pc = _ from select.cursor, if_neg active, show data.pc = _ from front.cursor,
      entryPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have stack : run.reg 2#5 = seedWrapperContext s - 112#64 :=
    launch.stack.trans (select.stack.trans (front.stack.trans view.sp))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show run.pc = _ from launch.cursor, gatePC, BitVec.add_assoc]
    rfl
  · rw [localBase, reservedStack, stack]
    change (s.reg 2#5 - 320#64) - 112#64 - 752#64 = s.reg 2#5 - 1184#64
    simp [BitVec.sub_sub]
  · rw [show run.reg 10#5 = _ from launch.hash, show gate.reg 8#5 = _ from select.context,
      show data.reg 8#5 = _ from front.context, show entry.reg 10#5 = _ from view.ctx]
    change s.reg 2#5 - 320#64 = s.reg 2#5 - 1184#64 + 864#64
    rw [show 1184#64 = 320#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  · rw [show run.reg 11#5 = _ from launch.input, show gate.reg 9#5 = _ from select.source,
      show data.reg 9#5 = _ from front.source, seedUpdateInput, input.descriptor.offset, view.src]
    rfl

private theorem updateCompressorRights {base : Addr} (call : Invocation base)
    (active : (messageBlocks call.message.bytes.data).length ≠ 0) :
    ScopedPermissions call.memory.scope (fullCall call.updateBlockSite).mem := by
  obtain ⟨_, trace⟩ := callerUpdateBlockCall_trace call active
  exact call.scoped.preserved trace.permissions

private theorem writeSpanFromBytes (m : Arm64.Memory) (root : Addr) (bound : Nat)
    (write : ∀ k < bound, m.canWrite (root + BitVec.ofNat 64 k) 1 = true)
    (off len : Nat) (fit : off + len ≤ bound) :
    m.canWrite (root + BitVec.ofNat 64 off) len = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    (allPerm_true_iff _ _ _ _).mp (write (off + j) (by omega)) 0 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
private theorem compressorMemory_fromCaller {base : Addr} (call : Invocation base)
    (active : (messageBlocks call.message.bytes.data).length ≠ 0) :
    CompressorMemory (fullCall call.updateBlockSite) (messageBlocks call.message.bytes.data).length := by
  let s := call.view
  let run := fullCall call.updateBlockSite
  let n := (messageBlocks call.message.bytes.data).length
  let root := call.memory.frame.base
  let payload := call.memory.payload call.message
  have shape := compressorGeometry call active
  have frame : localBase run = root := shape.frame
  have input : run.reg 11#5 = payload.base := shape.source
  have hash : run.reg 10#5 = root + 864#64 := shape.hash
  have table : run.pc + 1536#64 = base + 2240#64 := by rw [shape.pc, BitVec.add_assoc]; rfl
  have save : savedBase run = root + 640#64 := (local_saved_base run).symm.trans (congrArg (· + 640#64) frame)
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have frameEven : root.toNat % 8 = 0 := by
    have h : (s.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (s.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have sourceFit : 128 * n ≤ payload.bytes := by
    dsimp only [n]
    rw [messageBlocks_length]
    have h : payload.bytes = call.message.bytes.data.size := rfl
    rw [h]
    exact Nat.mul_div_le _ _
  have sourcePresent : 0 < payload.bytes := by
    have : 0 < n := Nat.pos_of_ne_zero active
    omega
  have sourceRAM := call.spanRAM payload call.caller.memory.payload_valid sourcePresent
    (fun p h => call.caller.memory.read_protected (.inr (.inl h)))
  obtain ⟨_, path⟩ := callerUpdateBlockCall_trace call active
  have text := (call.codeSlice Crypto.SHA512SeedImage.RISCV64.blocks 704 1536 (by decide) (by decide)
    (by decide +kernel) call.caller.code.blocksCode).native path
  have write (p : Addr) (n : Nat) : run.mem.canWrite p n = s.mem.canWrite p n :=
    allPerm_eq_of_perm path.permissions _ _ _
  have frameRead (k : Nat) (h : k < 1184) : run.mem.canRead (root + BitVec.ofNat 64 k) 1 = true :=
    path.keepsRead _ 1 (logical_read_one call.caller.memory (.inr (.inr (.inl
      (caller_region_contains_offset _ call.caller.memory.frameValid k h)))))
  have frameWrite (k : Nat) (h : k < 1184) : run.mem.canWrite (root + BitVec.ofNat 64 k) 1 = true := by
    rw [write]
    exact logical_write_one call.caller.memory (.inr (caller_region_contains_offset _ call.caller.memory.frameValid k h))
  have writeSpan := writeSpanFromBytes run.mem root 1184 frameWrite
  refine ⟨shape.pc.symm ▸ text, ?_, frame.symm ▸ frameRAM.prefix (by change 752 ≤ 1184; decide), frame.symm ▸ frameEven, ?_, ?_, ?_,
    ?_, ?_, ?_, input.symm ▸ sourceRAM.prefix sourceFit, ?_⟩
  · rw [shape.pc, BitVec.toNat_add]
    have h := call.caller.imageAligned
    change (base.toNat + 704) % 2^64 % 2 = 0
    omega
  · intro j h
    rw [frame]
    exact frameRead j (by omega)
  · intro j h
    rw [frame]
    exact frameWrite j (by omega)
  · rw [save]
    exact writeSpan 640 104 (by decide)
  · refine ⟨?_, ?_, ?_⟩
    · rw [hash]
      exact frameRAM.offset (k := 864) (size := 64) (by change 864 + 64 ≤ 1184; decide) (by decide)
    · rw [hash]
      exact aligned_add _ _ frameEven (by decide)
    · intro i fit
      rw [hash]
      apply shaReadFromBytes
      intro j hj
      rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 864 = 864#64 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact frameRead _ (by omega)
  · intro i fit
    rw [hash, wordOffset, BitVec.add_assoc, ← show BitVec.ofNat 64 864 = 864#64 from rfl, ← BitVec.ofNat_add]
    exact writeSpan _ 8 (by omega)
  · rw [table]
    refine ⟨call.imageWindow.offset (k := 2240) (size := 640) (by decide) (by decide), ?_, ?_⟩
    · exact aligned_add _ _ call.caller.imageAligned (by decide)
    · intro i fit
      apply shaReadFromBytes
      intro j hj
      rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 2240 = 2240#64 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact path.keepsRead _ 1 (logical_read_one call.caller.memory
        (.inr (.inr (.inr (caller_region_contains_offset _ call.caller.memory.imageValid _
          (by change 2240 + (8 * i + j) < 2944; omega))))))
  · intro j h
    rw [input]
    exact path.keepsRead _ 1 (logical_read_one call.caller.memory (.inr (.inl
      (caller_region_contains_offset _ call.caller.memory.payload_valid j (Nat.lt_of_lt_of_le h sourceFit)))))

noncomputable def updateCompressorSail_fromCaller {base : Addr} (call : Invocation base)
    (active : (messageBlocks call.message.bytes.data).length ≠ 0) :
    CompressorPlacement (messageBlocks call.message.bytes.data).length (fullCall call.updateBlockSite) :=
  compressor_fromMemory _ _ (compressorMemory_fromCaller call active)
    (updateCompressor_fromCaller call (fun nil => active (congrArg List.length nil)))
    (updateCompressorRights call active)

end Crypto.SHA512OneShot.RISCV64
