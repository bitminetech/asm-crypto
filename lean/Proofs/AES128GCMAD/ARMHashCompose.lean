import Proofs.AES128GCMAD.ARMHashUpdate
import Proofs.AES128GCMAE.ARMHashCompose

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation read8_of_cell caller_region_contains_offset runDecoded)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells)
open Crypto.AES128CTR (blockInPlanes)
open Crypto.AES128CTR.ARM64 (planeFrom)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase workingStack callStack blockAt limbs_block_value HashData setAssociated)
open Crypto.Reference (gcmJ0 gcmBlockValue aes128Expand)
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Aes (cipher inc roundKey)
open AES128GHASH (ethUpdate)
open AES128GHASH.ARM64 (limbsAt)

def hashKeyValue {base : Addr} (call : Invocation base) : AES128GHASH.Block :=
  gcmBlockValue (cipher 10 (aes128Expand call.key) (toBE 16 0))

def maskValue {base : Addr} (call : Invocation base) := cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)

private theorem zero_block_value : gcmBlockValue (toBE 16 0) = 0#128 := by
  simp only [gcmBlockValue, EthLib.Base.ByteOrder.ofBE_toBE, Nat.zero_mod]

def scheduleBytes (s : State) : Region := ⟨workspaceBase s + BitVec.ofNat 64 0, 704⟩
def counterBytes (s : State) : Region := ⟨workspaceBase s + BitVec.ofNat 64 800, 16⟩

structure DecipherMaterial {base : Addr} (call : Invocation base) (s : State) : Prop where
  counter : blockAt s.mem (workspaceBase call.cpu + 800#64) = inc 32 (gcmJ0 call.iv)
  keys : ∀ (round : Fin 11) (block : Fin 4),
    blockInPlanes (planeFrom s (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val))) block =
      roundKey (Nr := 10) (aes128Expand call.key) round.val (by omega)

theorem DecipherMaterial.keep {base : Addr} {call : Invocation base} {s t : State} (material : DecipherMaterial call s)
    (memory : ∀ p, (scheduleBytes call.cpu).Contains p ∨ (counterBytes call.cpu).Contains p → t.mem.cells p = s.mem.cells p) :
    DecipherMaterial call t := by
  constructor
  · rw [← material.counter]
    apply Vector.ext
    intro i bound
    simp only [blockAt, Vector.getElem_ofFn]
    congr 1
    let p := workspaceBase call.cpu + 800#64 + BitVec.ofNat 64 i
    have hit : (counterBytes call.cpu).Contains p := caller_region_contains_offset _ (slot_valid call 800 16 (by decide)) _ bound
    exact read8_of_cell p (memory p (.inr hit))
  · intro round block
    have keys : planeFrom t (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val)) =
        planeFrom s (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val)) := by
      funext word
      simp only [planeFrom]
      apply read64_eq_of_cells
      intro byte
      let offset := 64 * round.val + 8 * word.val + byte.val
      let p := (scheduleBytes call.cpu).base + BitVec.ofNat 64 offset
      have bound : offset < 704 := by have := round.isLt; have := word.isLt; have := byte.isLt; dsimp [offset]; omega
      have hit : (scheduleBytes call.cpu).Contains p := caller_region_contains_offset _ (slot_valid call 0 704 (by decide)) _ bound
      simpa only [p, offset, scheduleBytes, BitVec.ofNat_add, BitVec.add_zero, BitVec.add_assoc] using memory p (.inl hit)
    rw [keys]
    exact material.keys round block

structure HashPrefix {base : Addr} (call : Invocation base) (s : State) (value : AES128GHASH.Block) : Prop where
  live : s.status = .Running
  stack : s.sp = workspaceBase call.cpu
  work : WorkArguments call s
  cursor : s.readReg64 .x25 = (ciphertextPayload call).base
  accumulator : (limbsAt s.mem (workspaceBase call.cpu + 768#64)).pack = value
  key : (limbsAt s.mem (workspaceBase call.cpu + 704#64)).pack = hashKeyValue call
  mask : blockAt s.mem (workspaceBase call.cpu + 720#64) = maskValue call
  decipher : DecipherMaterial call s
  localFrame : ∀ p, ¬(workingStack call.cpu).Contains p → s.mem.cells p = (frameMem call.cpu 96#64).cells p

theorem HashPrefix.frame {base : Addr} {call : Invocation base} {s : State} {value : AES128GHASH.Block}
    (initial : HashPrefix call s value) (p : Addr) (outside : ¬(callStack call.cpu).Contains p) :
    s.mem.cells p = call.cpu.mem.cells p :=
  (initial.localFrame p (fun hit => outside (working_inside_stack call p hit))).trans
    (frame_keeps_outside_stack call p outside)

private theorem hash_keeps_block {base : Addr} (call : Invocation base) {s out : State} {message : ByteArray}
    (returned : HashReturned call s out message) (offset : Nat) (ordered : offset + 16 ≤ 768) :
    blockAt out.mem (workspaceBase call.cpu + BitVec.ofNat 64 offset) = blockAt s.mem (workspaceBase call.cpu + BitVec.ofNat 64 offset) := by
  apply Vector.ext
  intro i bound
  simp only [blockAt, Vector.getElem_ofFn]
  congr 1
  let p := workspaceBase call.cpu + BitVec.ofNat 64 offset + BitVec.ofNat 64 i
  have inSlot : (⟨workspaceBase call.cpu + BitVec.ofNat 64 offset, 16⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call offset 16 (by omega)) _ bound
  have noStack : ¬(stackRegion (workspaceBase call.cpu) 16).Contains p :=
    fun hit => child_slot_disjoint call 16 offset 16 (by decide) (by omega) p ⟨hit, inSlot⟩
  have noHash : ¬(⟨workspaceBase call.cpu + 768#64, 16⟩ : Region).Contains p :=
    fun hit => slot_disjoint call offset 16 768 16 ordered (by decide) p ⟨inSlot, hit⟩
  exact read8_of_cell p (returned.frame p noHash noStack)

theorem HashPrefix.updated {base : Addr} {call : Invocation base} {s out : State} {value : AES128GHASH.Block}
    {message : ByteArray} (old : HashPrefix call s value) (returned : HashReturned call s out message) :
    HashPrefix call out (ethUpdate value (hashKeyValue call) message) := by
  have arguments : WorkArguments call out :=
    ⟨(returned.registers 19 (by decide) (by decide)).trans old.work.key,
      (returned.registers 20 (by decide) (by decide)).trans old.work.iv,
      (returned.registers 21 (by decide) (by decide)).trans old.work.sealed,
      (returned.registers 22 (by decide) (by decide)).trans old.work.aad,
      (returned.registers 23 (by decide) (by decide)).trans old.work.output,
      (congrArg BitVec.toNat (returned.registers 24 (by decide) (by decide))).trans old.work.count⟩
  refine ⟨returned.running, returned.stack, arguments,
    (returned.registers 25 (by decide) (by decide)).trans old.cursor, ?_, ?_, ?_, ?_, ?_⟩
  · rw [returned.value, old.accumulator, old.key]
  · rw [limbs_block_value, hash_keeps_block call returned 704 (by decide), ← limbs_block_value]
    exact old.key
  · exact (hash_keeps_block call returned 720 (by decide)).trans old.mask
  · apply old.decipher.keep
    intro p inside
    rcases inside with schedule | counter
    · exact returned.frame p
        (fun hit => slot_disjoint call 0 704 768 16 (by decide) (by decide) p ⟨schedule, hit⟩)
        (fun hit => child_slot_disjoint call 16 0 704 (by decide) (by decide) p ⟨hit, schedule⟩)
    · exact returned.frame p
        (fun hit => slot_disjoint call 768 16 800 16 (by decide) (by decide) p ⟨hit, counter⟩)
        (fun hit => child_slot_disjoint call 16 800 16 (by decide) (by decide) p ⟨hit, counter⟩)
  · intro p outside
    exact (returned.frame p (fun hit => outside (working_slot_inside call 768 16 (by decide) p hit))
      (fun hit => outside (working_child_inside call 16 (by decide) p hit))).trans (old.localFrame p outside)

set_option maxRecDepth 11000 in
theorem authenticate_associated {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (initial : OpeningPrefix call s) :
    ∃ obs out, LinkedExecution (imageAt base) s obs out ∧ out.pc = base + 0xe0#64 ∧
      HashPrefix call out (ethUpdate 0#128 (hashKeyValue call) call.associated.bytes) ∧ HashPhaseTrace call .associated obs := by
  let ready := runDecoded (recordCiphertext ++ setAssociated) s
  obtain ⟨front, path, args, _, setupTrace⟩ := place_associated call start initial
  have data : HashData ready call.associated.bytes := by
    refine ⟨args.length.symm, ?_⟩
    intro i within
    rw [args.pointer]
    exact args.bytes i within
  have material : HashPrefix call ready 0#128 := by
    refine ⟨args.window.current, args.window.stack, args.work, args.ciphertext, ?_, ?_, ?_, ?_, ?_⟩
    · rw [args.memory, limbs_block_value, initial.materials.accumulator, zero_block_value]
    · rw [args.memory, limbs_block_value, initial.materials.hashKey]
      rfl
    · rw [args.memory]; exact initial.materials.tagMask
    · exact (DecipherMaterial.mk initial.materials.nextCounter initial.materials.roundKeys).keep
        (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) args.memory)
    · intro p away; rw [args.memory]; exact initial.localFrame p away
  obtain ⟨body, out, ran, hashed, bounded, trace⟩ := update_hash call .associated (start.append path) args.window call.associated.bytes data
  have observed : front ++ body = hashSetupEvents call .associated ++ body := by rw [setupTrace]; rfl
  refine ⟨front ++ body, out, path.append ran, ?_, material.updated hashed,
    ⟨ready, out, body, observed, trace, args.window, args.pointer, args.length, bounded⟩⟩
  rw [hashed.returns, args.window.pc, BitVec.add_assoc]
  rfl

end Crypto.AES128GCMAD.ARM64
