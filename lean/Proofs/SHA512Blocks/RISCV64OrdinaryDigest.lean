import Proofs.SHA512Blocks.RISCV64OrdinaryDigestAdmission

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (execute aligned_add execute_keeps_register)
open Crypto.Keccak256 (byteLength logical_read_one logical_write_one)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (writeEncodedLength writeEncodedLength_result)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase BorrowedSailTrace segmentFromLoadedText
  forwardEven borrowedSegment_observed shaReadFromBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

private structure LastReturnTrace {base : Addr} (c : Invocation base) where
  events : List (List Access)
  path : BorrowedSailTrace c.memory.scope.protected c.view events (lastReturned (lengthEntry c))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
noncomputable def ordinaryDigestReset {base : Addr} (c : Invocation base) :
    SegmentAccess resetIndexImage resetIndexCode (lastReturned (lengthEntry c)) (lastDigest (lengthEntry c)) := by
  have reached : Nonempty (LastReturnTrace c) := by
    obtain ⟨es, path⟩ := ordinaryLastReturn_borrowed c
    exact ⟨⟨es, path⟩⟩
  let trace := (Classical.choice reached).path
  have text := (c.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel)
    (by unfold imageBytes; omega) c.caller.code.finalCode).native trace
  have pc : (lastReturned (lengthEntry c)).pc = base + 464#64 + 240#64 :=
    (ordinaryLastReturnPC c).trans (by rw [BitVec.add_assoc]; rfl)
  have even : (lastReturned (lengthEntry c)).pc.toNat % 2 = 0 := by
    rw [ordinaryLastReturnPC c]
    exact forwardEven base 704 (by have := c.caller.imageAligned; omega) (by decide)
  have split : image.take 80 ++ resetIndexImage ++ image.drop 81 = image := by decide +kernel
  exact segmentFromLoadedText (base + 464#64) (image.take 80) resetIndexImage (image.drop 81)
    resetIndexCode pc even (by rw [split]; exact text.loaded) imageBytes text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem ordinaryDigestStart_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (lastDigest (lengthEntry c)) := by
  obtain ⟨_, prior⟩ := ordinaryLastReturn_borrowed c
  have done := borrowedSegment_observed (ordinaryDigestReset c) resetIndexCheck.1 resetIndexCheck.2
    resetIndexBound (c.scoped.preserved prior.permissions)
  exact ⟨_, prior.append done⟩

private theorem resetDigestView (s : CPU) :
    let out := execute resetIndexCode s
    out.pc = s.pc + 2#64 ∧ out.reg 5#5 = 0#64 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [resetIndexCode, execute, Crypto.SHA512Block.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem digestCore_keeps {reg : Crypto.RISCV64.Reg}
    (first : passBuffersCode.all (fun op => !(op.target == some reg)) = true)
    (last : shortCallCode.all (fun op => !(op.target == some reg)) = true)
    (s : CPU) : (lastEntry s).reg reg = (sealedLength s).reg reg :=
  (execute_keeps_register shortCallCode (lastBuffers s) reg last).trans
    (execute_keeps_register passBuffersCode (sealedLength s) reg first)

structure DigestGeometry {base : Addr} (c : Invocation base) : Prop where
  pc : (lastDigest (lengthEntry c)).pc = base + 464#64 + 242#64
  index : (lastDigest (lengthEntry c)).reg 5#5 = 0#64
  hash : (lastDigest (lengthEntry c)).reg 8#5 = c.memory.frame.base + 864#64
  output : (lastDigest (lengthEntry c)).reg 9#5 = c.memory.digest.base
  stack : (lastDigest (lengthEntry c)).reg 2#5 = c.memory.frame.base + 752#64

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2600000 in
theorem ordinaryDigestGeometry {base : Addr} (c : Invocation base) : DigestGeometry c := by
  let s := lengthEntry c
  have geo := ordinaryLengthGeometry c
  have compressor := (ordinaryLastSubcall c).abi
  have shape := resetDigestView (lastReturned s)
  have sealed : sealedLength s = writeEncodedLength s := by
    unfold sealedLength endianStart encodeDone encodeStart writeEncodedLength
      Crypto.SHA512OneShot.RISCV64.reverseStart Crypto.SHA512OneShot.RISCV64.lengthStart
    rw [← lengthSetupCore_effect]
  have wrote := writeEncodedLength_result s _ rfl
  refine ⟨?_, shape.2.1, ?_, ?_, ?_⟩
  · rw [show (lastDigest s).pc = _ from shape.1, ordinaryLastReturnPC c]
    simp only [BitVec.add_assoc]
    exact congrArg (base + ·) (show 704#64 + 2#64 = 464#64 + 242#64 from rfl)
  · have ctx := shape.2.2.1.trans ((compressor.saved 1).trans
      ((digestCore_keeps (reg := 8#5) (by decide +kernel) (by decide +kernel) s).trans
        ((congrArg (fun u : CPU => u.reg 8#5) sealed).trans
          ((wrote.regs _ (.inl rfl)).trans geo.context))))
    exact ctx.trans (by
      change c.view.reg 2#5 - 320#64 = c.view.reg 2#5 - 1184#64 + 864#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl)
  · exact shape.2.2.2.1.trans ((compressor.saved 2).trans
      ((digestCore_keeps (reg := 9#5) (by decide +kernel) (by decide +kernel) s).trans
        ((congrArg (fun u : CPU => u.reg 9#5) sealed).trans
          ((wrote.regs _ (.inr (.inl rfl))).trans geo.output))))
  · exact shape.2.2.2.2.trans (compressor.stack.trans ((ordinaryLastDispatch c).stack.trans (by
      change c.view.reg 2#5 - 432#64 = c.view.reg 2#5 - 1184#64 + 752#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl)))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem ordinaryDigestMemory {base : Addr} (call : Invocation base) :
    OrdinaryDigestMemory (base + 464#64) (lastDigest (lengthEntry call)) := by
  let out := lastDigest (lengthEntry call)
  let root := call.memory.frame.base
  let dst := call.memory.digest
  have geometry := ordinaryDigestGeometry call
  have here := geometry.pc
  have hash := geometry.hash
  have output := geometry.output
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have digestRAM := call.spanRAM dst call.caller.memory.digestValid (by change 0 < 64; decide)
    (fun p h => .inr (.inl h))
  have rootAligned : root.toNat % 8 = 0 := by
    have h : (call.view.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (call.view.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (call.view.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  obtain ⟨_, path⟩ := ordinaryDigestStart_borrowed call
  have text := (call.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel) (by unfold imageBytes; omega) call.caller.code.finalCode).native path
  refine ⟨text, here, ?_, geometry.index, ?_, ?_, output.symm ▸ digestRAM, ?_, ?_, ?_⟩
  · rw [here]
    have h := call.caller.imageAligned
    exact forwardEven _ 242 (forwardEven _ 464 (by omega) (by decide)) (by decide)
  · intro i j
    unfold hashSlot
    rw [hash, output, BitVec.add_assoc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 864 = 864#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ call.caller.memory.frameValid
      (864 + (8 * i.val + j.val)) (by have := i.isLt; have := j.isLt; change 864 + (8 * i.val + j.val) < 1184; omega)
    exact caller_outside_delta _ call.caller.memory.digestValid _ (fun out => call.caller.memory.digestFrame _ ⟨out, hit⟩)
  · rw [hash]
    exact frameRAM.offset (k := 864) (size := 64) (by change 864 + 64 ≤ 1184; decide) (by decide)
  · rw [hash]
    exact aligned_add _ _ rootAligned (by decide)
  · intro i hi
    rw [hash]
    apply path.keepsRead _ 8
    apply shaReadFromBytes
    intro j hj
    rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 864 = 864#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact logical_read_one call.caller.memory (.inr (.inr (.inl (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 864 + (8 * i + j) < 1184; omega)))))
  · intro i hi
    rw [output]
    change out.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    rw [allPerm_eq_of_perm path.permissions]
    exact logical_write_one call.caller.memory (.inl (caller_region_contains_offset _ call.caller.memory.digestValid i hi))

theorem ordinaryDigestEmitted_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (emitted (lengthEntry c)) := by
  obtain ⟨_, prior⟩ := ordinaryDigestStart_borrowed c
  let placement := (ordinaryDigest_fromMemory (ordinaryDigestMemory c)).1
  obtain ⟨_, suffix⟩ := BorrowedPhase.fromSeed (digest_borrowed _ placement)
    (c.scoped.preserved prior.permissions)
  exact ⟨_, prior.append suffix⟩

end Crypto.SHA512Blocks.RISCV64.Caller
