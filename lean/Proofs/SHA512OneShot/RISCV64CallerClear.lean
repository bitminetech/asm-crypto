import Proofs.SHA512OneShot.RISCV64CallerExtraCompress
import Proofs.SHA512OneShot.RISCV64ClearAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (execute aligned_add)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace segmentFromLoadedText borrowedSegment_observed forwardEven)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

abbrev Invocation.clearStart {base : Addr} (call : Invocation base) := execute clearSetup call.extraReturn

private structure OptionalReturnTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.extraReturn

set_option maxRecDepth 8192 in
noncomputable def callerClearSetup {base : Addr} (call : Invocation base) (long : 112 ≤ call.tail) :
    SegmentAccess clearSetupImage clearSetup call.extraReturn call.clearStart := by
  have found : Nonempty (OptionalReturnTrace call) := by
    obtain ⟨es, path⟩ := callerOptionalReturn_trace call long
    exact ⟨⟨es, path⟩⟩
  let path := (Classical.choice found).path
  have code := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  have pc := optionalReturnPC call long
  have even : call.extraReturn.pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 104 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  have split : image.take 37 ++ clearSetupImage ++ image.drop 39 = image := by decide +kernel
  exact segmentFromLoadedText (base + 384#64) (image.take 37) clearSetupImage (image.drop 39) clearSetup
    pc even (by rw [split]; exact code.loaded) 310 code.ram code.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem callerClearSetup_trace {base : Addr} (call : Invocation base) (long : 112 ≤ call.tail) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.clearStart := by
  obtain ⟨_, prior⟩ := callerOptionalReturn_trace call long
  have done := borrowedSegment_observed (callerClearSetup call long) (by decide +kernel) (by decide +kernel)
    clearSetup_sailDecode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append done⟩

private theorem clearSetupGeometry (s : CPU) :
    let after := execute clearSetup s
    after.pc = s.pc + 6#64 ∧ after.reg 5#5 = 0#64 ∧ after.reg 6#5 = 112#64 ∧ after.reg 18#5 = s.reg 18#5 := by
  simp (config := {decide := true}) [clearSetup, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem callerClearMemory {base : Addr} (call : Invocation base) (long : 112 ≤ call.tail) :
    ClearMemory (base + 384#64) call.clearStart := by
  let before := call.extraReturn
  let out := call.clearStart
  let root := call.floor
  have start := clearSetupGeometry before
  have opt := (finalCompressorsFromCaller call).first long
  have saved := runCompressor_one call.optionalEntry _ opt
  have choose := paddingDecision_effect call.padded call.countWord (callerPaddedCount call)
  have launch := extraBlockCall_effect (padDecision call.padded)
  have buffer : out.reg 18#5 = root + 936#64 :=
    start.2.2.2.trans ((saved.saved 3).trans (launch.buffer.trans
      (choose.buffer.trans ((callerPaddedEffect call).buffer.trans (finalEntryGeometry call).buffer))))
  have pc : out.pc = base + 384#64 + 110#64 := by
    rw [show out.pc = _ from start.1, optionalReturnPC call long, BitVec.add_assoc]
    rfl
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have frameAligned : root.toNat % 8 = 0 := by
    have h : (call.view.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (call.view.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (call.view.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  obtain ⟨_, trace⟩ := callerClearSetup_trace call long
  have text := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native trace
  refine ⟨text, pc, ?_, start.2.1, start.2.2.1, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 110 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  · rw [buffer]
    exact aligned_add _ _ frameAligned (by decide)
  · rw [buffer]
    exact frameRAM.offset (k := 936) (size := 112) (by change 936 + 112 ≤ 1184; decide) (by decide)
  · intro j fit
    rw [buffer]
    change out.mem.allPerm (fun p => p.w && !p.x) _ 8 = true
    rw [allPerm_eq_of_perm trace.permissions]
    let r := regionSlice call.memory.frame (936 + 8*j) 8
    have extent : 936 + 8*j + 8 ≤ call.memory.frame.bytes := by change 936 + 8*j + 8 ≤ 1184; omega
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 936 = 936#64 from rfl, ← BitVec.ofNat_add]
    exact call.spanWrite r (regionSlice_valid _ _ _ call.caller.memory.frameValid extent)
      (fun p h => .inr (regionSlice_inside _ _ _ call.caller.memory.frameValid extent p h))

noncomputable def callerPrepareLength {base : Addr} (call : Invocation base) :
    PrepareLengthPlacement call.padded call.countWord :=
  ⟨callerPadDecisionPlacement call, fun h => callerExtraCallPlacement call (callerTailSize call ▸ h),
    fun h => callerOptionalCompress call (callerTailSize call ▸ h),
    fun h => callerClearSetup call (callerTailSize call ▸ h),
    fun h => clear_fromMemory (callerClearMemory call (callerTailSize call ▸ h))⟩

end Crypto.SHA512OneShot.RISCV64
