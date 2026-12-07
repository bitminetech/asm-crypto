import Proofs.SHA512Blocks.ARM64OrdinaryFinalFrame
import Proofs.SHA512Blocks.ARM64OrdinaryUpperFrame

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_word writeWords_outside savedRegister)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.SHA512Block.ARM64

def Invocation.out {base : Word} (call : Invocation base) := arbitraryDone call.view call.lengthWord

theorem ordinaryFinalPlacement {base : Word} (call : Invocation base) :
    FinalPlacement call.finalEntryState call.lengthWord :=
  ⟨ordinaryFinalPreparation call, (ordinaryLast call).compression, (ordinaryDigestLoop call).grants,
    ordinaryFinalReturnFrame call⟩

private theorem zeroKeeps {s : Arm64.State} : (finalReturning s).mem = s.mem ∧
    (finalReturning s).sp = s.sp ∧ (finalReturning s).status = s.status := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem upperFinal {base : Word} (call : Invocation base)
    (off : Nat) (above : 952 ≤ off) (within : off < 1056) :
    (arbitraryFinalized call.view call.lengthWord).mem.cells (call.memory.frame.base + BitVec.ofNat 64 off) =
      (frameMem call.view 96#64).cells (call.memory.frame.base + BitVec.ofNat 64 off) := by
  let entry := call.finalEntryState
  let out := finalOutput entry call.lengthWord
  let last := arbitraryFinalized call.view call.lengthWord
  let s := call.view
  let root := call.memory.frame.base
  let p := root + BitVec.ofNat 64 off
  have geom := ordinaryFinalSite call
  have restored : SeedFrameRestored entry (finalReturning out) last :=
    seedFrame_leave .finalize entry _ (ordinaryFinalReturnFrame call)
  have save := seedFrame_enter .finalize entry geom.frame
  have startMem : call.finalStart.mem = frameMem entry 96#64 := (finalArgs_effect (finalSaved entry)).memory.trans save.memory
  have upper (lo width : Nat) (fits : lo + width ≤ 952) : width ≤ (p - (root + BitVec.ofNat 64 lo)).toNat := by
    change width ≤ (root + BitVec.ofNat 64 off - (root + BitVec.ofNat 64 lo)).toNat
    rw [offsetDistance root off lo within (by omega)]
    omega
  have work : 640 ≤ (p - (s.sp - 400#64 - 640#64)).toNat := by
    rw [BitVec.sub_sub, show (400#64 + 640#64 : Word) = 1040#64 from rfl, frameAddress s 1040 (by decide)]
    exact upper 16 640 (by decide)
  have chain : 64 ≤ (p - (s.sp - 304#64)).toNat := by
    rw [frameAddress s 304 (by decide)]
    exact upper 752 64 (by decide)
  have pad : 128 ≤ (p - (s.sp - 304#64 + 72#64)).toNat := by
    rw [frameAddress s 304 (by decide), BitVec.add_assoc]
    exact upper 824 128 (by decide)
  have inFrame : call.memory.frame.Contains p := caller_region_contains_offset _ call.caller.memory.frameValid off within
  have digest : 64 ≤ (p - s.readReg64 .x1).toNat :=
    caller_outside_delta call.memory.digest call.caller.memory.digestValid p (fun h =>
      call.caller.memory.digestFrame p ⟨h, inFrame⟩)
  have keep : (frameMem entry 96#64).cells p = entry.mem.cells p := by
    unfold frameMem
    apply writeWords_outside
    rw [show entry.sp = _ from geom.stack, BitVec.sub_sub, show (304#64 + 96#64 : Word) = 400#64 from rfl,
      frameAddress s 400 (by decide)]
    exact upper 656 96 (by decide)
  exact (congrArg (fun m : Arm64.Memory => m.cells p) (restored.memory.trans zeroKeeps.1)).trans
    ((ordinaryFinal_frame call p work chain pad digest).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) startMem).trans
        (keep.trans ((congrArg (fun m : Arm64.Memory => m.cells p) geom.memory).trans
          ((ordinaryUpdatePreservesUpper call off above within).trans (ordinaryInitPreservesUpper call off above within))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ordinaryWrapperReturn {base : Word} (call : Invocation base) :
    SeedFrameReturn .wrapper call.view (arbitraryClosing call.view call.lengthWord) := by
  let s := call.view
  let endState := arbitraryFinalized s call.lengthWord
  let close := arbitraryClosing s call.lengthWord
  let first := call.finalEntryState
  have frame := (initStages call).frame
  have entered := ordinaryFinalSite call
  obtain ⟨finalPath, finalABI⟩ := final_replays first (ordinaryFinalPlacement call) entered.pc entered.text entered.running
  obtain ⟨_, linked⟩ := entered.path.trans finalPath
  have zone : s.sp - 96#64 = call.memory.frame.base + BitVec.ofNat 64 960 := frameAddress s 96 (by decide)
  refine ⟨frame.bottom, ?_, ?_, ?_, zeroKeeps.2.2.trans (finalABI.status.trans (entered.running.trans call.caller.running.symm))⟩
  · calc
      close.sp = s.sp - 304#64 := zeroKeeps.2.1.trans (finalABI.stack.trans entered.stack)
      _ = s.sp - 96#64 - SeedRoutine.wrapper.locals := by rw [SeedRoutine.locals, BitVec.sub_sub]; rfl
  · intro i
    rw [show close.mem = endState.mem from zeroKeeps.1, zone, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact linked.keepsReadable _ 8 (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr h)) _ 8 (by change 960 + 8 * i.val + 8 ≤ 1056; have := i.isLt; omega))
  · intro i
    have saved := writeWords_word s.mem (s.sp - 96#64) (fun k => s.readReg64 (savedRegister k))
      12 i.val i.isLt (by decide)
    have stored : (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val) := saved
    refine Eq.trans ?_ stored
    apply read64_eq_of_cells
    intro j
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    let off := 960 + (8 * i.val + j.val)
    let q := call.memory.frame.base + BitVec.ofNat 64 off
    have addr : p = q := by
      dsimp only [p, q, off]
      rw [zone, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have above : 952 ≤ off := by dsimp [off]; omega
    have within : off < 1056 := by dsimp [off]; have := i.isLt; have := j.isLt; omega
    have preserved := upperFinal call off above within
    have mem : close.mem = endState.mem := zeroKeeps.1
    exact (congrArg (fun m : Arm64.Memory => m.cells p) mem).trans
      ((congrArg endState.mem.cells addr).trans (preserved.trans (congrArg (frameMem s 96#64).cells addr.symm)))

structure OrdinaryWrapperReplay (base : Word) (call : Invocation base) : Prop where
  path : LinkedPath call.view call.out
  abi : SeedFrameRestored call.view (arbitraryClosing call.view call.lengthWord) call.out
  digest : ∀ i : Fin 64, call.out.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (Crypto.Reference.SHA512Digest.hash call.message.bytes.data)[i.val].toBitVec

set_option maxRecDepth 8192 in
theorem ordinaryWrapper_replays {base : Word} (call : Invocation base) : OrdinaryWrapperReplay base call := by
  let s := call.view
  let entry := call.finalEntryState
  let out := finalOutput entry call.lengthWord
  let finalized := arbitraryFinalized s call.lengthWord
  let close := arbitraryClosing s call.lengthWord
  let image := Crypto.SHA512CallerRebindImage.ARM64.entry
  have entered := ordinaryFinalSite call
  obtain ⟨finish, frame⟩ := final_replays entry (ordinaryFinalPlacement call) entered.pc entered.text entered.running
  obtain ⟨events, native⟩ := entered.path.trans finish
  have code := call.codeSlice (wrapper base) 0 (by rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero]; rfl)
    (by change 0 + (wrapper 0#64).code.length ≤ 2352; decide +kernel) call.caller.image.wrapper
  have back : finalized.pc = base + 72#64 := frame.returns.trans entered.link
  have live : finalized.status = .Running := frame.status.trans entered.running
  have position (v : Arm64.State) : (finalReturning v).pc = v.pc + 4#64 := rfl
  have closePC : close.pc = base + 76#64 := stepPosition 4#64 72#64 base (position _) back
  have zero : FinalReplay image base finalized close := FinalReplay.fragment wrapper_status back (native.keepsCode code) live
  have abi := seedFrame_leave .wrapper s close (ordinaryWrapperReturn call)
  have tail : FinalReplay image base close call.out :=
    FinalReplay.fragment wrapper_restore closePC (zero.keepCode (native.keepsCode code)) (abi.status.trans call.caller.running)
  obtain ⟨_, _, closing, forms⟩ := zero.trans tail
  have path := (show LinkedPath s finalized from ⟨events, native⟩).trans (LinkedPath.from closing (linkLocal forms))
  have same : call.out.mem = out.mem :=
    abi.memory.trans (zeroKeeps.1.trans (frame.memory.trans zeroKeeps.1))
  refine ⟨path, abi, fun i => ?_⟩
  exact (congrArg (fun m : Arm64.Memory => m.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val)) same).trans
    (ordinaryDigest_reference call i)

end Crypto.SHA512Blocks.ARM64.Caller
