import Proofs.Ed25519FePow.X86Result
import Proofs.Ed25519PublicKey.X86CallerPowerABI
import Proofs.Ed25519PublicKey.X86CallerPowerInitialMath

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta caller_region_contains_offset caller_outside_delta)
open Crypto.Poly1305.X86_64 (callerStack enteredCaller caller_enter_execution entered_caller_state)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64
  (FieldReadBytes PowerNativeRestored PowerSavedCells ReadingCopy callerPower_nativeRestore fieldAt
    fragmentPlacement_fromText fragment_keepsText observedDataGrants pointDecode powerCopy_code powerCopy_fromImage
    powerInit_memory powerOutputCode powerRestore powerRestore_fromImage slotGap snapshotWords_frame
    snapshotWords_keepsRegister stackCopyPrefix_effect stackCopySource stackCopyTarget)

private theorem saved_position (s : Cpu) (i : Fin 56) :
    savedBase s + BitVec.ofNat 64 i.val = callerStack s 72#64 + BitVec.ofNat 64 (72 + i.val) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, callerStack, BitVec.sub_add_cancel]
  rfl

set_option maxRecDepth 8192 in
private theorem entered_saved (s : Cpu) (live : s.ms = none) (i : Fin 56) :
    let p := savedBase s + BitVec.ofNat 64 i.val
    (byteView (powerEntered s).mem).cells p = (byteView (powerSaved s).mem).cells p := by
  let p := savedBase s + BitVec.ofNat 64 i.val
  let moved := powerSnapshotStart s
  let copied := powerSnapshot s
  have shape : powerSaved s = enteredCaller s 72#64 4 := caller_enter_execution s 72#64 4 live
  have entry := entered_caller_state s 72#64 4
  have savedLive : (powerSaved s).ms = none := by rw [shape]; exact entry.1.trans live
  have savedSP : (powerSaved s).regs.get .rsp = callerStack s 72#64 := by
    rw [shape, entry.2.2.1, Regs.get_set_same]
  have args := argument_moves (powerSaved s) savedLive
  have movedLive : moved.ms = none := args.2.2
  have movedSP : moved.regs.get .rsp = callerStack s 72#64 := by
    change (run [Crypto.Poly1305.X86_64.move .rbx .rdx, Crypto.Poly1305.X86_64.move .r13 .rsi] (powerSaved s)).regs.get .rsp = _
    rw [args.1, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide), savedSP]
  have copy := snapshotWords_keepsRegister moved .rdi 0 movedLive .rsp (by decide) 4
  have copiedSP : copied.regs.get .rsp = callerStack s 72#64 := copy.1.trans movedSP
  have copiedLive : copied.ms = none := copy.2
  have copiedCells : (byteView copied.mem).cells p = (byteView moved.mem).cells p := by
    apply snapshotWords_frame moved .rdi 0 4 movedLive p
    intro j fit
    rw [movedSP, show p = _ from saved_position s i]
    exact slotGap _ (72 + i.val) (0 + 8 * j) (by have := i.isLt; omega) (by omega) 8 (by decide) (Or.inr (by omega))
  have init := powerInit_memory copied copiedLive
  have cells : (byteView (powerEntered s).mem).cells p = (byteView copied.mem).cells p := by
    rw [setup_code, init.1, copiedSP, show p = _ from saved_position s i]
    exact writeWords_outside _ _ _ 4 _ (slotGap _ (72 + i.val) 32 (by have := i.isLt; omega)
      (by decide) 32 (by decide) (Or.inr (by omega)))
  exact cells.trans (copiedCells.trans (congrArg (fun mem => (byteView mem).cells p) args.2.1))

private theorem local_stack {base : Val} (call : Invocation base) :
    callerStack call.cpu 72#64 = (stackRegion call.cpu).base + 80#64 := by
  rw [stack_pointer call.cpu 80 120 (by decide)]
  unfold callerStack
  rw [BitVec.sub_sub]
  rfl

attribute [local irreducible] powerFinished

private theorem reading_copy {base : Val} (call : Invocation base) (ran : Powered call) :
    ReadingCopy (powerFinished base call.cpu) 32 4 := by
  let s := call.cpu
  let last := powerFinished base s
  intro i j
  have span : 112 + (8 * i.val + j.val) < (stackRegion s).bytes := by
    change 112 + (8 * i.val + j.val) < 200
    have := i.isLt; have := j.isLt; omega
  rw [stackCopySource, stackCopyTarget, ran.stack, ran.destination, local_stack call,
    BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    ← show BitVec.ofNat 64 80 = 80#64 from rfl, ← BitVec.ofNat_add, ← Nat.add_assoc 80 32]
  let p := (stackRegion s).base + BitVec.ofNat 64 (112 + (8 * i.val + j.val))
  change 8 * i.val ≤ (p - (outputRegion s).base).toNat
  have bound : 32 ≤ (p - (outputRegion s).base).toNat := caller_outside_delta (outputRegion s) call.outputValid p
    (fun h => call.stackOutput p ⟨caller_region_contains_offset _ call.stack_valid _ span, h⟩)
  exact le_trans (by have := i.isLt; omega) bound

private theorem saved_before_copy {base : Val} (call : Invocation base) (ran : Powered call) :
    PowerSavedCells call.cpu (powerFinished base call.cpu) := by
  let s := call.cpu
  intro i
  let p := savedBase s + BitVec.ofNat 64 i.val
  have pointer : (powerEntered s).regs.get .rsp - 80#64 = (stackRegion s).base := by
    rw [ran.entryStack, local_stack call, BitVec.add_sub_cancel]
  have address : p = (stackRegion s).base + BitVec.ofNat 64 (152 + i.val) := by
    rw [show p = _ from saved_position s i, local_stack call, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
  have outside : ¬(loopAuthority call.auth ((powerEntered s).regs.get .rsp)).writable p := by
    intro write
    have short := write.2
    rw [pointer, address, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)] at short
    omega
  obtain ⟨_, path⟩ := ran.loop
  have keep : (byteView (powerFinished base s).mem).cells p = (byteView (powerEntered s).mem).cells p :=
    congrArg (fun b : BitVec 8 => some (none, b)) (path.keeps_unwritable p outside)
  change (byteView (powerFinished base s).mem).cells p = (byteView (powerSaved s).mem).cells p
  exact keep.trans (entered_saved s call.live i)

theorem status_view (s : Cpu) (live : s.ms = none) :
    let out := step successStatus s
    out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.rip = s.rip + 2#64 ∧ out.ms = none := by
  simp [successStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Regs.get_set_ne]

private theorem saved_after_status {base : Val} (call : Invocation base) (ran : Powered call)
    (copiedLive : (powerCopied (powerFinished base call.cpu)).ms = none) :
    PowerSavedCells call.cpu (powerStatus (powerFinished base call.cpu)) := by
  let s := call.cpu
  let last := powerFinished base s
  intro i
  let p := savedBase s + BitVec.ofNat 64 i.val
  have out := stackCopyPrefix_effect last 32 4 ran.live (reading_copy call ran) 4 (by decide)
  have apart : 32 ≤ (p - stackCopyTarget last).toNat := by
    rw [stackCopyTarget, ran.destination]
    apply caller_outside_delta (outputRegion s) call.outputValid p
    intro h
    by_cases fit : i.val < 48
    · have address : p = (stackRegion s).base + BitVec.ofNat 64 (152 + i.val) := by
        rw [show p = _ from saved_position s i, local_stack call, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
      rw [address] at h
      exact call.stackOutput _ ⟨caller_region_contains_offset _ call.stack_valid _ (by
        change 152 + i.val < 200; omega), h⟩
    · have address : p = (returnRegion s).base + BitVec.ofNat 64 (i.val - 48) := by
        have index : i.val = 48 + (i.val - 48) := by omega
        have delta : BitVec.ofNat 64 i.val = 48#64 + BitVec.ofNat 64 (i.val - 48) := by
          rw [← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add, ← index]
        unfold p
        change savedBase s + BitVec.ofNat 64 i.val = s.regs.get .rsp + BitVec.ofNat 64 (i.val - 48)
        rw [delta, ← BitVec.add_assoc, savedBase, BitVec.sub_add_cancel]
      rw [address] at h
      exact call.outputReturn _ ⟨h, caller_region_contains_offset _ call.returnValid _ (by
        change i.val - 48 < 8
        have := i.isLt
        omega)⟩
  have keep : (byteView (powerStatus last).mem).cells p = (byteView last.mem).cells p := by
    rw [show (powerStatus last).mem = (powerCopied last).mem from (status_view _ copiedLive).1,
      powerCopied, powerCopy_code, out.mem]
    exact writeWords_outside _ _ _ 4 _ apart
  exact keep.trans (saved_before_copy call ran i)

structure Finished {base : Val} (call : Invocation base) : Prop where
  abi : PowerNativeRestored call.cpu (powerStatus (powerFinished base call.cpu))
  value : RepresentsPower (fieldAt call.cpu (call.cpu.regs.get .rdi)) (fieldAt call.cpu (call.cpu.regs.get .rsi))
    (fieldAt (powerReturned (powerFinished base call.cpu)) (call.cpu.regs.get .rdx))
  status : (powerReturned (powerFinished base call.cpu)).regs.get .rax = 0#64
  copyPC : (powerCopied (powerFinished base call.cpu)).rip = base + 197#64
  copyStack : (powerCopied (powerFinished base call.cpu)).regs.get .rsp =
    (powerFinished base call.cpu).regs.get .rsp
  copy : PowerAccess base call.auth (powerFinished base call.cpu) powerOutputCode
  zero : PowerAccess base call.auth (powerCopied (powerFinished base call.cpu)) [successStatus]
  restore : PowerAccess base call.auth (powerStatus (powerFinished base call.cpu)) powerRestore
  path : LinkedPath base call.auth call.cpu (powerReturned (powerFinished base call.cpu))

private structure ExitRun {base : Val} (call : Invocation base) (last : Cpu) : Prop where
  abi : PowerNativeRestored call.cpu (powerStatus last)
  copyPC : (powerCopied last).rip = base + 197#64
  copyStack : (powerCopied last).regs.get .rsp = last.regs.get .rsp
  copyLive : (powerCopied last).ms = none
  copy : PowerAccess base call.auth last powerOutputCode
  zero : PowerAccess base call.auth (powerCopied last) [successStatus]
  restore : PowerAccess base call.auth (powerStatus last) powerRestore
  path : LinkedPath base call.auth last (powerReturned last)

set_option maxRecDepth 8192 in
private theorem exit_run {base : Val} (call : Invocation base) (last : Cpu)
    (text : loaded powerImage base last) (initialPC : last.rip = base + 162#64) (initialLive : last.ms = none)
    (initialStack : last.regs.get .rsp = callerStack call.cpu 72#64)
    (destination : last.regs.get .rbx = call.cpu.regs.get .rdx)
    (savedCells : (powerCopied last).ms = none → PowerSavedCells call.cpu (powerStatus last)) :
    ExitRun call last := by
  let s := call.cpu
  have input : FieldReadBytes call.auth (last.regs.get .rsp + 32#64) 32 := by
    intro j fit
    have address : last.regs.get .rsp + 32#64 + BitVec.ofNat 64 j =
        (stackRegion s).base + BitVec.ofNat 64 (112 + j) := by
      rw [initialStack, local_stack call, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (80#64 : Val),
        ← show BitVec.ofNat 64 112 = (80#64 : Val) + 32#64 from rfl, ← BitVec.ofNat_add]
    rw [address]
    exact call.stackRead (112 + j) (by omega)
  have copy := powerCopy_fromImage (image := powerImage) (base := base) (auth := call.auth) (s := last) (by decide +kernel) call.code
    text initialPC initialLive input (destination.symm ▸ call.outputWrite)
  have status := status_view (powerCopied last) copy.live
  have noData : observedDataGrants call.auth [successStatus] (powerCopied last) :=
    ⟨⟨[], rfl, by simp⟩, trivial⟩
  have zero : PowerAccess base call.auth (powerCopied last) [successStatus] :=
    fragmentPlacement_fromText (off := 197) (by decide +kernel) copy.pc copy.text call.code noData status.2.2.2
  have copyPC : (powerCopied last).rip = base + 197#64 := copy.pc
  have pc : (powerStatus last).rip = base + 199#64 := by
    rw [show (powerStatus last).rip = _ from status.2.2.1, copyPC, BitVec.add_assoc]
    rfl
  have stack : (powerStatus last).regs.get .rsp = callerStack s 72#64 := status.2.1.trans (copy.stack.trans initialStack)
  have restore := callerPower_nativeRestore call.live status.2.2.2 stack (savedCells copy.live) call.returnPC
  have savedSlot : (powerStatus last).regs.get .rsp + 72#64 = savedBase s := restore.slot
  have grants : FieldReadBytes call.auth ((powerStatus last).regs.get .rsp + 72#64) 56 := by
    rw [savedSlot]
    intro j fit
    by_cases inside : j < 48
    · have source : savedBase s = (stackRegion s).base + 152#64 := (stack_pointer s 152 48 (by decide)).symm
      rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stackRead (152 + j) (by omega)
    · have jShape : j = 48 + (j - 48) := by omega
      have delta : BitVec.ofNat 64 j = 48#64 + BitVec.ofNat 64 (j - 48) := by
        rw [← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add, ← jShape]
      rw [delta, ← BitVec.add_assoc, savedBase, BitVec.sub_add_cancel]
      exact call.returnRead (j - 48) (by omega)
  have tail : PowerAccess base call.auth (powerStatus last) powerRestore :=
    powerRestore_fromImage (offset := 199) (by decide +kernel)
      ⟨fragment_keepsText zero call.code copy.text, call.code, pc, status.2.2.2, restore.target, grants⟩
  have rest : PowerPath base call.auth last (powerReturned last) :=
    .trans (.fragment (MachineSeedPath.fragment copy.placement))
      (.trans (.fragment (MachineSeedPath.fragment zero)) (.fragment (MachineSeedPath.fragment tail)))
  exact ⟨restore, copy.pc, copy.stack, copy.live, copy.placement, zero, tail, rest.linked⟩

set_option maxRecDepth 8192 in
theorem finish {base : Val} (call : Invocation base) : Finished call := by
  let s := call.cpu
  let last := powerFinished base s
  have ran := run_power call
  obtain ⟨_, path⟩ := ran.path
  have tail := exit_run call last (path.keeps_text call.text call.code) ran.pc ran.live ran.stack
    ran.destination (saved_after_status call ran)
  have math := returned_reference base _ s call.exponentFits ran.rounds (reading_copy call ran)
    ran.destination ran.live tail.copyLive tail.abi.target
  exact ⟨tail.abi, math.1, math.2, tail.copyPC, tail.copyStack, tail.copy, tail.zero, tail.restore,
    ran.path.trans tail.path⟩

end Crypto.Ed25519.FePow.X86_64
