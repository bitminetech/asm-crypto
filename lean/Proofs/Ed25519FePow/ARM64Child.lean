import Proofs.Ed25519FePow.ARM64Code
import Proofs.Ed25519FeMul.ARM64Replay
import Proofs.Ed25519FeMul.ARM64Result
import Proofs.Ed25519PublicKey.ARM64LinkedBranch

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect linkedBranch_replays BranchPath)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.X25519.Add.ARM64 (Operands readWords storeWords)
open Crypto.X25519.Mul.ARM64 (scratch stackImage StackRead StackWrite)
open Crypto.Ed25519.FeMul.ARM64 (argumentPermutation nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

abbrev Word := BitVec 64

def mulArgs (square : Bool) : List Instr := if square then powerSquareArgs else powerProductArgs
def mulArgPC (square : Bool) : Nat := if square then 72 else 104
def mulCallPC (square : Bool) : Nat := mulArgPC square + 12
def mulDisp (square : Bool) : Word := BitVec.ofNat 64 multiplierOffset - BitVec.ofNat 64 (mulCallPC square)

def mulSite (square : Bool) (s : State) := runDecoded (mulArgs square) s
def mulEntry (square : Bool) (s : State) := linkedBranch (mulSite square s) (mulDisp square)
def mulOutput (square : Bool) (s : State) := runDecoded Crypto.Ed25519.FeMul.ARM64.program (mulEntry square s)

def leftOffset (square : Bool) : Word := if square then 32 else 64
def rightOffset (square : Bool) : Word := if square then 32 else 0
def resultOffset (square : Bool) : Word := if square then 64 else 32

structure Args (square : Bool) (s t : State) : Prop where
  left : t.readReg64 .x0 = s.sp + leftOffset square
  right : t.readReg64 .x1 = s.sp + rightOffset square
  result : t.readReg64 .x2 = s.sp + resultOffset square
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulEntry_args (square : Bool) (s : State) : Args square s (mulEntry square s) := by
  cases square <;> constructor <;>
    simp (config := {decide := true}) [mulEntry, mulSite, mulArgs, powerSquareArgs, powerProductArgs,
      leftOffset, rightOffset, resultOffset, loadLocal, linkedBranch, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg64,
      State.readReg, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, BitVec.add_zero]

structure MulGrants (square : Bool) (s : State) : Prop where
  aligned : s.spAligned = true
  left : ∀ i : Fin 4, s.mem.canRead (s.sp + leftOffset square + BitVec.ofNat 64 (i.val * 8)) 8 = true
  right : ∀ i : Fin 4, s.mem.canRead (s.sp + rightOffset square + BitVec.ofNat 64 (i.val * 8)) 8 = true
  result : ∀ i : Fin 4, s.mem.canWrite (s.sp + resultOffset square + BitVec.ofNat 64 (i.val * 8)) 8 = true
  stackRead : StackRead s.mem (scratch s)
  stackWrite : StackWrite s.mem (scratch s)

private theorem mulOperands {square : Bool} {s : State} (grants : MulGrants square s) :
    let t := runDecoded argumentPermutation (mulEntry square s)
    Operands t ∧ t.spAligned = true ∧ (StackRead t.mem (scratch t) ∧ StackWrite t.mem (scratch t)) := by
  obtain ⟨left, right, result, stack, memory, live⟩ := mulEntry_args square s
  obtain ⟨permMem, permSP, _, permOut, permLeft, permRight, _⟩ := Crypto.Ed25519.FeMul.ARM64.permutation_facts (mulEntry square s)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; simpa only [permMem, permLeft, memory, left] using grants.left i
  · intro i; simpa only [permMem, permRight, memory, right] using grants.right i
  · intro i; simpa only [permMem, permOut, memory, result] using grants.result i
  · simpa only [State.spAligned, permSP, stack] using grants.aligned
  · simpa only [scratch, permSP, stack, permMem, memory] using ⟨grants.stackRead, grants.stackWrite⟩

section
attribute [local irreducible] runDecoded

theorem mulOutput_exact {square : Bool} {s : State} (grants : MulGrants square s) :
    let t := mulOutput square s
    (readWords t.mem (s.sp + resultOffset square)).bytes =
      Crypto.Ed25519.FeMul.reference (readWords s.mem (s.sp + leftOffset square)).bytes
        (readWords s.mem (s.sp + rightOffset square)).bytes ∧
      t.sp = s.sp ∧ t.readReg64 .x0 = 0 ∧ t.status = s.status := by
  obtain ⟨ops, alignment, scratchAccess⟩ := mulOperands grants
  obtain ⟨left, right, result, stack, memory, live⟩ := mulEntry_args square s
  have value := Crypto.Ed25519.FeMul.ARM64.output_exact (mulEntry square s) ops alignment scratchAccess
  have control := Crypto.Ed25519.FeMul.ARM64.serial_result (mulEntry square s) ops alignment scratchAccess
  dsimp only at value control
  refine ⟨?_, control.2.1.trans stack, value.2.2, control.2.2.2.1.trans live⟩
  simpa only [mulOutput, result, memory, left, right] using value.1

theorem mulOutput_outside {square : Bool} {s : State} (grants : MulGrants square s)
    (p : Word) (awayResult : 32 ≤ (p - (s.sp + resultOffset square)).toNat)
    (awayScratch : 64 ≤ (p - scratch s).toNat) :
    (mulOutput square s).mem.cells p = s.mem.cells p := by
  obtain ⟨ops, align, stack⟩ := mulOperands grants
  have memory := (Crypto.Ed25519.FeMul.ARM64.serial_result (mulEntry square s) ops align stack).1
  have args := mulEntry_args square s
  obtain ⟨permMem, permSP, _, _, _, _, _⟩ :=
    Crypto.Ed25519.FeMul.ARM64.permutation_facts (mulEntry square s)
  have stores (m : Memory) (p : Word) (w : Crypto.X25519.Add.Words) :
      storeWords m p w = writeWords m p (nthWord w) 4 := by
    simp [storeWords, writeWords, nthWord]
  rw [show (mulOutput square s).mem = _ from memory, stores, args.result, stackImage]
  have sameScratch : scratch (runDecoded argumentPermutation (mulEntry square s)) = scratch s := by
    rw [scratch, scratch, permSP, args.stack]
  rw [sameScratch, permMem, args.memory]
  exact (writeWords_outside _ _ _ _ _ awayResult).trans
    (writeWords_outside _ _ _ _ _ awayScratch)

end

set_option maxRecDepth 8192 in
theorem mulOutput_replays (square : Bool) (base : Word) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (mulArgPC square))
    (live : s.status = .Running) (caller : (powerProgram base).CodeLoaded s.mem)
    (child : (Crypto.Ed25519.FeMul.ARM64.image (base + BitVec.ofNat 64 multiplierOffset)).CodeLoaded s.mem)
    (grants : MulGrants square s) :
    (∃ events, Replay (powerProgram base) s (mulArgs square) events (mulSite square s)) ∧
    BranchPath powerProgram base (mulSite square s) (mulDisp square) ∧
    (∃ events, Replay (Crypto.Ed25519.FeMul.ARM64.image (base + BitVec.ofNat 64 multiplierOffset))
      (mulEntry square s) Crypto.Ed25519.FeMul.ARM64.program events (mulOutput square s)) ∧
    (mulOutput square s).pc = base + BitVec.ofNat 64 (mulCallPC square + 4) := by
  have preserves : (mulSite square s).mem = s.mem ∧ (mulSite square s).status = s.status ∧
      (mulSite square s).pc = s.pc + 12#64 := by
    cases square
    · change (runDecoded powerProductArgs s).mem = _ ∧ (runDecoded powerProductArgs s).status = _ ∧ (runDecoded powerProductArgs s).pc = _
      refine ⟨?_, ?_, ?_⟩ <;> unfold runDecoded powerProductArgs <;> try rfl
      change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
      simp only [BitVec.add_assoc]
      rfl
    · change (runDecoded powerSquareArgs s).mem = _ ∧ (runDecoded powerSquareArgs s).status = _ ∧ (runDecoded powerSquareArgs s).pc = _
      refine ⟨?_, ?_, ?_⟩ <;> unfold runDecoded powerSquareArgs <;> try rfl
      change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
      simp only [BitVec.add_assoc]
      rfl
  have sitePC : (mulSite square s).pc = base + BitVec.ofNat 64 (mulCallPC square) := by
    rw [preserves.2.2, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have siteLive := preserves.2.1.trans live
  have front : Crypto.Poly1305.ARM64.checkStraightLine powerProgram (mulArgPC square) (mulArgs square) = true := by
    cases square
    · exact power_decodes.2.2.2.2.2.1
    · exact power_decodes.2.2.1
  have call : Crypto.Poly1305.ARM64.decodeAt powerProgram (mulCallPC square) = some (.bl (mulDisp square)) := by
    cases square
    · exact power_decodes.2.2.2.2.2.2.1
    · exact power_decodes.2.2.2.1
  have fits : mulCallPC square < 2 ^ 64 := by cases square <;> decide
  have branch := linkedBranch_replays instructions base (mulSite square s) (mulCallPC square) (mulDisp square)
    fits call sitePC (preserves.1.symm ▸ caller) siteLive
  have effect := linkedBranch_effect (mulSite square s) (mulDisp square)
  have childPC : (mulEntry square s).pc = base + BitVec.ofNat 64 multiplierOffset := by
    rw [show (mulEntry square s).pc = _ from effect.target, sitePC, BitVec.add_assoc, mulDisp]
    rw [BitVec.add_comm (BitVec.ofNat 64 (mulCallPC square)), BitVec.sub_add_cancel]
  obtain ⟨ops, aligned, localStack⟩ := mulOperands grants
  have args := mulEntry_args square s
  have replay := Crypto.Ed25519.FeMul.ARM64.native_trace childPC (args.live.trans live)
    (args.memory.symm ▸ child) ops aligned localStack
  have control := Crypto.Ed25519.FeMul.ARM64.serial_result (mulEntry square s) ops aligned localStack
  dsimp only at control
  refine ⟨fragment_replay front pc caller siteLive, branch, replay, ?_⟩
  rw [show (mulOutput square s).pc = _ from control.2.2.1, show (mulEntry square s).readReg64 .lr = _ from effect.link, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]

end Crypto.Ed25519.FePow.ARM64
