import Proofs.Ed25519Hash.ARM64PrefixCopy
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay)

def prefixInstructions : Nat → List Instr
  | 0 => []
  | n + 1 => prefixInstructions n ++ copyBody

theorem prefixInstructions_permitted (n : Nat) :
    (prefixInstructions n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have permitted := checkStraightLine_permitted (wrapper_decodes .unix).2.2.1
    simp [prefixInstructions, ih, permitted]

theorem prefixInstructions_count (n : Nat) : (prefixInstructions n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixInstructions, ih, copyBody, Nat.mul_succ]

theorem copyPrefix_replay (profile : LinkProfile) (base : BitVec 64) (s : State)
    (words n : Nat) (ready : PrefixPlacement s words) (fit : n ≤ words)
    (loaded : (linkedProgram profile base).CodeLoaded s.mem)
    (pc : s.pc = base + 48#64) (running : s.status = .Running) :
    ∃ events : List InstructionObservation,
      Replay (linkedProgram profile base) s (prefixInstructions n) events (copyPrefix s n) ∧
        events.length = 4 * n := by
  induction n with
  | zero => exact ⟨[], .nil _ running, rfl⟩
  | succ n ih =>
    obtain ⟨events, before, _⟩ := ih (by omega)
    let mid := copyPrefix s n
    have shape := prefix_effect s words ready n (by omega)
    have atLoop : mid.pc = base + BitVec.ofNat 64 48 := by
      rw [shape.pc, if_pos (by omega : n < words), pc]
    have text := before.keeps_code (prefixInstructions_permitted _) loaded
    have after := prefix_effect s words ready (n + 1) fit
    have live : (runDecoded copyBody mid).status = .Running := after.status.trans running
    obtain ⟨body, step⟩ := fragment_replay (wrapper_decodes profile).2.2.1 atLoop text live
    have all := before.append step
    exact ⟨events ++ body, all, all.event_count.trans (prefixInstructions_count (n + 1))⟩

open Crypto.ARM64.Imported (instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem copyWord_events (s : State) (grants : WordGrants s) :
    decodedEvents copyBody s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, [⟨false, s.readReg64 .x0, 8⟩]⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, [⟨true, s.readReg64 .x11, 8⟩]⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 12#64, (runDecoded copyBody s).pc, s.sp, s.sp, []⟩] := by
  have r : s.mem.canRead (s.regs.regs 0#5) 8 = true := grants.source
  have w : s.mem.canWrite (s.regs.regs 11#5) 8 = true := grants.dest
  simp (config := {decide := true}) [copyBody, decodedEvents, instructionObservation, dataAccesses,
    runDecoded, execInstWithSvc, execLdr, execStr, execAddSubImm, evalAddSub, evalAddrMode,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, State.setMem, State.setPC, State.setPState,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, BitVec.add_assoc, r, w]
  split <;> rfl

theorem copyPrefix_same_events (s t : State) (words n : Nat)
    (readyS : PrefixPlacement s words) (readyT : PrefixPlacement t words)
    (fit : n ≤ words) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (source : s.readReg64 .x0 = t.readReg64 .x0) (destination : s.readReg64 .x11 = t.readReg64 .x11) :
    decodedEvents (prefixInstructions n) s = decodedEvents (prefixInstructions n) t := by
  have runAppend (a b : List Instr) (u : State) :
      runDecoded (a ++ b) u = runDecoded b (runDecoded a u) := by
    induction a generalizing u with
    | nil => rfl
    | cons i a ih => exact ih (execInstWithSvc noSyscalls i u)
  have endState (u : State) (k : Nat) :
      runDecoded (prefixInstructions k) u = copyPrefix u k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [prefixInstructions, runAppend, ih, copyPrefix]
  have grant (u : State) (ready : PrefixPlacement u words) (k : Nat) (limit : k < words) :
      WordGrants (copyPrefix u k) := by
    have shape := prefix_effect u words ready k (by omega)
    constructor
    · rw [show (copyPrefix u k).readReg64 .x0 = u.readReg64 .x0 + BitVec.ofNat 64 (8*k)
            from shape.sourceReg, shape.memory]
      exact writeWords_canRead _ _ _ _ _ _ (ready.readable k limit)
    · rw [show (copyPrefix u k).readReg64 .x11 = u.readReg64 .x11 + BitVec.ofNat 64 (8*k)
            from shape.destReg, shape.memory, writeWords_canWrite]
      exact ready.writable k limit
  induction n with
  | zero => rfl
  | succ n ih =>
    have within : n < words := by omega
    have a := prefix_effect s words readyS n (by omega)
    have b := prefix_effect t words readyT n (by omega)
    have c := prefix_effect s words readyS (n+1) fit
    have d := prefix_effect t words readyT (n+1) fit
    have heads : (copyPrefix s n).pc = (copyPrefix t n).pc := by rw [a.pc, b.pc, pc]
    have stackEquality : (copyPrefix s n).sp = (copyPrefix t n).sp := by rw [a.stack, b.stack, sp]
    have sources : (copyPrefix s n).readReg64 .x0 = (copyPrefix t n).readReg64 .x0 :=
      a.sourceReg.trans (congrArg (· + BitVec.ofNat 64 (8*n)) source |>.trans b.sourceReg.symm)
    have destinations : (copyPrefix s n).readReg64 .x11 = (copyPrefix t n).readReg64 .x11 :=
      a.destReg.trans (congrArg (· + BitVec.ofNat 64 (8*n)) destination |>.trans b.destReg.symm)
    have ends : (runDecoded copyBody (copyPrefix s n)).pc = (runDecoded copyBody (copyPrefix t n)).pc :=
      c.pc.trans (by rw [pc]; exact d.pc.symm)
    rw [prefixInstructions, decodedEvents_append, decodedEvents_append, endState, endState, ih (by omega),
      copyWord_events _ (grant s readyS n within), copyWord_events _ (grant t readyT n within),
      heads, stackEquality, sources, destinations, ends]

theorem copyPrefix_matched (profile : LinkProfile) (base : BitVec 64) (s t : State)
    (words : Nat) (readyS : PrefixPlacement s words) (readyT : PrefixPlacement t words)
    (loadedS : (linkedProgram profile base).CodeLoaded s.mem)
    (loadedT : (linkedProgram profile base).CodeLoaded t.mem)
    (pcS : s.pc = base + 48#64) (pcT : t.pc = base + 48#64)
    (runningS : s.status = .Running) (runningT : t.status = .Running)
    (sp : s.sp = t.sp) (source : s.readReg64 .x0 = t.readReg64 .x0)
    (destination : s.readReg64 .x11 = t.readReg64 .x11) :
    ∃ events : List InstructionObservation,
      Replay (linkedProgram profile base) s (prefixInstructions words) events (copyPrefix s words) ∧
      Replay (linkedProgram profile base) t (prefixInstructions words) events (copyPrefix t words) := by
  obtain ⟨events, left, _⟩ := copyPrefix_replay profile base s words words readyS le_rfl loadedS pcS runningS
  obtain ⟨other, right, _⟩ := copyPrefix_replay profile base t words words readyT le_rfl loadedT pcT runningT
  have same := copyPrefix_same_events s t words words readyS readyT le_rfl (pcS.trans pcT.symm)
    sp source destination
  exact ⟨events, left, left.decoded_events.trans (same.trans right.decoded_events.symm) ▸ right⟩

end Crypto.Ed25519.Hash.ARM64
