import Proofs.BlsFastAggregateVerifyCached.ARMShift

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Shift

open Crypto.Baseline (Address)
open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.BlsAggregateKeys.ARM64 (copied Copied repeatPair transferTrace transfer_public copy_prefix copyPair subOne pairSource pairTarget Copying)

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (copyWords)

theorem shift_sites :
    checkStraightLine program 552 copyStart = true ∧
    checkStraightLine program 564 repeatPair = true := by decide +kernel

theorem segment {base : Address} {s : State} {off : Nat} {ops : List Instr}
    (decoded : checkStraightLine program off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, native⟩ := fragment_replay decoded pc loaded live
  exact native.decoded_events ▸ replay_linked (imageAt := imageAt base) (routine := .wrapper) native
    (checkStraightLine_permitted decoded)

theorem transfer_path (base : Address) (s : State)
    (code : (imageAt base .wrapper).CodeLoaded s.mem) (pc : s.pc = base + 564#64)
    (live : s.status = .Running)
    (proved : ∀ i ≤ 9, Copied s (copied s i) i) (n : Nat) (bound : n ≤ 9) :
    LinkedExecution (imageAt base) s (transferTrace s n) (copied s n) := by
  induction n with
  | zero => exact .nil _ live
  | succ n ih =>
    have path := ih (by omega)
    have atLoop : (copied s n).pc = base + 564#64 := by
      rw [(proved n (by omega)).pc,if_neg (by omega : n ≠ 9),pc]
    have ready := (proved (n+1) bound).live.trans live
    exact path.append (segment shift_sites.2 atLoop (path.keeps_code code) ready)


theorem move_path (s : State) (base : Address)
    (code : (imageAt base .wrapper).CodeLoaded s.mem) (pc : s.pc = base+552#64)
    (live : s.status = .Running) (proof : Copying (moving s)) :
    LinkedExecution (imageAt base) s (moveTrace s) (moved s) := by
  obtain ⟨_,_,_,site,_,_,ok,_⟩ := vector_start s
  have start := segment shift_sites.1 pc code (ok.trans live)
  have atLoop : (moving s).pc = base + 564#64 := by rw [moving,site,pc,BitVec.add_assoc];rfl
  exact start.append (transfer_path base (moving s) (start.keeps_code code) atLoop
    (ok.trans live) proof.proved 9 le_rfl)

theorem move_public (s t : State) (a : Copying (moving s)) (b : Copying (moving t))
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    moveTrace s = moveTrace t ∧ (moveTrace s).length = 39 := by
  obtain ⟨xs,xd,_,xp,xsp,_⟩ := vector_start s
  obtain ⟨ys,yd,_,yp,ysp,_⟩ := vector_start t
  have start : decodedEvents copyStart s = decodedEvents copyStart t := by
    simp [copyStart,decodedEvents,instructionObservation,dataAccesses,Crypto.Poly1305.ARM64.addImm,
      execInstWithSvc,execAddSubImm,evalAddSub,State.writeReg,State.writeReg64,State.advancePC,
      execMoveWide,pc,sp]
  obtain ⟨eq,len⟩ := transfer_public _ _ a b (by rw [moving,moving,xp,yp,pc])
    (by rw [moving,moving,xsp,ysp,sp]) (by rw [moving,moving,xs,ys,sp]) (by rw [moving,moving,xd,yd,sp]) 9 le_rfl
  unfold moveTrace
  rw [List.length_append,len,eq,start]
  exact ⟨rfl,rfl⟩

#print axioms shift_sites
#print axioms segment
#print axioms transfer_path
#print axioms move_path
#print axioms move_public

end Crypto.BlsFastAggregateVerifyCached.ARM64.Shift
