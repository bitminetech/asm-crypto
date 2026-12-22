import Proofs.P256PointAdd.RISCVFinish
import Proofs.P256PointAdd.RISCVTrace

namespace Crypto.P256.PointAdd.RISCV64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (observations callerEnter callerLeave)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

def residues (p : Point Montgomery) : Point Nat := ⟨p.x.raw.val, p.y.raw.val, p.z.raw.val⟩

structure Result (s t : CPU) (first second : Point Montgomery) : Prop where
  value : pointAt t (s.reg 12#5) = residues (reference first second)
  stack : t.reg 2#5 = s.reg 2#5
  success : t.reg 10 = 0
  returns : t.pc = s.reg 1#5
  restored : ∀ i : Fin 13, t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register

private theorem returned_zero {base : Crypto.RISCV64.Addr} {indices : List CallIndex} {s t : CPU}
    (run : CallSequence base indices s t) (nonempty : indices ≠ []) : t.reg 10 = 0 := by
  induction run with
  | nil => exact False.elim (nonempty rfl)
  | @cons i remaining s t trace body words entry work stack modulus head leaf effect observed tail ih =>
    cases remaining with
    | nil => cases tail; exact effect.success
    | cons => exact ih (by simp)

open Crypto.Poly1305.RISCV64 (reloadedFrame reloadSlot)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.RISCV64 (reg_put reg_advance)

private theorem frame_status (s : CPU) : (reloadedFrame 448 s).reg 10 = s.reg 10 := by
  simp (config := {decide := true}) [reloadedFrame, frameSlots, reloadSlot, reg_put, reg_advance]

private theorem close_status (s : CPU) : (closeFrame s).reg 10 = s.reg 10 := by
  refine Eq.trans ?_ (frame_status s)
  rw [closeFrame, leave_code_effect, Crypto.Poly1305.RISCV64.caller_leave_execution]
  generalize reloadedFrame 448 s = frame
  change ((frame.advance 2).put 2 (frame.reg 2 + BitVec.ofNat 64 (448 + 112))).reg 10 = _
  rw [reg_put, if_neg (by decide), if_neg (by decide), reg_advance]

def invocationTrace (s t : CPU) : List (List Access) :=
  observations (enterCode ++ setup) s ++ observations inputCopies (openFrame s) ++
    arithmeticTrace (List.finRange 43) (loadPoint s) ++ observations outputCopies t ++
    observations leaveCode (storePoint t)

theorem execute_invocation {base : Addr} (s : CPU) (first second : Point Montgomery) (c : Invocation base s)
    (raw : pointAt s (s.reg 10#5) = residues first) (rawSecond : pointAt s (s.reg 11#5) = residues second) (link : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5) :
    ∃ t, CallSequence base (List.finRange 43) (loadPoint s) t ∧
      t.pc = base + 718#64 ∧ Native base s (invocationTrace s t) (closeFrame (storePoint t)) ∧ Result s (closeFrame (storePoint t)) first second := by
  obtain ⟨initial, copied, opens, loads, prepared⟩ := prepare_invocation c
  have start := open_frame_effect s
  have destApart : (destination copySecond (openFrame s)).Disjoint (destination copyIn (openFrame s)) := by
    rw [second_destination, input_destination]
    intro p both
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid
      (by decide : 32 + 96 ≤ 128) (by change _ ≤ 592; decide) p ⟨both.2, both.1⟩
  have srcApart : (destination copyIn (openFrame s)).Disjoint (source copySecond (openFrame s)) := by
    rw [input_destination, second_source]
    exact Crypto.HMACSHA256.disjoint_subsets c.stackSecond
      (Crypto.HMACSHA256.regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 592; decide))
      (fun _ h => h)
  have loaded := loaded_coordinates s prepared.inCopy prepared.geometry destApart srcApart
  have coords := loaded.1.trans (prepared.inputPreserved.trans raw)
  have secondCoords := loaded.2.trans (prepared.secondPreserved.trans rawSecond)
  have firstX : values (loadPoint s) 0 = first.x.raw.val := congrArg Point.x coords
  have firstY : values (loadPoint s) 1 = first.y.raw.val := congrArg Point.y coords
  have firstZ : values (loadPoint s) 2 = first.z.raw.val := congrArg Point.z coords
  have secondX : values (loadPoint s) 3 = second.x.raw.val := congrArg Point.x secondCoords
  have secondY : values (loadPoint s) 4 = second.y.raw.val := congrArg Point.y secondCoords
  have secondZ : values (loadPoint s) 5 = second.z.raw.val := congrArg Point.z secondCoords
  have coefficientReady : values (loadPoint s) 14 = coefficient.raw.val := by
    unfold values argumentAddress
    rw [if_pos (by decide)]
    have addr : (loadPoint s).reg 26 = (tableAt base).base + 272#64 := prepared.work.curve
    rw [addr]
    exact prepared.work.coefficientWord
  have pc : (loadPoint s).pc = base + 202#64 := by
    rw [prepared.inCopy.second.pc, prepared.inCopy.first.pc, start.pc, c.pc]
    change base + 58#64 + 72#64 + 72#64 = base + 202#64
    bv_omega
  obtain ⟨t, arithmetic, atEnd, future, result⟩ :=
    execute_arithmetic (loadPoint s) first second pc (workspace_resources c prepared.work) firstX firstY firstZ secondX secondY secondZ coefficientReady
  have geometry := output_geometry c prepared.work arithmetic
  obtain ⟨write, restore⟩ := output_grants c prepared.work arithmetic
  obtain ⟨outEvents, finalEvents, writes, returns⟩ :=
    store_path atEnd future write restore geometry.validSource geometry.validDest geometry.apart
  have stored := store_point_effect t geometry.validSource geometry.validDest geometry.apart
  have saved := slots_restored arithmetic prepared.saveValid prepared.inCopy stored prepared.geometry
    geometry.validDest prepared.inputSeparate prepared.secondSeparate geometry.savedSeparate geometry.savedSlots geometry.savedScratch
  have exit := close_frame_effect (storePoint t)
  have outputValue := (stored_coordinates t stored).trans result
  have out : t.reg 9#5 = s.reg 12#5 := (call_registers arithmetic).2.trans prepared.work.point
  have stack : (storePoint t).reg 2#5 = s.reg 2#5 - 560#64 :=
    (stored.registers 2 (by decide)).trans (arithmetic_stack prepared.work arithmetic)
  have status := (close_status (storePoint t)).trans ((stored.registers 10 (by decide)).trans (returned_zero arithmetic (by decide +kernel)))
  refine ⟨t, arithmetic, atEnd, ?_, ⟨?_, ?_, status, saved.2.trans link, saved.1⟩⟩
  · unfold invocationTrace
    rw [← opens.observations_eq, ← loads.observations_eq, ← writes.observations_eq, ← returns.observations_eq]
    simp only [List.append_assoc]
    exact (parent_linked opens).append ((parent_linked loads).append
      ((arithmetic_replay_trace arithmetic).append ((parent_linked writes).append (parent_linked returns))))
  · rw [out] at outputValue
    simpa only [pointAt, exit.2.2, residues] using outputValue
  · rw [exit.1, stack]
    bv_omega

end Crypto.P256.PointAdd.RISCV64
