import Proofs.P256PointDouble.RISCVFramePath

namespace Crypto.P256.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Replay loaded CodeGrants DataGrants callerEnter callerLeave)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

theorem call_registers {base : Addr} {indices : List CallIndex} {s t : CPU}
    (run : CallSequence base indices s t) :
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 := by
  induction run with
  | nil => exact ⟨rfl, rfl⟩
  | cons entry _ _ _ _ _ effect _ _ ih =>
    exact ⟨ih.1.trans (effect.stack.trans entry.stack), ih.2.trans (effect.output.trans entry.parentOutput)⟩

def pointAt (s : CPU) (p : Addr) : Point Nat :=
  ⟨(readLimbs s.mem p).value, (readLimbs s.mem (p + 32#64)).value,
    (readLimbs s.mem (p + 64#64)).value⟩

theorem loaded_coordinates (s : CPU)
    (copy : Copied copyIn (openFrame s) (loadPoint s) 12) :
    (⟨values (loadPoint s) 0, values (loadPoint s) 1, values (loadPoint s) 2⟩ : Point Nat) =
      pointAt (openFrame s) (s.reg 11#5) := by
  have origin : (source copyIn (openFrame s)).base = s.reg 11#5 := by
    change (openFrame s).reg 11 + 0#64 = _
    simpa only [BitVec.add_zero] using (open_frame_effect s).input
  have x := copied_limbs copyIn (openFrame s) (loadPoint s) copy 0
  have y := copied_limbs copyIn (openFrame s) (loadPoint s) copy 1
  have z := copied_limbs copyIn (openFrame s) (loadPoint s) copy 2
  rw [origin] at x y z
  unfold pointAt values
  have x' : readLimbs (loadPoint s).mem (argumentAddress (loadPoint s) 0) =
      readLimbs (openFrame s).mem (s.reg 11#5) := by
    simpa [destination, copyIn, argumentAddress] using x
  have y' : readLimbs (loadPoint s).mem (argumentAddress (loadPoint s) 1) =
      readLimbs (openFrame s).mem (s.reg 11#5 + 32#64) := by
    simpa [destination, copyIn, argumentAddress] using y
  have z' : readLimbs (loadPoint s).mem (argumentAddress (loadPoint s) 2) =
      readLimbs (openFrame s).mem (s.reg 11#5 + 64#64) := by
    simpa [destination, copyIn, argumentAddress] using z
  rw [x', y', z']

theorem stored_coordinates (s : CPU)
    (copy : Copied copyOut s (storePoint s) 12) :
    pointAt (storePoint s) (s.reg 9#5) = finish (values s) := by
  have kept := copy.registers 9 (by decide)
  have out : (destination copyOut (storePoint s)).base = s.reg 9#5 := by
    change (storePoint s).reg 9 + 0#64 = _
    simpa only [BitVec.add_zero] using kept
  have x := copied_limbs copyOut s (storePoint s) copy 0
  have y := copied_limbs copyOut s (storePoint s) copy 1
  have z := copied_limbs copyOut s (storePoint s) copy 2
  rw [out] at x y z
  unfold pointAt finish values
  have x' : readLimbs (storePoint s).mem (s.reg 9#5) = readLimbs s.mem (argumentAddress s 7) := by
    simpa [source, copyOut, argumentAddress, BitVec.add_assoc] using x
  have y' : readLimbs (storePoint s).mem (s.reg 9#5 + 32#64) = readLimbs s.mem (argumentAddress s 8) := by
    simpa [source, copyOut, argumentAddress, BitVec.add_assoc] using y
  have z' : readLimbs (storePoint s).mem (s.reg 9#5 + 64#64) = readLimbs s.mem (argumentAddress s 9) := by
    simpa [source, copyOut, argumentAddress, BitVec.add_assoc] using z
  rw [x', y', z']

/-- Compose the decoded parent entry, all arithmetic children, the result stores,
    and the decoded return. The arithmetic and copy regions are supplied explicitly
    at the corresponding machine states. -/
theorem execute_with_frame_grants {base : Addr} (s : CPU) (p : Point Montgomery)
    (start : s.pc = base) (code : loaded image base s) (exec : CodeGrants image base s)
    (save : DataGrants (callerEnter 320 ++ setup) s)
    (copyInGrant : DataGrants inputCopies (openFrame s))
    (inputValid : (source copyIn (openFrame s)).Valid)
    (inputLocal : (destination copyIn (openFrame s)).Valid)
    (inputApart : (destination copyIn (openFrame s)).Disjoint (source copyIn (openFrame s)))
    (work : Resources base (loadPoint s))
    (x : values (loadPoint s) 0 = p.x.raw.val)
    (y : values (loadPoint s) 1 = p.y.raw.val)
    (z : values (loadPoint s) 2 = p.z.raw.val)
    (b : values (loadPoint s) 10 = coefficient.raw.val)
    (output : ∀ t, CallSequence base (List.finRange 34) (loadPoint s) t →
      DataGrants outputCopies t ∧ DataGrants (callerLeave 320) (storePoint t) ∧
      (source copyOut t).Valid ∧ (destination copyOut t).Valid ∧
      (destination copyOut t).Disjoint (source copyOut t)) :
    ∃ t saveEvents copyEvents writeEvents restoreEvents,
      Replay image base s (callerEnter 320 ++ setup) saveEvents (openFrame s) ∧
      Replay image base (openFrame s) inputCopies copyEvents (loadPoint s) ∧
      CallSequence base (List.finRange 34) (loadPoint s) t ∧
      Replay image base t outputCopies writeEvents (storePoint t) ∧
      Replay image base (storePoint t) (callerLeave 320) restoreEvents (closeFrame (storePoint t)) ∧
      (closeFrame (storePoint t)).reg 2#5 = s.reg 2#5 ∧
      pointAt (closeFrame (storePoint t)) (s.reg 10#5) =
        ⟨(reference p).x.raw.val, (reference p).y.raw.val, (reference p).z.raw.val⟩ := by
  obtain ⟨first, second, opened, copied⟩ := load_path start code exec save copyInGrant
  have initial := load_point_effect s inputValid inputLocal inputApart
  have localsPC : (loadPoint s).pc = base + 118#64 := by
    rw [initial.pc, (open_frame_effect s).pc, start]
    change base + 46#64 + 72#64 = base + 118#64
    bv_omega
  obtain ⟨t, ran, exit, future, result⟩ := execute_arithmetic (loadPoint s) p localsPC work x y z b
  obtain ⟨write, restore, src, dst, apart⟩ := output t ran
  obtain ⟨third, fourth, copiedOut, returned⟩ := store_path exit future write restore src dst apart
  have store := store_point_effect t src dst apart
  have callReg := call_registers ran
  have outAddr : t.reg 9#5 = s.reg 10#5 := callReg.2.trans
    ((initial.registers 9 (by decide)).trans (open_frame_effect s).output)
  have lastStack : (storePoint t).reg 2#5 = s.reg 2#5 - 432#64 := (store.registers 2 (by decide)).trans
    (callReg.1.trans ((initial.registers 2 (by decide)).trans (open_frame_effect s).stack))
  have finish := close_frame_effect (storePoint t)
  refine ⟨t, first, second, third, fourth, opened, copied, ran, copiedOut, returned, ?_, ?_⟩
  · rw [finish.1, lastStack]
    bv_omega
  · have coordinate := (stored_coordinates t store).trans result
    rw [outAddr] at coordinate
    simpa only [pointAt, finish.2.2] using coordinate

end Crypto.P256.PointDouble.RISCV64
