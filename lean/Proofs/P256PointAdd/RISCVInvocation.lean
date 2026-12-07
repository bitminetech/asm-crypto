import Proofs.P256PointAdd.RISCVFramePath

namespace Crypto.P256.PointAdd.RISCV64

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

private theorem load_first_limbs (s : CPU) (copy : InputsCopied s) (geometry : InputGeometry s)
    (apart : (destination copySecond (openFrame s)).Disjoint (destination copyIn (openFrame s)))
    (i : Fin 3) :
    readLimbs (loadPoint s).mem ((loadPoint s).reg 2#5 + BitVec.ofNat 64 (32 * i.val)) =
      readLimbs (openFrame s).mem (s.reg 11#5 + BitVec.ofNat 64 (32 * i.val)) := by
  have keep p (hit : (destination copyIn (openFrame s)).Contains p) :
      (loadPoint s).mem.cells p = (loadFirst s).mem.cells p := by
    apply copied_outside copy.second (copy.secondDestination.symm ▸ geometry.secondDestination)
    rw [copy.secondDestination]
    exact fun other => apart p ⟨other, hit⟩
  have stable := Crypto.P256.PointLoad.read_limbs_on geometry.firstDestination (fun p hit => (keep p hit).symm)
    (32 * i.val) (by change _ ≤ 96; omega)
  have copied := copied_limbs copyIn (openFrame s) (loadFirst s) copy.first i
  have addr : (source copyIn (openFrame s)).base = s.reg 11#5 := by
    simpa [source, copyIn] using (open_frame_effect s).input
  have firstStack : (loadFirst s).reg 2#5 = (openFrame s).reg 2#5 := copy.first.registers 2 (by decide)
  have lastStack : (loadPoint s).reg 2#5 = (openFrame s).reg 2#5 := copy.registers 2 (by decide)
  rw [addr] at copied
  have stages : readLimbs (loadPoint s).mem ((openFrame s).reg 2#5 + BitVec.ofNat 64 (32 * i.val)) =
      readLimbs (loadFirst s).mem ((openFrame s).reg 2#5 + BitVec.ofNat 64 (32 * i.val)) := by
    simpa [destination, copyIn] using stable.symm
  rw [lastStack, stages]
  simpa [destination, copyIn, firstStack] using copied

private theorem load_second_limbs (s : CPU) (copy : InputsCopied s) (geometry : InputGeometry s)
    (apart : (destination copyIn (openFrame s)).Disjoint (source copySecond (openFrame s)))
    (i : Fin 3) :
    readLimbs (loadPoint s).mem ((loadPoint s).reg 2#5 + BitVec.ofNat 64 (96 + 32 * i.val)) =
      readLimbs (openFrame s).mem (s.reg 12#5 + BitVec.ofNat 64 (32 * i.val)) := by
  have keep p (hit : (source copySecond (openFrame s)).Contains p) :
      (loadFirst s).mem.cells p = (openFrame s).mem.cells p :=
    copied_outside copy.first geometry.firstDestination (fun other => apart p ⟨other, hit⟩)
  have stable := Crypto.P256.PointLoad.read_limbs_on geometry.secondSource
    (fun p hit => (keep p hit).symm) (32 * i.val) (by change _ ≤ 96; omega)
  have copied := copied_limbs copySecond (loadFirst s) (loadPoint s) copy.second i
  rw [copy.secondSource] at copied
  have addr : (source copySecond (openFrame s)).base = s.reg 12#5 := by
    simpa [source, copySecond] using (open_frame_effect s).second
  have result := copied.trans stable.symm
  rw [addr] at result
  simpa [destination, copySecond, BitVec.ofNat_add, BitVec.add_assoc] using result

theorem loaded_coordinates (s : CPU) (copy : InputsCopied s) (geometry : InputGeometry s)
    (destApart : (destination copySecond (openFrame s)).Disjoint (destination copyIn (openFrame s)))
    (sourceApart : (destination copyIn (openFrame s)).Disjoint (source copySecond (openFrame s))) :
    ((⟨values (loadPoint s) 0, values (loadPoint s) 1, values (loadPoint s) 2⟩ : Point Nat) =
      pointAt (openFrame s) (s.reg 11#5)) ∧
    ((⟨values (loadPoint s) 3, values (loadPoint s) 4, values (loadPoint s) 5⟩ : Point Nat) =
      pointAt (openFrame s) (s.reg 12#5)) := by
  constructor
  · have x := congrArg Words.value (load_first_limbs s copy geometry destApart 0)
    have y := congrArg Words.value (load_first_limbs s copy geometry destApart 1)
    have z := congrArg Words.value (load_first_limbs s copy geometry destApart 2)
    change values (loadPoint s) 0 =
      (readLimbs (openFrame s).mem (s.reg 11#5 + 0#64)).value at x
    change values (loadPoint s) 1 =
      (readLimbs (openFrame s).mem (s.reg 11#5 + 32#64)).value at y
    change values (loadPoint s) 2 =
      (readLimbs (openFrame s).mem (s.reg 11#5 + 64#64)).value at z
    rw [BitVec.add_zero] at x
    unfold pointAt
    rw [x, y, z]
  · have x := congrArg Words.value (load_second_limbs s copy geometry sourceApart 0)
    have y := congrArg Words.value (load_second_limbs s copy geometry sourceApart 1)
    have z := congrArg Words.value (load_second_limbs s copy geometry sourceApart 2)
    change values (loadPoint s) 3 =
      (readLimbs (openFrame s).mem (s.reg 12#5 + 0#64)).value at x
    change values (loadPoint s) 4 =
      (readLimbs (openFrame s).mem (s.reg 12#5 + 32#64)).value at y
    change values (loadPoint s) 5 =
      (readLimbs (openFrame s).mem (s.reg 12#5 + 64#64)).value at z
    rw [BitVec.add_zero] at x
    unfold pointAt
    rw [x, y, z]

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
  have x' : readLimbs (storePoint s).mem (s.reg 9#5) = readLimbs s.mem (argumentAddress s 11) := by
    simpa [source, copyOut, argumentAddress, BitVec.add_assoc] using x
  have y' : readLimbs (storePoint s).mem (s.reg 9#5 + 32#64) = readLimbs s.mem (argumentAddress s 12) := by
    simpa [source, copyOut, argumentAddress, BitVec.add_assoc] using y
  have z' : readLimbs (storePoint s).mem (s.reg 9#5 + 64#64) = readLimbs s.mem (argumentAddress s 13) := by
    simpa [source, copyOut, argumentAddress, BitVec.add_assoc] using z
  rw [x', y', z']

/-- Compose the decoded parent entry, all arithmetic children, the result stores,
    and the decoded return. The arithmetic and copy regions are supplied explicitly
    at the corresponding machine states. -/
theorem execute_with_frame_grants {base : Addr} (s : CPU) (firstPoint secondPoint : Point Montgomery)
    (start : s.pc = base) (code : loaded image base s) (exec : CodeGrants image base s)
    (save : DataGrants (enterCode ++ setup) s)
    (copyInGrant : DataGrants inputCopies (openFrame s))
    (inputGeometry : InputGeometry s)
    (work : Resources base (loadPoint s))
    (firstX : values (loadPoint s) 0 = firstPoint.x.raw.val)
    (firstY : values (loadPoint s) 1 = firstPoint.y.raw.val)
    (firstZ : values (loadPoint s) 2 = firstPoint.z.raw.val)
    (secondX : values (loadPoint s) 3 = secondPoint.x.raw.val)
    (secondY : values (loadPoint s) 4 = secondPoint.y.raw.val)
    (secondZ : values (loadPoint s) 5 = secondPoint.z.raw.val)
    (b : values (loadPoint s) 14 = coefficient.raw.val)
    (output : ∀ t, CallSequence base (List.finRange 43) (loadPoint s) t →
      DataGrants outputCopies t ∧ DataGrants leaveCode (storePoint t) ∧
      (source copyOut t).Valid ∧ (destination copyOut t).Valid ∧
      (destination copyOut t).Disjoint (source copyOut t)) :
    ∃ t saveEvents copyEvents writeEvents restoreEvents,
      Replay image base s (enterCode ++ setup) saveEvents (openFrame s) ∧
      Replay image base (openFrame s) inputCopies copyEvents (loadPoint s) ∧
      CallSequence base (List.finRange 43) (loadPoint s) t ∧
      Replay image base t outputCopies writeEvents (storePoint t) ∧
      Replay image base (storePoint t) leaveCode restoreEvents (closeFrame (storePoint t)) ∧
      (closeFrame (storePoint t)).reg 2#5 = s.reg 2#5 ∧
      pointAt (closeFrame (storePoint t)) (s.reg 10#5) =
        ⟨(reference firstPoint secondPoint).x.raw.val, (reference firstPoint secondPoint).y.raw.val, (reference firstPoint secondPoint).z.raw.val⟩ := by
  obtain ⟨first, second, opened, copied⟩ := load_path start code exec save copyInGrant
  have initial := load_point_effect s inputGeometry
  have localsPC : (loadPoint s).pc = base + 202#64 := by
    rw [initial.second.pc, initial.first.pc, (open_frame_effect s).pc, start]
    change base + 58#64 + 72#64 + 72#64 = base + 202#64
    bv_omega
  obtain ⟨t, ran, exit, future, result⟩ := execute_arithmetic (loadPoint s) firstPoint secondPoint localsPC work firstX firstY firstZ secondX secondY secondZ b
  obtain ⟨write, restore, src, dst, apart⟩ := output t ran
  obtain ⟨third, fourth, copiedOut, returned⟩ := store_path exit future write restore src dst apart
  have store := store_point_effect t src dst apart
  have callReg := call_registers ran
  have outAddr : t.reg 9#5 = s.reg 10#5 := callReg.2.trans
    ((initial.registers 9 (by decide)).trans (open_frame_effect s).output)
  have lastStack : (storePoint t).reg 2#5 = s.reg 2#5 - 560#64 := (store.registers 2 (by decide)).trans
    (callReg.1.trans ((initial.registers 2 (by decide)).trans (open_frame_effect s).stack))
  have finish := close_frame_effect (storePoint t)
  refine ⟨t, first, second, third, fourth, opened, copied, ran, copiedOut, returned, ?_, ?_⟩
  · rw [finish.1, lastStack]
    bv_omega
  · have coordinate := (stored_coordinates t store).trans result
    rw [outAddr] at coordinate
    simpa only [pointAt, finish.2.2] using coordinate

end Crypto.P256.PointAdd.RISCV64
