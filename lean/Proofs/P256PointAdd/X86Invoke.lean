import Proofs.P256PointAdd.X86Finish

namespace Crypto.P256.PointAdd.X86_64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.HMACSHA256.X86_64 (restored_stack_and_link)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

def residues (p : Point Montgomery) : Point Nat := ⟨p.x.raw.val, p.y.raw.val, p.z.raw.val⟩

private theorem returned_zero {base : Val} {a : Authority} {indices : List CallIndex} {s t : Cpu}
    (run : CallSequence base a indices s t) (nonempty : indices ≠ []) : t.regs.get .rax = 0 := by
  induction run with
  | nil => exact False.elim (nonempty rfl)
  | @cons i remaining s t events words entry branch work stack inputs returns modulus body effect tail ih =>
    cases remaining with
    | nil => cases tail; exact effect.status
    | cons => exact ih (by simp)

structure Result (s t : Cpu) (first second : Point Montgomery) : Prop where
  value : pointAt t (s.regs.get .rdx) = residues (reference first second)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  success : t.regs.get .rax = 0
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  restored : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  running : t.ms = none

def invocationTrace (s t : Cpu) : List Event :=
  parentTrace (enter ++ setup) s ++ parentTrace copyInput (openFrame s) ++
    arithmeticTrace (List.finRange 43) (loadPoint s) ++ parentTrace copyOutput t ++ parentTrace leave (storePoint t)

theorem execute_invocation {base : Val} {a : Authority} (s : Cpu) (first second : Point Montgomery) (c : Invocation base a s)
    (raw : pointAt s (s.regs.get .rdi) = residues first)
    (rawSecond : pointAt s (s.regs.get .rsi) = residues second) :
    ∃ t, ArithmeticGrants base a (List.finRange 43) (loadPoint s) ∧
      CallSequence base a (List.finRange 43) (loadPoint s) t ∧ t.rip = base + 1441#64 ∧ t.ms = none ∧
      LinkedReplay (family base) a s (invocationTrace s t) (closeFrame (storePoint t)) ∧
      Result s (closeFrame (storePoint t)) first second := by
  obtain ⟨head, prepared⟩ := prepare_invocation c
  have opened := open_frame_effect s c.live
  have coords := prepared.coordinates.trans raw
  have secondCoords := prepared.secondCoordinates.trans rawSecond
  have firstX : values (loadPoint s) 0 = first.x.raw.val := congrArg Point.x coords
  have firstY : values (loadPoint s) 1 = first.y.raw.val := congrArg Point.y coords
  have firstZ : values (loadPoint s) 2 = first.z.raw.val := congrArg Point.z coords
  have secondX : values (loadPoint s) 3 = second.x.raw.val := congrArg Point.x secondCoords
  have secondY : values (loadPoint s) 4 = second.y.raw.val := congrArg Point.y secondCoords
  have secondZ : values (loadPoint s) 5 = second.z.raw.val := congrArg Point.z secondCoords
  have start : (loadPoint s).rip = base + 271#64 := by
    rw [prepared.copy.second.pc, prepared.copy.first.pc, opened.pc, c.pc]
    change base + 34#64 + 106#64 + 131#64 = base + 271#64
    bv_omega
  have grants := derive_point_grants (loadPoint s) first second start prepared.copy.second.live prepared.work
    firstX firstY firstZ secondX secondY secondZ prepared.coefficient
  obtain ⟨t, arithmetic, body⟩ := execute_calls (List.finRange 43) (loadPoint s) grants
  have result := linked_schedule first second arithmetic firstX firstY firstZ secondX secondY secondZ prepared.coefficient
  have lastIndex : (List.finRange 43).getLast? = some (42 : CallIndex) := by decide +kernel
  have exit := call_exit arithmetic (42 : CallIndex) lastIndex
  have atOutput : t.rip = base + 1441#64 := exit.1
  have full := head.append body
  have executable : CodeAuthority image base a := ⟨c.parentExec.code, c.parentExec.separate⟩
  have geometry := output_geometry c prepared.view arithmetic
  have copy : RCX.Copied copyOut t (storePoint t) 12 := by
    unfold storePoint
    rw [← output_copy_shape]
    exact RCX.copy_prefix _ _ _ (by decide) exit.2 geometry.validSource geometry.validDest geometry.apart
  obtain ⟨_, writes⟩ := output_replay atOutput (full.keeps_code executable c.parentImage) c.parentExec
    (output_grants c prepared.view arithmetic exit.2) copy.live
  have atReturn : (storePoint t).rip = base + 1584#64 := by
    rw [copy.pc, atOutput]
    change base + 1441#64 + 143#64 = base + 1584#64
    bv_omega
  have savedLink := return_link c prepared arithmetic copy
  obtain ⟨_, returns, restored⟩ := return_replay atReturn
    ((full.append (parent_linked writes)).keeps_code executable c.parentImage) c.parentExec
    (return_grants c prepared.view arithmetic copy) copy.live (savedLink.symm ▸ c.returnCanonical)
  have stack : (storePoint t).regs.get .rsp = s.regs.get .rsp - 504#64 :=
    (copy.registers .rsp (by decide)).trans (arithmetic_stack prepared.view arithmetic)
  have saved := restore_slots c.live arithmetic prepared.savedValid prepared.copy copy prepared.geometry
    geometry.validDest prepared.inputSeparate prepared.secondSeparate geometry.savedSeparate geometry.savedSlots geometry.savedScratch
    geometry.savedLink restored
  have finish := restored_stack_and_link (storePoint t) 456#64 7
  have outAddr : t.regs.get .rbx = s.regs.get .rdx := (call_registers arithmetic).2.trans prepared.view.output
  have value := (stored_coordinates t copy).trans result
  rw [outAddr] at value
  have status : (closeFrame (storePoint t)).regs.get .rax = 0 := by
    unfold closeFrame
    rw [restored, Crypto.HMACSHA256.X86_64.restored_status, copy.registers .rax (by decide)]
    exact returned_zero arithmetic (by decide +kernel)
  refine ⟨t, grants, arithmetic, atOutput, exit.2, ?_,
    ⟨?_, ?_, status, saved.2, saved.1, ?_⟩⟩
  · unfold invocationTrace
    rw [← parent_trace writes, ← parent_trace returns]
    change LinkedReplay (family base) a _ _ (Crypto.ChaCha20.X86_64.execute leave (storePoint t))
    simpa only [List.append_assoc] using full.append ((parent_linked writes).append (parent_linked returns))
  · simpa only [pointAt, closeFrame, restored, finish.2.2, residues] using value
  · unfold closeFrame
    rw [restored, finish.1, stack]
    bv_omega
  · unfold closeFrame
    rw [restored, Crypto.HMACSHA256.X86_64.restored_live]
    exact copy.live

end Crypto.P256.PointAdd.X86_64
