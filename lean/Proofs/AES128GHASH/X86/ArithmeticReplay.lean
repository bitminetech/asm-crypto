import Proofs.AES128GHASH.X86.Multiply
import Proofs.AES128GHASH.X86.Linked
import Proofs.Poly1305.X86Fragments

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (DataByte Event ScalarLeaf)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

private theorem body_form (i : BodyInstruction) : LocalForm i.encoded := by
  cases i with
  | move d src => exact .common (.scalar ⟨.mov .q (.reg d) (.reg src), rfl⟩)
  | constant d c => exact .common (.scalar ⟨.mov .q (.reg d) (.imm c), rfl⟩)
  | band d src => exact .common (.scalar ⟨.bin .and .q (.reg d) (.reg src), rfl⟩)
  | bxor d src => exact .common (.scalar ⟨.bin .xor .q (.reg d) (.reg src), rfl⟩)
  | andOne => exact .common (.scalar ⟨.bin .and .d (.reg .rax) (.imm 1), rfl⟩)
  | sar63 => exact .sar rfl
  | neg => exact .neg rfl
  | shl1 => exact .common (.scalar ⟨.shl .q (.reg .r9) 1, rfl⟩)
  | shr1 => exact .common (.scalar ⟨.shr .q (.reg .r14) 1, rfl⟩)
  | shld1 => exact .shld rfl
  | shrd1 => exact .shrd rfl

theorem body_accesses (i : BodyInstruction) (s : Cpu) : accesses s i.encoded = some [] := by
  cases i <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
theorem body_direction (i : BodyInstruction) (s : Cpu) (live : s.ms = none) :
    (X86.step i.encoded s).flags.df = s.flags.df := by
  have one : Flags.shiftCount .q (1#8) = 1 := by decide
  have sixtyThree : Flags.shiftCount .q (63#8) = 63 := by decide
  cases i <;>
    simp (config := {decide := true}) [BodyInstruction.encoded, X86.step, Cpu.stopped, live,
      Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm, dshiftEncodable, dshiftMemUndefined,
      one, sixtyThree, Flags.dshiftRes, Flags.subResult, Value.trunc_q, Size.bits, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Flags.logic, Flags.fromResult, Flags.neg, Flags.sub] <;> rfl

private def checkBody : Nat → List BodyInstruction → Bool
  | _, [] => true
  | off, i :: rest =>
    decide (decodeAt off = some i.encoded ∧ off + i.encoded.len ≤ byteLength imageBytes ∧ off < 2 ^ 64) &&
      checkBody (off + i.encoded.len) rest

private theorem body_checked : checkBody 0x87 bodyInstructions = true := by decide +kernel

theorem code_fetch_grant {base : Val} {s : Cpu} {auth : Authority} {i : Instr} {off : Nat}
    (code : CodeAuthority imageBytes base auth) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fit : off + i.len ≤ byteLength imageBytes) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ auth.executable p := by
  intro p h
  obtain ⟨j, within, address⟩ := h
  change j < i.len at within
  rw [address, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact code.code (off + j) (by omega)

private theorem replay_body_of_check {base : Val} {s : Cpu} {auth : Authority} {off : Nat}
    {ops : List BodyInstruction} (checked : checkBody off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded base s)
    (code : CodeAuthority imageBytes base auth) (live : s.ms = none) (df : s.flags.df = false) :
    ∃ events, Replay base auth s (ops.map BodyInstruction.encoded) events (run ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _⟩
  | cons op rest ih =>
    simp only [checkBody, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨parsed, fit, bound⟩, remains⟩ := checked
    have fetched := fetch_loaded image pc bound parsed
    have permitted : PermittedAccesses auth s op.encoded [] :=
      ⟨code_fetch_grant code pc fit, fun _ none => List.not_mem_nil none |>.elim⟩
    let after := X86.step op.encoded s
    obtain ⟨_, mem, running, moved⟩ := op.step_effect s live
    have sameMem : after.mem = s.mem := mem
    have loadedAfter : loaded base after := by unfold loaded; rw [sameMem]; exact image
    have next : after.rip = base + BitVec.ofNat 64 (off + op.encoded.len) := by
      rw [show after.rip = _ from moved, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have direction : after.flags.df = false := (body_direction op s live).trans df
    obtain ⟨events, rest⟩ := ih remains next loadedAfter running direction
    exact ⟨_, .step live df fetched (body_form op) (body_accesses op s) permitted rest⟩

theorem replay_body {base : Val} {s : Cpu} {auth : Authority}
    (pc : s.rip = base + 0x87#64) (image : loaded base s)
    (code : CodeAuthority imageBytes base auth) (live : s.ms = none) (df : s.flags.df = false) :
    ∃ events, Replay base auth s (bodyInstructions.map BodyInstruction.encoded) events (run bodyInstructions s) :=
  replay_body_of_check body_checked pc image code live df

def bodyTrace : List BodyInstruction → Val → List Event
  | [], _ => []
  | i :: rest, pc => (pc, i.encoded, []) ::
      bodyTrace rest (pc + BitVec.ofNat 64 i.encoded.len)

theorem replay_body_trace {base : Val} {s out : Cpu} {auth : Authority}
    {ops : List BodyInstruction} {events : List Event}
    (path : Replay base auth s (ops.map BodyInstruction.encoded) events out) :
    events = bodyTrace ops s.rip := by
  induction ops generalizing s out events with
  | nil => cases path; rfl
  | cons op rest ih =>
    cases path with
    | step active _ _ _ observed _ later =>
      have empty := Option.some.inj (observed.symm.trans (body_accesses op s))
      subst_vars
      have pc := (op.step_effect s active).2.2.2
      have trace := ih later
      simp only [bodyTrace, trace, pc]

#print axioms replay_body_trace
#print axioms replay_body
end AES128GHASH.X86_64
