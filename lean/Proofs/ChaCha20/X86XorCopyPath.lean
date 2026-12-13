import Proofs.ChaCha20.X86BlockPath
import Proofs.ChaCha20.X86XorLoop

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Keccak256.X86_64 (run_live_before)

def linkedDecode (off : Nat) : Option Instr :=
  (decodeAt off).orElse fun _ =>
    if xorOffset ≤ off then Crypto.Keccak256.instructionAt xorCode (off - xorOffset) else none

inductive LinkedPath (base : Val) : Cpu → List Instr → Cpu → Prop where
  | nil (s : Cpu) : LinkedPath base s [] s
  | step {s out : Cpu} {off : Nat} {i : Instr} {tail : List Instr}
      (pc : s.rip = atByte base off) (fits : off < 2 ^ 64)
      (decoded : linkedDecode off = some i)
      (rest : LinkedPath base (X86.step i s) tail out) : LinkedPath base s (i :: tail) out

theorem LinkedPath.append {base : Val} {s t u : Cpu} {a b : List Instr}
    (first : LinkedPath base s a t) (rest : LinkedPath base t b u) : LinkedPath base s (a ++ b) u := by
  induction first with
  | nil => exact rest
  | step pc fits decoded _ ih => exact .step pc fits decoded (ih rest)

theorem AddressPath.linked {base : Val} {s t : Cpu} {code : List Instr}
    (path : AddressPath base s code t) : LinkedPath base s code t := by
  induction path with
  | nil => exact .nil _
  | step pc fits decoded _ ih => exact .step pc fits (by simp [linkedDecode, decoded]) ih

private def linkedLinear (op : Op) : Bool :=
  match op with
  | .movx .. | .bin .test .. => true
  | _ => linear op

set_option maxRecDepth 8192 in
private theorem linked_linear_pc (i : Instr) (s : Cpu) (known : linkedLinear i.op = true)
    (live : (step i s).ms = none) : (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  rcases i with ⟨op, len⟩
  cases op <;> try exact linear_pc _ _ known live
  case bin kind width dst src =>
    cases kind <;> try exact linear_pc _ _ known live
    have sLive := Crypto.Keccak256.X86_64.step_live_before _ _ live
    simp only [step, Cpu.stopped, sLive, Option.isSome_none, Bool.false_eq_true, if_false] at live ⊢
    repeat' split at live
    all_goals simp_all [Cpu.setRip, Cpu.halt, Cpu.undefBit, Cpu.setFlags]
  case movx mode size small dst src =>
    have sLive := Crypto.Keccak256.X86_64.step_live_before _ _ live
    simp only [step, Cpu.stopped, sLive, Option.isSome_none, Bool.false_eq_true, if_false] at live ⊢
    repeat' split at live
    all_goals simp_all [Cpu.setRip, Cpu.halt]

def linkedFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail => (decide (linkedDecode off = some i ∧ off < 2 ^ 64) &&
      (tail.isEmpty || linkedLinear i.op)) && linkedFragment (off + i.len) tail

theorem linked_fragment {base : Val} {off : Nat} {code : List Instr} {s : Cpu}
    (checked : linkedFragment off code = true) (pc : s.rip = atByte base off) (ok : (execute code s).ms = none) :
    LinkedPath base s code (execute code s) := by
  induction code generalizing off s with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [linkedFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    refine .step pc checked.1.1.2 checked.1.1.1 ?_
    cases tail with
    | nil => exact .nil _
    | cons j tail =>
      have live := run_live_before (j :: tail) (step i s) ok
      have goes := linked_linear_pc i s checked.1.2 live
      rw [pc] at goes
      change (step i s).rip = atByte (atByte base off) i.len at goes
      rw [atByte_add] at goes
      exact ih checked.2 goes ok

def CopyWidth.startOffset : CopyWidth → Nat
  | .word => xorBodyOffset + 0x48
  | .byte => xorBodyOffset + 0x6f

def CopyWidth.cycle (w : CopyWidth) : List Instr := w.copy ++ w.control

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private theorem local_cycle (w : CopyWidth) : linkedFragment w.startOffset w.cycle = true := by
  cases w <;> decide +kernel

def copyPath (w : CopyWidth) : Nat → List Instr
  | 0 => []
  | n + 1 => w.cycle ++ copyPath w n

private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by simp only [execute, List.foldl_append]

private theorem live_ms {s : Cpu} (h : s.stopped = false) : s.ms = none :=
  Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

attribute [local irreducible] execute runCopy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem copy_path {base : Val} (w : CopyWidth) (n : Nat) (s : Cpu)
    (atLoop : s.rip = atByte base w.startOffset) (entry : CopyEntry w n s) :
    LinkedPath base s (copyPath w n) (runCopy w n s) := by
  induction n generalizing s with
  | zero => rw [copyPath, runCopy]; exact .nil _
  | succ n ih =>
    let copied := execute w.copy s
    let next := execute w.control copied
    obtain ⟨_, pc, live, preserved⟩ := copy_step w s entry.live
    change copied.rip = s.rip + 13#64 at pc
    have branch : copied.rip - 13#64 = s.rip := by rw [pc, BitVec.add_sub_cancel]
    have control : CopyControl w copied next := copy_control w copied live (by rw [branch]; exact entry.pc)
    have nextCode : execute w.cycle s = next := by rw [CopyWidth.cycle, execute_append]
    have chain := linked_fragment (local_cycle w) atLoop (by rw [nextCode]; exact live_ms control.live)
    rw [nextCode] at chain
    have keep (r : GPR) (hr : r ≠ .rcx) (ha : r ≠ .rax) := (control.preserved r hr).trans (preserved r ha)
    have offset : copyIndex next = copyIndex s + BitVec.ofNat 64 w.bytes := by
      rw [control.index]
      exact congrArg (· + BitVec.ofNat 64 w.bytes) (preserved .rcx (by decide))
    have index : (copyIndex next).toNat = (copyIndex s).toNat + w.bytes := by
      have fits := (w.limit s).isLt
      have total := entry.limit
      rw [Nat.mul_succ] at total
      rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : w.bytes < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have limitCopied : w.limit copied = w.limit s := by
      cases w
      · rfl
      · exact preserved .r15 (by decide)
    have limitNext : w.limit next = w.limit s := by
      cases w
      · rfl
      · exact keep .r15 (by decide) (by decide)
    rw [copyPath, runCopy]
    cases n with
    | zero => rw [copyPath, List.append_nil, runCopy]; exact chain
    | succ k =>
      have positive : 0 < w.bytes := by cases w <;> decide
      have more : (copyIndex next).toNat < (w.limit copied).toNat := by
        rw [index, limitCopied, entry.limit, Nat.mul_succ w.bytes (k + 1)]
        change (copyIndex s).toNat + w.bytes <
          (copyIndex s).toNat + (w.bytes * k.succ + w.bytes)
        have room := Nat.mul_pos positive (Nat.zero_lt_succ k)
        omega
      have nextPC : next.rip = s.rip := by rw [control.pc, if_pos more, branch]
      have src : source next = atByte (source s) w.bytes := by
        simp only [source, atByte, copyIndex] at offset ⊢
        rw [offset, keep .r13 (by decide) (by decide), BitVec.add_assoc]
      have dst : target next = atByte (target s) w.bytes := by
        simp only [target, atByte, copyIndex] at offset ⊢
        rw [offset, keep .r14 (by decide) (by decide), BitVec.add_assoc]
      have buf : scratch next = atByte (scratch s) w.bytes := by
        simp only [scratch, atByte, copyIndex] at offset ⊢
        rw [offset, keep .rsp (by decide) (by decide), BitVec.add_assoc]
      have setup : CopyEntry w (k + 1) next := by
        refine ⟨control.live, by rw [nextPC]; exact entry.pc, ?_, ?_, ?_⟩
        · rw [limitNext, index, entry.limit, Nat.mul_succ w.bytes (k + 1)]
          omega
        · intro i hi j hj
          rw [src, dst, atByte_add, atByte_add]
          apply entry.sourceSeparate <;> rw [Nat.mul_succ] <;> omega
        · intro i hi j hj
          rw [buf, dst, atByte_add, atByte_add]
          apply entry.scratchSeparate <;> rw [Nat.mul_succ] <;> omega
      exact chain.append (ih next (nextPC.trans atLoop) setup)

end Crypto.ChaCha20.X86_64
