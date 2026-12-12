import Proofs.X25519Mul.X86Public
import Proofs.KzgFrInverse.X86Linked
import Proofs.X25519Invert.X86Fragments

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants loaded localAccesses operationChecked operation_checked
  execute_live_before)
open Crypto.X25519.Invert.X86_64 (shiftByCL testLowBit shift_data test_data)

def checkedBranch (i : Instr) : Bool :=
  match i with
  | ⟨.jcc _ _, 2⟩ | ⟨.jmp (.rel _), 2⟩ | ⟨.call (.rel _), 5⟩ => true
  | _ => false

private theorem branch_form {s : Cpu} {i : Instr} {data : List DataAccess}
    (shape : checkedBranch i = true) (seen : localAccesses s i = some data) : LinkedForm s i data := by
  unfold checkedBranch at shape
  split at shape
  · exact .branch _ _ rfl seen
  · exact .jump _ rfl seen
  · exact .directCall _ rfl seen
  · contradiction

def isShift : Instr → Bool
  | ⟨.shift .shr .q (.reg .rax false) .cl, 3⟩ => true
  | _ => false

def isTest : Instr → Bool
  | ⟨.bin .test .b (.reg .rax false) (.imm 1#64), 2⟩ => true
  | _ => false

private theorem shift_eq {i : Instr} (shape : isShift i = true) : i = shiftByCL := by
  unfold isShift at shape
  split at shape <;> first | rfl | contradiction

private theorem test_eq {i : Instr} (shape : isTest i = true) : i = testLowBit := by
  unfold isTest at shape
  split at shape <;> first | rfl | contradiction

def straightForm (i : Instr) : Bool := (isShift i || isTest i) || operationChecked i.op

def straightLine (i : Instr) : Bool :=
  (isShift i || isTest i) || (operationChecked i.op && Crypto.X86_64.linear i)

def Wrapper.checkFragment (r : Wrapper) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (r.decode off = some i ∧ off + i.len ≤ byteLength r.bytes ∧ off < 2 ^ 64) &&
      ((tail.isEmpty && (straightForm i || checkedBranch i)) || straightLine i) &&
      r.checkFragment (off + i.len) tail

private theorem straight_form {s : Cpu} {i : Instr} {data : List DataAccess}
    (ok : straightForm i = true) (seen : localAccesses s i = some data) : LinkedForm s i data := by
  rcases Bool.or_eq_true_iff.mp ok with controls | ordinary
  · rcases Bool.or_eq_true_iff.mp controls with shift | test
    · exact .variableShift (shift_eq shift) seen
    · exact .testByte (test_eq test) seen
  · exact .localInstruction (operation_checked ordinary) seen

private theorem linear_shape {i : Instr} (shape : straightLine i = true) : straightForm i = true := by
  rcases Bool.or_eq_true_iff.mp shape with controls | localCode
  · exact Bool.or_eq_true_iff.mpr (.inl controls)
  · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mp localCode).1)

private theorem sequential_pc {i : Instr} {s : Cpu} (shape : straightLine i = true)
    (live : s.ms = none) (next : (step i s).ms = none) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  rcases Bool.or_eq_true_iff.mp shape with control | ordinary
  · rcases Bool.or_eq_true_iff.mp control with shift | test
    · obtain rfl := shift_eq shift
      exact (shift_data s live).2.1
    · obtain rfl := test_eq test
      exact (test_data s live).2.1
  · obtain ⟨checked, linear⟩ := Bool.and_eq_true_iff.mp ordinary
    exact (operation_checked checked).next_pc live next linear

open Crypto.X25519.Mul.X86_64 (publicEvents)

theorem fragment_replay {base : Val} {access : Authority} {r : Wrapper}
    {s : Cpu} {off : Nat} {ops : List Instr} (check : r.checkFragment off ops = true)
    (pc : s.rip = r.address base + BitVec.ofNat 64 off) (code : loaded r.bytes (r.address base) s)
    (entry : CodeAuthority r.bytes (r.address base) access) (data : DataGrants access ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay base access s (publicEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [Wrapper.checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨decoded, fits, bound⟩, shape⟩, rest⟩ := check
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ access.executable p := by
      intro p seen
      obtain ⟨j, within, rfl⟩ := seen
      change j < i.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have allowed : PermittedAccesses access s i events := ⟨fetchGranted, grants⟩
    have current := execute_live_before (i :: tail) s live
    have fetched : Fetched base s i := .wrapper r (r.fetch_loaded code pc bound decoded)
    cases tail with
    | nil =>
      have last : LinkedForm s i events := by
        simp only [List.isEmpty_nil, Bool.true_and, Bool.or_eq_true] at shape
        rcases shape with (normal | branch) | seq
        · exact straight_form normal observed
        · exact branch_form branch observed
        · exact straight_form (linear_shape seq) observed
      simpa only [publicEvents, observed, Option.getD_some] using
        (LinkedReplay.step current fetched last allowed (.nil _))
    | cons j js =>
      have line : straightLine i = true := by simpa using shape
      have form := straight_form (linear_shape line) observed
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := sequential_pc line current nextLive
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have one : LinkedReplay base access s [(s.rip, i, events)] (step i s) :=
        .step current fetched form allowed (.nil _)
      have replay := ih rest nextPC (one.keeps_code entry code) remaining live
      simpa only [publicEvents, observed, Option.getD_some] using
        (LinkedReplay.step current fetched form allowed replay)

end Crypto.Kzg.FrInverse.X86_64
