import Proofs.KzgTrustedSetupOfBytes.X86Bump

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState linear)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority wrapper_form)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def leftShift : Instr := ⟨.shift .shl .q (.reg .rsi) (.imm8 1),3⟩

inductive Arithmetic : Instr → Prop where
  | plain {i} (h : LocalForm i) : Arithmetic i
  | shift : Arithmetic leftShift
  | multiply (dst src : GPR) (k : Val) (len : Nat) :
    Arithmetic ⟨.imulr .q dst (.reg src) (some k),len⟩

def arithmeticFamily (fast : Bool) (base : Val) : Family Unit where
  bytes _ := instructions fast
  decoder _ := decodeChunk
  address _ := base
  form _ := Arithmetic
  observes _ := localAccesses
  observes_overlay _ := localAccesses_overlay
  memory_effect := by
    intro _ i h s m data live obs reads
    cases h with
    | plain form => exact local_memory_effect _ s m data form live obs reads
    | shift =>
      rw [leftShift, step_shift_reg_nonzero _ _ _ _ live (by decide),
        step_shift_reg_nonzero (s := {s with mem := m}) _ _ _ _ live (by decide)]
      exact ⟨.none,fun _ hit => hit.elim,rfl,rfl⟩
    | multiply dst src k len =>
      rw [step_imulr _ _ _ _ live (by decide) rfl,step_imulr _ _ _ _ (by exact live) (by decide) rfl]
      exact ⟨.none,fun _ hit => hit.elim,rfl,rfl⟩
  platform := by
    intro _ i h s live
    cases h with
    | plain form => exact form.platform s live
    | shift =>
      rw [leftShift,step_shift_reg_nonzero _ _ _ _ live (by decide)]
      have keep (a b : Val) (count : Nat) (c o f : Bool) (flags : Flags) :
          (Flags.shiftFlags .shl .q a b count c o f flags).df = flags.df := rfl
      simp [platformState,keep]
    | multiply dst src k len =>
      rw [step_imulr _ _ _ _ live (by decide) rfl]
      rfl

theorem Arithmetic.next {i : Instr} {s : Cpu} (h : Arithmetic i) (live : s.ms = none)
    (after : (step i s).ms = none) (seq : linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases h with
  | plain form => exact form.next_pc live after seq
  | shift =>
    rw [leftShift,step_shift_reg_nonzero _ _ _ _ live (by decide)]
  | multiply dst src k len =>
    rw [step_imulr _ _ _ _ live (by decide) rfl]

theorem Arithmetic.memory {i : Instr} {s : Cpu} (h : Arithmetic i) (live : s.ms = none)
    (empty : localAccesses s i = some []) : (step i s).mem = s.mem := by
  obtain ⟨effect,writes,same,_⟩ := (arithmeticFamily false 0).memory_effect
    (r := ()) (i := i) h s s.mem [] live empty (fun _ _ => rfl)
  rw [same]
  cases effect with
  | none => rfl
  | write sz a v =>
    have w := writes a (by
      refine ⟨0,?_,?_⟩
      · cases sz <;> decide
      · simp)
    obtain ⟨_,bad,_⟩ := w
    cases bad

def located (fast : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt decodeChunk (bytes fast) off = some i ∧ off + i.len ≤ byteLength (bytes fast) ∧ off < 2 ^ 64) &&
        (tail.isEmpty || linear i) && located fast (off + i.len) tail

def log : List Instr → Val → List Event
  | [], _ => []
  | i :: tail, pc => (pc,i,[]) :: log tail (pc + BitVec.ofNat 64 i.len)

theorem log_length (ops : List Instr) (pc : Val) : (log ops pc).length = ops.length := by
  induction ops generalizing pc <;> simp_all [log]

private theorem before_live (s : Cpu) (i : Instr) (active : (step i s).ms = none) : s.ms = none := by
  cases fault : s.ms with
  | none => rfl
  | some _ => simp [step, Cpu.stopped, fault] at active

private theorem earlier_live (code : List Instr) (s : Cpu) (after : (execute code s).ms = none) :
    s.ms = none := by
  induction code generalizing s with
  | nil => exact after
  | cons i tail ih => exact before_live s i (ih (step i s) after)


theorem arithmetic_linked {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    {off : Nat} {ops : List Instr} (check : located fast off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded (bytes fast) base s)
    (entry : CodeAuthority (bytes fast) base rights)
    (pure : ∀ i ∈ ops, Arithmetic i ∧ ∀ u, localAccesses u i = some [])
    (done : (execute ops s).ms = none) :
    LinkedReplay (arithmeticFamily fast base) rights s (log ops s.rip) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [located,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨⟨parsed,size,fit⟩,seq⟩,rest⟩ := check
    obtain ⟨form,empty⟩ := pure i List.mem_cons_self
    have access : PermittedAccesses rights s i [] := by
      refine ⟨?_,by simp⟩
      rintro _ ⟨j,inside,rfl⟩
      change j < i.len at inside
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have live := earlier_live (i :: tail) s done
    have fetch := fetch_loaded image pc fit parsed
    rw [log]
    refine .step (r := ()) live fetch form (empty s) access ?_
    cases tail with
    | nil => exact .nil _
    | cons op more =>
      have nextLive := earlier_live (op :: more) (step i s) done
      have nextPC := form.next live nextLive (by simpa using seq)
      rw [← nextPC]
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have still : loaded (bytes fast) base (step i s) := by
        unfold loaded
        rw [form.memory live (empty s)]
        exact image
      exact ih rest nextPC still (fun j hj => pure j (List.mem_cons_of_mem _ hj)) done

#print axioms Arithmetic.next
#print axioms Arithmetic.memory
#print axioms log_length
#print axioms arithmetic_linked

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
