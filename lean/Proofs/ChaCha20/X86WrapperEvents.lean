import Proofs.ChaCha20.X86CopyTrace
import Proofs.ChaCha20.X86WrapperLocality
import Proofs.HMACSHA256.X86FrameTrace

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.Keccak256.X86_64 (run_live_before step_live_before)
open Crypto.HMACSHA256.X86_64
  (frameEnterEvents frameReturnEvents rangeEvents frame_prologue_events frame_return_events saveCode enteredFrame localAccesses)

def blankEvents : List Instr → Val → List Event
  | [], _ => []
  | i :: tail, pc => (pc, i, []) :: blankEvents tail (atByte pc i.len)

private def straight (op : Op) : Bool :=
  match op with
  | .bin .test .q (.reg _) (.reg _) => true
  | _ => linear op

private theorem straight_pc (i : Instr) (s : Cpu) (form : straight i.op = true)
    (live : (step i s).ms = none) : (step i s).rip = atByte s.rip i.len := by
  rcases i with ⟨op, len⟩
  cases op <;> try exact linear_pc _ _ form live
  case bin kind size dst src =>
    cases kind <;> try exact linear_pc _ _ form live
    cases size <;> try contradiction
    cases dst <;> try contradiction
    cases src <;> try contradiction
    all_goals
      have initial := step_live_before _ _ live
      simp [step, Cpu.stopped, initial, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setFlags,
        Cpu.undefBit, atByte]
    split
    · rename_i locked
      simp [step, Cpu.stopped, initial, Op.lockIllegal, locked, Cpu.halt] at live
    · rfl

def blankFragment : List Instr → Bool
  | [] => true
  | i :: tail => (((accessForms i).map List.isEmpty).getD false &&
      (tail.isEmpty || straight i.op)) && blankFragment tail

theorem observations_blank (code : List Instr) (s : Cpu) (kind : blankFragment code = true)
    (live : (execute code s).ms = none) : observations code s = blankEvents code s.rip := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [blankFragment, Bool.and_eq_true] at kind
    have empty : accessForms i = some [] := by
      have form := kind.1.1
      cases h : accessForms i with
      | none => rw [h] at form; contradiction
      | some fs =>
        cases fs with
        | nil => rfl
        | cons a rest => rw [h] at form; contradiction
    have observe : accessed i s = some [] := by simp only [accessed, empty, Option.map_some, List.map_nil]
    simp only [observations, observe, Option.getD_some, blankEvents]
    cases tail with
    | nil => rfl
    | cons head tail =>
      change (execute (head :: tail) (step i s)).ms = none at live
      have pc := straight_pc i s (by simpa only [List.isEmpty_cons, Bool.false_or] using kind.1.2)
        (run_live_before _ _ live)
      rw [ih _ kind.2 live, pc]

private theorem scalar_events (code : List Instr)
    (shape : ∀ i ∈ code, ∀ s, accessed i s = localAccesses s i) (s : Cpu) :
    observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, shape i List.mem_cons_self]
    rw [ih (fun op member => shape op (List.mem_cons_of_mem _ member))]

private theorem frameAccess (i : Instr) (shape : i ∈ saveCode .entry ∨ i ∈ xorReturn)
    (s : Cpu) : accessed i s = localAccesses s i := by
  have allForms : ((saveCode .entry ++ xorReturn).all (fun op => (wrapperOp op).isSome)) = true := by
    decide +kernel
  exact (wrapper_accesses s i (List.all_eq_true.mp allForms i (List.mem_append.mpr shape))).symm

theorem enter_events (s : Cpu) (live : s.ms = none) :
    observations xorEnter s = frameEnterEvents .entry s.rip (s.regs.get .rsp) ++
      blankEvents inputSetup (s.rip + 14#64) := by
  have frame := frame_prologue_events .entry s live
  have enter := Crypto.HMACSHA256.X86_64.enter_frame .entry s live
  simp only [Crypto.HMACSHA256.X86_64.runRange, Crypto.HMACSHA256.X86_64.prologue_decoded,
    Option.map_some, Option.some.injEq] at enter
  have effect : execute (saveCode .entry) s = enteredFrame .entry s := enter
  have entered := (Crypto.HMACSHA256.X86_64.entered_frame_live .entry s).trans live
  have ready : (execute inputSetup (enteredFrame .entry s)).ms = none := by
    rw [stream_setup_effect _ entered]
    exact entered
  rw [xorEnter, observations_append, scalar_events _ (fun i hi t => frameAccess i (.inl hi) t),
    frame, effect, observations_blank _ _ (by decide +kernel) ready]
  rw [Crypto.HMACSHA256.X86_64.entered_frame_pc]
  rfl

theorem return_events (s : Cpu) (live : s.ms = none) :
    observations xorReturn s = frameReturnEvents .entry s.rip (s.regs.get .rsp) := by
  rw [scalar_events _ (fun i hi t => frameAccess i (.inr hi) t)]
  exact frame_return_events .entry s live

theorem call_events (s : Cpu) (live : s.ms = none) :
    observations (blockArguments ++ [localBlockCall]) s =
      blankEvents blockArguments s.rip ++ [(s.rip + 12#64, localBlockCall, [⟨true, callStack s, 8⟩])] := by
  let pre := execute blockArguments s
  have args : pre = {s with regs := callRegisters s, rip := s.rip + 12#64} := by
    unfold pre
    change step (move .rcx .rsp) (step (move .rdx .rbp) (step (move .rsi .r12 .d)
      (step (move .rdi .rbx) s))) = _
    simp (disch := exact live) only [move_q, move_d]
    simp (config := { decide := true }) [callRegisters, streamKey, streamNonce, streamCounter, BitVec.add_assoc]
  rw [observations_append, observations_blank _ s (by decide +kernel) (by change pre.ms = none; rw [args]; exact live)]
  change _ ++ observations [localBlockCall] pre = _
  rw [args]
  simp (config := {decide := true}) [observations, accessed, localBlockCall, accessForms, callStack,
    Crypto.X86_64.AccessForm.eval, Ea.addr, Ea.offset, callRegisters, BitVec.sub_eq_add_neg]

end Crypto.ChaCha20.X86_64
