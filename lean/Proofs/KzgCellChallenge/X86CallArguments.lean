import Proofs.KzgCellChallenge.X86CallEdge
import Proofs.KzgCellChallenge.X86LocalRights

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)

def callMoves (hash : Bool) : List Instr :=
  (if hash then [⟨.mov .q (.reg .r13) (.reg .rdi), 3⟩] else []) ++
    [⟨.mov .q (.reg (if hash then .rdi else .rsi)) (.reg (if hash then .r12 else .rbx)), 3⟩,
     ⟨.mov .q (.reg (if hash then .rsi else .rdi)) (.reg .r13), 3⟩]

def callSetupOffset (hash : Bool) : Nat := if hash then 259 else 273

def callPrepared (hash : Bool) (s : Cpu) : Cpu := run (callMoves hash) s

def callBank (hash : Bool) (s : Cpu) : Regs :=
  let p := s.regs.get (if hash then .rdi else .r13)
  let original := if hash then s.regs.set .r13 p else s.regs
  (original.set (if hash then .rdi else .rsi) (s.regs.get (if hash then .r12 else .rbx))).set (if hash then .rsi else .rdi) p

theorem call_prepared_effect (hash : Bool) (s : Cpu) (live : s.ms = none) :
    callPrepared hash s = {s with regs := callBank hash s, rip := s.rip + (if hash then 9#64 else 6#64)} := by
  cases hash <;>
    simp (config := {decide := true}) [callPrepared, callMoves, callBank, run, move_q,
      live, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem move_right {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} {off : Nat} (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (dst src : GPR) (fits : off + 3 ≤ 299) {rest : List Instr}
    (next : let t := step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s
      t.rip = base + BitVec.ofNat 64 (off + 3) → t.ms = none → Ready c.authority t rest) :
    Ready c.authority s (⟨.mov .q (.reg dst) (.reg src), 3⟩ :: rest) := by
  have move := move_q s dst src 3 live
  have atNext : (step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s).rip = base + BitVec.ofNat 64 (off + 3) := by
    rw [move, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have active : (step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s).ms = none := (congrArg Cpu.ms move).trans live
  exact ready_none c pc fits live rfl (next atNext active)

theorem moves_ready {image : Image} {base : Val} (c : Invocation image base) (hash : Bool)
    {s : Cpu} (pc : s.rip = base + BitVec.ofNat 64 (callSetupOffset hash)) (live : s.ms = none) :
    Ready c.authority s (callMoves hash) := by
  cases hash
  · change Ready c.authority s [⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩, ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩]
    refine move_right c (off := 273) pc live .rsi .rbx (by decide) ?_
    intro _ next active
    exact move_right c next active .rdi .r13 (by decide) (fun _ _ => trivial)
  · change Ready c.authority s [⟨.mov .q (.reg .r13) (.reg .rdi), 3⟩,
      ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩]
    refine move_right c (off := 259) pc live .r13 .rdi (by decide) ?_
    intro _ next active
    refine move_right c next active .rdi .r12 (by decide) ?_
    intro _ last on
    exact move_right c last on .rsi .r13 (by decide) (fun _ _ => trivial)

set_option maxHeartbeats 2500000 in
theorem exact_call_moves (image : Image) (hash : Bool) :
    checkSequence image (callSetupOffset hash) (callMoves hash) = true := by
  cases image <;> cases hash <;> decide +kernel

theorem prepared_call {image : Image} {base : Val} (c : Invocation image base) (hash : Bool)
    {s : Cpu} (pc : s.rip = base + BitVec.ofNat 64 (callSetupOffset hash)) (live : s.ms = none)
    (code : loaded (chunks image) base s) :
    ∃ events, LinkedReplay (family image base) c.authority s events (callPrepared hash s) ∧ events = eventsFor (callMoves hash) s := by
  obtain ⟨events, ran, _, shape⟩ := replay_sequence (exact_call_moves image hash) pc c.wrapper_authority code
    (moves_ready c hash pc live)
  exact ⟨events, ran, shape⟩

end Crypto.Kzg.CellChallenge.X86_64
