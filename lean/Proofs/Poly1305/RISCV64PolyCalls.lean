import Proofs.Poly1305.RISCV64Linked
import Proofs.Poly1305.RISCV64InitEqual
import Proofs.Poly1305.RISCV64BlocksEqual
import Proofs.Poly1305.RISCV64EmitEqual

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access Reg)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ChaCha20 (readBytes)

def enteredCall (base : Word) (label : CallLabel) (s : CPU) : CPU :=
  { s.put 1#5 (resume base label) with pc := routineAddress base label.callee }

structure CallReady (base : Word) (label : CallLabel) (s : CPU) : Prop where
  pc : s.pc = callPC base label
  callerCode : loaded (routineInstructions label.caller) (routineAddress base label.caller) s
  callerGrants : CodeGrants (routineInstructions label.caller) (routineAddress base label.caller) s
  calleeCode : loaded (routineInstructions label.callee) (routineAddress base label.callee) s

theorem enteredCall_link (base : Word) (label : CallLabel) (s : CPU) :
    (enteredCall base label s).reg 1#5 = resume base label := by
  change (s.put 1#5 (resume base label)).reg 1#5 = _
  simp [Crypto.RISCV64.reg_put]

theorem enteredCall_reg (base : Word) (label : CallLabel) (s : CPU) (r : Reg) (other : r ≠ 1#5) :
    (enteredCall base label s).reg r = s.reg r := by
  change (s.put 1#5 (resume base label)).reg r = _
  rw [Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

private theorem call_geometry (label : CallLabel) :
    (encoding label).offset % 2 = 0 ∧ (encoding label).offset + 4 ≤ byteLength (routineInstructions label.caller) := by
  cases label <;> decide +kernel

theorem CallReady.resume_even {base : Word} {label : CallLabel} {s : CPU} (ready : CallReady base label s) :
    (resume base label).toNat % 2 = 0 := by
  have baseEven := ready.callerGrants.align
  have offsetEven := (call_geometry label).1
  rw [resume, callPC, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  change (((routineAddress base label.caller).toNat + (encoding label).offset % 2 ^ 64) % 2 ^ 64 + 4) % 2 ^ 64 % 2 = 0
  omega

theorem CallReady.start {base : Word} {label : CallLabel} {s : CPU} {routines : List CallRoutine}
    (ready : CallReady base label s) (member : label.caller ∈ routines) :
    LinkedReplay routines base s [(callInstruction label).accesses s] (enteredCall base label s) := by
  apply call_replay label s member ready.pc ready.callerCode
  have gr := executableAt ready.callerGrants (encoding label).offset 4 ready.pc
    (call_geometry label).1 (call_geometry label).2
  change ([Access.fetch s.pc 4]).all (Access.permitted s.mem) = true
  simpa using gr

structure ReturnedCall (routines : List CallRoutine) (base : Word) (label : CallLabel) (s out : CPU)
    (events : List (List Access)) : Prop where
  replay : LinkedReplay routines base s events out
  returns : out.pc = resume base label
  stack : out.reg 2#5 = s.reg 2#5
  observation : events = (callInstruction label).accesses s :: events.tail

theorem init_call {routines : List CallRoutine} {base : Word} (label : CallLabel) (s : CPU)
    (ready : CallReady base label s) (kind : label.callee = .initialize)
    (caller : label.caller ∈ routines) (callee : .initialize ∈ routines)
    (entry : InitGrants (routineAddress base .initialize) (enteredCall base label s)) :
    let called := enteredCall base label s
    let out := execute initProgram called
    ∃ events, ReturnedCall routines base label s out events ∧
      Replay initInstructions (routineAddress base .initialize) called initProgram events.tail out := by
  let called := enteredCall base label s
  have pc : called.pc = routineAddress base .initialize := by simp [called, enteredCall, kind]
  have code : loaded initInstructions (routineAddress base .initialize) called := by
    simpa only [kind, routineInstructions] using ready.calleeCode
  obtain ⟨events, body⟩ := init_replay called pc code entry
  have start := ready.start caller
  have full := start.append (body.linked (r := .initialize) callee)
  refine ⟨_, ⟨full, ?_, ?_, rfl⟩, body⟩
  · have run := init_execution called
    rw [run.1, enteredCall_link]
    exact align_link _ ready.resume_even
  · have preserved : ∀ i ∈ initProgram, i.target ≠ some 2#5 := by
      have all : initProgram.all (fun i => i.target != some 2#5) = true := by decide +kernel
      intro i h
      simpa using List.all_eq_true.mp all i h
    exact (body.keeps_register _ preserved).trans (enteredCall_reg base label s 2#5 (by decide))

theorem blocks_call {routines : List CallRoutine} {base : Word} (label : CallLabel) (s : CPU)
    (ready : CallReady base label s) (kind : label.callee = .absorb)
    (caller : label.caller ∈ routines) (callee : .absorb ∈ routines) (pad : Bool)
    (entry : BlocksEntry (enteredCall base label s) pad)
    (codeEntry : BlocksCode (routineAddress base .absorb) (enteredCall base label s))
    (grants : BlocksGrants (enteredCall base label s)) :
    let called := enteredCall base label s
    let out := execute (blocksPath (remaining called)) called
    ∃ events, ReturnedCall routines base label s out events ∧ BlocksSerial called out pad ∧
      BlocksReplay (routineAddress base .absorb) called (blocksPath (remaining called)) events.tail out := by
  let called := enteredCall base label s
  have pc : called.pc = routineAddress base .absorb := by simp [called, enteredCall, kind]
  have code : loaded blocksInstructions (routineAddress base .absorb) called := by
    simpa only [kind, routineInstructions] using ready.calleeCode
  obtain ⟨events, body⟩ := blocks_replay called pad pc code codeEntry entry grants
  have effect := run_blocks called pad entry
  have returns : (execute (blocksPath (remaining called)) called).pc = resume base label := by
    rw [effect.returns, enteredCall_link]
    exact align_link _ ready.resume_even
  exact ⟨_, ⟨(ready.start caller).append (body.linked (r := .absorb) callee),
    returns,
    effect.stack.trans (enteredCall_reg base label s 2#5 (by decide)), rfl⟩, effect, body⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem emit_call {routines : List CallRoutine} {base : Word} (label : CallLabel) (s : CPU)
    (ready : CallReady base label s) (kind : label.callee = .emit)
    (caller : label.caller ∈ routines) (callee : .emit ∈ routines)
    (entry : LeafGrants emitImage (routineAddress base .emit) (enteredCall base label s))
    (reduced : stateAccumulator s.mem (s.reg 10#5) < 2 * modulus) :
    let called := enteredCall base label s
    let out := execute emitProgram called
    ∃ events, ReturnedCall routines base label s out events ∧
      readBytes out.mem (s.reg 11#5) 16 =
        EthLib.Base.ByteOrder.toLE 16 (stateAccumulator s.mem (s.reg 10#5) % modulus + stateAddend s.mem (s.reg 10#5)) ∧
      (∀ p, 16 ≤ (p - s.reg 11#5).toNat → out.mem.cells p = s.mem.cells p) ∧
      Replay emitInstructions (routineAddress base .emit) called emitProgram events.tail out := by
  let called := enteredCall base label s
  have pc : called.pc = routineAddress base .emit := by simp [called, enteredCall, kind]
  have loadedCode : loaded emitInstructions (routineAddress base .emit) called := by
    simpa only [kind, routineInstructions] using ready.calleeCode
  obtain ⟨events, body⟩ := leaf_fragment emitImage emitPath_checked (by simpa using pc) loadedCode entry
  have start := ready.start caller
  have full := start.append (body.linked (r := .emit) callee)
  let out := execute emitProgram called
  have state := enteredCall_reg base label s 10#5 (by decide)
  have tag := enteredCall_reg base label s 11#5 (by decide)
  let words := tagWords s.mem (s.reg 10#5)
  let digit : Nat → Word := fun i => if i = 0 then words.1 else words.2
  obtain ⟨mem, done⟩ := emit_serial called
  have written : out.mem = writeWords s.mem (s.reg 11#5) digit 2 := by
    change (execute emitProgram called).mem = _
    rw [mem, state, tag]
    simp only [writeWords, digit, words, tagWords, Nat.reduceMul, if_pos rfl, if_neg (by decide : ¬1 = 0),
      BitVec.add_zero]
    rfl
  have readback (i : Nat) (hi : i < 2) : out.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * i)) = digit i := by
    rw [written]
    exact writeWords_word _ _ _ 2 i hi (by decide)
  have keepsStack : out.reg 2#5 = s.reg 2#5 := by
    apply (body.keeps_register 2#5 ?_).trans (enteredCall_reg base label s 2#5 (by decide))
    intro op present eq
    have kept := List.all_eq_true.mp emitClobbers_checked op present
    rw [eq] at kept
    contradiction
  have returns : out.pc = resume base label := by
    rw [done, enteredCall_link]
    exact align_link _ ready.resume_even
  refine ⟨_, ⟨full, returns, keepsStack, rfl⟩, ?_, ?_, body⟩
  · exact tag_reference _ _ _ _ (by simpa [digit] using readback 0 (by decide))
      (by simpa [digit] using readback 1 (by decide)) reduced
  · intro p outside
    rw [written]
    exact writeWords_outside _ _ _ 2 p outside

end Crypto.Poly1305.RISCV64
