import Proofs.Poly1305.X86Linked
import X86.Effects
import Proofs.Poly1305.X86InitPath
import Proofs.Poly1305.X86EmitPath
import Proofs.Poly1305.X86BlocksPath

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess read8_of_cell)
open Crypto.X86_64 (Event savedReg byteView byteView_read)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.X86_64 (execute)

def enteredCall (base : Word) (label : CallLabel) (s : Cpu) : Cpu :=
  { s with
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base label)
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    rip := routineAddress base label.callee }

structure CallReady (base : Word) (label : CallLabel) (authority : Authority) (s : Cpu) : Prop where
  pc : s.rip = callPC base label
  live : s.ms = none
  source : loaded (routineInstructions label.caller) (routineAddress base label.caller) s
  target : loaded (routineInstructions label.callee) (routineAddress base label.callee) (enteredCall base label s)
  canonicalTarget : canonical (routineAddress base label.callee) = true
  canonicalResume : canonical (resume base label) = true
  grants : PermittedAccesses authority s (callInstruction label) [⟨true, s.regs.get .rsp - 8#64, 8⟩]
  separation : ∀ p, authority.executable p → ¬authority.writable p

theorem enteredCall_reg (base : Word) (label : CallLabel) (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (enteredCall base label s).regs.get r = s.regs.get r := by
  simp [enteredCall, Regs.get_set_ne, Ne.symm other]

theorem enteredCall_return (base : Word) (label : CallLabel) (s : Cpu) :
    (enteredCall base label s).mem.readSize .q ((enteredCall base label s).regs.get .rsp) = resume base label := by
  simp only [enteredCall, Regs.get_set_same]
  exact X86.readSize_writeSize_q _ _ _

def callTrace (label : CallLabel) (s : Cpu) : List Event :=
  [(s.rip, callInstruction label, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]

theorem CallReady.start {routines : List CallRoutine} {base : Word} {label : CallLabel} {a : Authority} {s : Cpu}
    (site : CallReady base label a s) (member : label.caller ∈ routines) :
    LinkedReplay routines base a s (callTrace label s) (enteredCall base label s) :=
  call_replay label s member site.pc site.source site.live site.canonicalTarget site.grants

structure ReturnedCall (routines : List CallRoutine) (base : Word) (label : CallLabel) (a : Authority)
    (s out : Cpu) (events : List Event) : Prop where
  replay : LinkedReplay routines base a s events out
  returns : out.rip = resume base label
  stack : out.regs.get .rsp = s.regs.get .rsp
  running : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  observation : events = callTrace label s ++ events.tail

private theorem return_sp (base : Word) (label : CallLabel) (s : Cpu) :
    (enteredCall base label s).regs.get .rsp + 8#64 = s.regs.get .rsp := by
  simp [enteredCall, BitVec.sub_add_cancel]

theorem init_call {routines : List CallRoutine} {base : Word} {a : Authority}
    (label : CallLabel) (s : Cpu) (site : CallReady base label a s) (kind : label.callee = .initialize)
    (caller : label.caller ∈ routines) (callee : .initialize ∈ routines)
    (entry : InitEntry (enteredCall base label s))
    (access : InitGrants (routineAddress base .initialize) a (enteredCall base label s)) :
    let called := enteredCall base label s
    let out := execute initProgram called
    ∃ events, ReturnedCall routines base label a s out events ∧
      byteView out.mem = initStateMemory (byteView called.mem) (called.regs.get .rdi)
        (readKeyWords (byteView called.mem) (called.regs.get .rsi)) ∧
      Replay initInstructions (routineAddress base .initialize) a called initProgram events.tail out := by
  let called := enteredCall base label s
  have pc : called.rip = routineAddress base .initialize := by simp [called, enteredCall, kind]
  have code : loaded initInstructions (routineAddress base .initialize) called := by
    simpa only [kind, routineInstructions] using site.target
  obtain ⟨events, body⟩ := init_replay called pc code entry.running access site.separation
  obtain ⟨memory, returns, stack, live, saved⟩ := init_serial called entry
  have kept : ∀ i : Fin 6, savedReg i ≠ .rax ∧ savedReg i ≠ .rcx ∧ savedReg i ≠ .rsp := by decide +kernel
  refine ⟨callTrace label s ++ events, ⟨(site.start caller).append (body.linked (r := .initialize) callee), ?_,
    stack.trans (return_sp base label s), live, ?_, rfl⟩, memory, body⟩
  · exact returns.trans (enteredCall_return base label s)
  · intro i
    exact (saved _ (kept i).1 (kept i).2.1 (kept i).2.2).trans (enteredCall_reg _ _ _ _ (kept i).2.2)

theorem blocks_call {routines : List CallRoutine} {base : Word} {a : Authority}
    (label : CallLabel) (s : Cpu) (site : CallReady base label a s) (kind : label.callee = .absorb)
    (caller : label.caller ∈ routines) (callee : .absorb ∈ routines) (pad : Bool)
    (entry : BlocksEntry (enteredCall base label s) pad)
    (image : BlocksCode (routineAddress base .absorb) a)
    (access : BlocksAuthority a (enteredCall base label s)) :
    let called := enteredCall base label s
    let out := execute (blocksPath (inputCount called)) called
    ∃ events, ReturnedCall routines base label a s out events ∧ BlocksSerial called out pad ∧
      BlocksReplay (routineAddress base .absorb) a called (blocksPath (inputCount called)) events.tail out := by
  let called := enteredCall base label s
  have pc : called.rip = routineAddress base .absorb := by simp [called, enteredCall, kind]
  have code : loaded blocksInstructions (routineAddress base .absorb) called := by
    simpa only [kind, routineInstructions] using site.target
  obtain ⟨events, body⟩ := blocks_replay called pad pc code image entry access
  have effect := run_blocks called pad entry
  have kept : ∀ i : Fin 6, savedReg i ≠ .rsp := by decide +kernel
  exact ⟨callTrace label s ++ events, ⟨(site.start caller).append (body.linked (r := .absorb) callee),
    effect.returns.trans (enteredCall_return base label s), effect.stack.trans (return_sp base label s), effect.live,
    fun i => (effect.saved i).trans (enteredCall_reg base label s _ (kept i)), rfl⟩, effect, body⟩

theorem emit_call {routines : List CallRoutine} {base : Word} {a : Authority}
    (label : CallLabel) (s : Cpu) (site : CallReady base label a s) (kind : label.callee = .emit)
    (caller : label.caller ∈ routines) (callee : .emit ∈ routines)
    (access : LeafGrants emitImage (routineAddress base .emit) a (enteredCall base label s))
    (apart : ∀ j : Fin 8, 16 ≤ ((enteredCall base label s).regs.get .rsp + BitVec.ofNat 64 j.val -
      (enteredCall base label s).regs.get .rsi).toNat)
    (reduced : stateAccumulator (byteView (enteredCall base label s).mem) (s.regs.get .rdi) < 2 * modulus) :
    let called := enteredCall base label s
    let out := execute emitProgram called
    ∃ events, ReturnedCall routines base label a s out events ∧
      readBytes (byteView out.mem) (s.regs.get .rsi) 16 =
        EthLib.Base.ByteOrder.toLE 16 (stateAccumulator (byteView called.mem) (s.regs.get .rdi) % modulus +
          stateAddend (byteView called.mem) (s.regs.get .rdi)) ∧
      (∀ p, 16 ≤ (p - s.regs.get .rsi).toNat → out.mem.read p = called.mem.read p) ∧
      Replay emitInstructions (routineAddress base .emit) a called emitProgram events.tail out := by
  let called := enteredCall base label s
  let out := execute emitProgram called
  have pc : called.rip = routineAddress base .emit := by simp [called, enteredCall, kind]
  have code : loaded emitInstructions (routineAddress base .emit) called := by
    simpa only [kind, routineInstructions] using site.target
  obtain ⟨events, body⟩ := emit_replay called pc code site.live access site.separation
  have returnCanonical : canonical (called.mem.readSize .q (called.regs.get .rsp)) = true := by
    rw [enteredCall_return]
    exact site.canonicalResume
  obtain ⟨memory, returns, stack, live, saved, _, _, _, _, _⟩ := emit_serial called site.live returnCanonical apart
  have rdi := enteredCall_reg base label s .rdi (by decide)
  have rsi := enteredCall_reg base label s .rsi (by decide)
  let p := s.regs.get .rsi
  let words := tagWords (byteView called.mem) (s.regs.get .rdi)
  have written : byteView out.mem = Crypto.HMACSHA256.ARM64.writeWords (byteView called.mem) p (tagDigit words) 2 := by
    rw [memory, emitMemory, rdi, rsi]
  have readback (i : Nat) (hi : i < 2) :
      (byteView out.mem).read64 (p + BitVec.ofNat 64 (8 * i)) = tagDigit words i := by
    rw [written]
    exact writeWords_word _ _ _ 2 i hi (by decide)
  have kept (i : Fin 6) : savedReg i ∉ .rsp :: emitClobbered ∧ savedReg i ≠ .rsp := by
    obtain ⟨i, hi⟩ := i
    interval_cases i <;> simp [savedReg, emitClobbered]
  refine ⟨callTrace label s ++ events, ⟨(site.start caller).append (body.linked (r := .emit) callee),
    returns.trans (enteredCall_return base label s), stack.trans (return_sp base label s), live,
    fun i => (saved _ (kept i).1).trans (enteredCall_reg _ _ _ _ (kept i).2), rfl⟩, ?_, ?_, body⟩
  · exact tag_reference _ _ _ _ (by simpa [tagDigit] using readback 0 (by decide))
      (by simpa [tagDigit] using readback 1 (by decide)) reduced
  · intro addr outside
    have cell := writeWords_outside (byteView called.mem) p (tagDigit words) 2 addr outside
    rw [← written] at cell
    simpa only [byteView_read] using read8_of_cell addr cell

end Crypto.Poly1305.X86_64
