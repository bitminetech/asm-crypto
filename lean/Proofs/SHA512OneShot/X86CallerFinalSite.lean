import Proofs.SHA512OneShot.X86CallerUpdateReturn

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64 (wrapperInitSite wrapperInitEntry wrapperInitialized wrapperUpdateSite wrapperUpdateEntry
  updateArgs finalArgs finalSaved seedCall)
open Crypto.Ed25519.PublicKey.X86_64 (wrapperInitSite_view call_operands)
open Crypto.HMACSHA256.X86_64 (direct_call pushedMemory)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution callerStack)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem callKeepsRBP (s : Cpu) (delta : Val) (live : s.ms = none)
    (link : canonical (s.rip + 5#64 + delta) = true) :
    (step (seedCall delta) s).regs.get .rbp = s.regs.get .rbp := by
  rw [show step (seedCall delta) s = _ from direct_call s delta live link]
  simp [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get_set_ne]

private theorem updateKeepsRBP (s : Cpu) (live : s.ms = none) :
    (run updateArgs s).regs.get .rbp = s.regs.get .rbp := by
  let t := step (Crypto.Poly1305.X86_64.move .rdi .rsp) s
  have begin := Crypto.Poly1305.X86_64.move_effect s .rdi .rsp live
  have alive : t.ms = none := by rw [show t = _ from begin]; exact live
  change (step (Crypto.Poly1305.X86_64.move .rsi .rbx) t).regs.get .rbp = _
  rw [Crypto.Poly1305.X86_64.move_effect t .rsi .rbx alive, Regs.get_set_ne _ _ _ _ (by decide),
    show t = _ from begin, Regs.get_set_ne _ _ _ _ (by decide)]

private theorem finalizeArgs (s : Cpu) (live : s.ms = none) :
    let out := run finalArgs s
    out.rip = s.rip + 6#64 ∧ out.ms = none ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rsp ∧
      out.regs.get .rsi = s.regs.get .rbp ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [finalArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem canonicalImage {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (offset : Nat) (bound : offset < 2512) :
    canonical (base + BitVec.ofNat 64 offset) = true :=
  call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid _ bound))))

set_option maxRecDepth 8192 in
private theorem updateOutput {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    (wrapperUpdateEntry s).regs.get .rbp = s.regs.get .rsi := by
  have init := callerInitialized call
  have ready := wrapperInitSite_view (callerInitMemory call)
  have initTarget : canonical ((wrapperInitSite s).rip + 5#64 + 49#64) = true := by
    rw [ready.pc, BitVec.add_assoc, BitVec.add_assoc]
    exact canonicalImage call 80 (by decide)
  have first : (wrapperInitEntry s).regs.get .rbp = (wrapperInitSite s).regs.get .rbp :=
    callKeepsRBP _ 49#64 ready.live initTarget
  have initRBP : (wrapperInitialized s).regs.get .rbp = s.regs.get .rsi :=
    (init.saved .rbp (by decide) (by decide)).trans (first.trans ready.output)
  have args := Crypto.Ed25519.PublicKey.X86_64.updateReady_effect (wrapperInitialized s) init.live
  have callTarget : canonical ((wrapperUpdateSite s).rip + 5#64 + 134#64) = true := by
    rw [show (wrapperUpdateSite s).rip = _ from args.1, init.pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    exact canonicalImage call 176 (by decide)
  exact (callKeepsRBP (wrapperUpdateSite s) 134#64 args.2.1 callTarget).trans
    ((updateKeepsRBP _ init.live).trans initRBP)

def callerFinalSite (s : Cpu) (m : ByteList) := run finalArgs (callerUpdated s m)
def callerFinalizeEntry (s : Cpu) (m : ByteList) := step (seedCall 347#64) (callerFinalSite s m)
def callerFinalizeSaved (s : Cpu) (m : ByteList) := finalSaved (callerFinalizeEntry s m)

structure CallerFinalSite (base : Val) (s t : Cpu) (m : ByteList) : Prop where
  pc : t.rip = base + 414#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 328#64
  context : t.regs.get .rdi = s.regs.get .rsp - 264#64
  output : t.regs.get .rsi = s.regs.get .rsi
  live : t.ms = none
  memory : t.mem = pushedMemory (callerFinalizeEntry s m) 6
  launch : (callerFinalizeEntry s m).mem =
    (callerUpdateBody s m).mem.writeSize .q (s.regs.get .rsp - 272#64) (base + 53#64)

set_option maxRecDepth 8192 in
theorem callerFinalizeSite {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : CallerFinalSite base s (callerFinalizeSaved s m) m := by
  let updated := callerUpdated s m
  let here := callerFinalSite s m
  let entry := callerFinalizeEntry s m
  let opened := callerFinalizeSaved s m
  have what := callerUpdateReturn call
  have args := finalizeArgs updated what.live
  have pc : here.rip = base + 48#64 := by
    rw [show here.rip = _ from args.1, show updated.rip = _ from what.pc, BitVec.add_assoc]
    rfl
  have target : canonical (here.rip + 5#64 + 347#64) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact canonicalImage call 400 (by decide)
  have effect := direct_call here 347#64 args.2.1 target
  have moved := call_operands here 347#64 args.2.1 target
  have out : updated.regs.get .rbp = s.regs.get .rsi :=
    (what.saved ⟨1, by decide⟩).trans (updateOutput call)
  have entrySP : entry.regs.get .rsp = s.regs.get .rsp - 272#64 := by
    rw [show entry.regs.get .rsp = _ from moved.2.2.2.2.1, show here.regs.get .rsp = _ from args.2.2.1,
      show updated.regs.get .rsp = _ from what.stack, BitVec.sub_sub]
    rfl
  have alive : entry.ms = none := by rw [show entry = _ from effect]; exact args.2.1
  have enteredPC : entry.rip = base + 400#64 := by
    rw [show entry = _ from effect]
    change here.rip + 5#64 + 347#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have save := caller_enter_execution entry 8#64 4 alive
  have describe := entered_caller_state entry 8#64 4
  have openEq : opened = enteredCaller entry 8#64 4 := save
  change CallerFinalSite base s opened m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [openEq, describe.2.1, enteredPC, BitVec.add_assoc]
    rfl
  · rw [openEq, describe.2.2.1, Regs.get_set_same, callerStack, entrySP, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  · rw [openEq, describe.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
    exact moved.1.trans (args.2.2.2.1.trans what.stack)
  · rw [openEq, describe.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
    exact moved.2.1.trans (args.2.2.2.2.1.trans out)
  · rw [openEq, describe.1]
    exact alive
  · rw [openEq, describe.2.2.2]
  · rw [show entry.mem = _ from moved.2.2.2.2.2, show here.mem = _ from args.2.2.2.2.2,
      show updated.mem = _ from what.memory, show here.regs.get .rsp = _ from args.2.2.1,
      show updated.regs.get .rsp = _ from what.stack, BitVec.sub_sub, pc, BitVec.add_assoc]
    rfl

theorem finalizeArgs_control (s : Cpu) (live : s.ms = none) :
    let out := run finalArgs s
    out.rip = s.rip + 6#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp :=
  let v := finalizeArgs s live
  ⟨v.1, v.2.1, v.2.2.1⟩

end Crypto.SHA512OneShot.X86_64
