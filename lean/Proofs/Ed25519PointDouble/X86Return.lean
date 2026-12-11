import Proofs.Ed25519PointDouble.X86Execution
import Proofs.Ed25519PointEncode.X86Return
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.Ed25519.PointDouble.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_register restored_status restored_live
  returnSlots releaseFrame release_step frame_saved_word frame_saved_memory)
open Crypto.Poly1305.X86_64 (caller_leave_execution DataGrants Replay fragment_replay entered_caller_state)
open Crypto.Ed25519.FePow.X86_64 (pops_granted)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def returned (s : Cpu) : Cpu := run returnCode s

structure ReturnTail {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 524#64
  text : loaded instructions base s
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64
  status : s.regs.get .rax = 0#64
  link : s.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  saved : ∀ i : Fin 6, s.mem.readSize .q
    (c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = c.cpu.regs.get (savedReg i)

structure ReturnBoundary (initial input out : Cpu) : Prop where
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  memory : out.mem = input.mem

attribute [local irreducible] restoredState

theorem ReturnTail.effect {base : Val} {c : Invocation base} {s : Cpu} (tail : ReturnTail c s) :
    ReturnBoundary c.cpu s (returned s) := by
  have link : s.regs.get .rsp + 392#64 + 48#64 = c.cpu.regs.get .rsp := by rw [tail.stack]; bv_omega
  have saved : s.regs.get .rsp + 392#64 = c.cpu.regs.get .rsp - 48#64 := by rw [tail.stack]; bv_omega
  have canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp + 392#64 + 48#64)) = true := by
    rw [link, tail.link]
    exact c.returnPC
  have endState : returned s = restoredState s 392#64 7 :=
    caller_leave_execution _ _ _ tail.live canonicalLink
  rw [endState]
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link s 392#64 7
  refine ⟨pc.trans (by rw [link, tail.link]), (restored_live _ _ _).trans tail.live,
    stack.trans (by rw [tail.stack]; bv_omega), (restored_status _ _ _).trans tail.status, ?_, memory⟩
  intro i
  rw [restored_register, saved]
  exact tail.saved i

private theorem ReturnTail.grants {base : Val} {c : Invocation base} {s : Cpu} (tail : ReturnTail c s) :
    DataGrants c.auth returnCode s := by
  unfold returnCode Crypto.HMACSHA256.X86_64.returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ tail.live]
  refine pops_granted returnSlots c.auth _ (by exact tail.live) (by decide +kernel) ?_
  intro i size p hit
  obtain ⟨j, small, rfl⟩ := hit
  change i < 7 at size
  change j < 8 at small
  have start : (releaseFrame s 392#64 7).regs.get .rsp = c.cpu.regs.get .rsp - 48#64 := by
    rw [releaseFrame, Regs.get_set_same, tail.stack]
    bv_omega
  let p := (releaseFrame s 392#64 7).regs.get .rsp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j
  change canonical p = true ∧ c.auth.readable p
  dsimp only [p]
  rw [start]
  by_cases link : i = 6
  · subst i
    let p := c.cpu.regs.get .rsp - 48#64 + 48#64 + BitVec.ofNat 64 j
    change canonical p = true ∧ c.auth.readable p
    dsimp only [p]
    rw [BitVec.sub_add_cancel]
    have here := caller_region_contains_offset _ c.returnFits j small
    have shared : shared base c.cpu ((returnRegion c.cpu).base + BitVec.ofNat 64 j) :=
      .inr (.inr (.inl here))
    exact ⟨c.addresses _ (.inl shared), c.returnRead _ here⟩
  · have addr : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (472 + 8 * i + j) := by
      unfold stackRegion
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      bv_omega
    rw [addr]
    have here := caller_region_contains_offset _ c.stackValid (472 + 8 * i + j) (by
      change 472 + 8 * i + j < 520
      omega)
    exact ⟨c.addresses _ (.inr (.inl here)), c.stackRead _ here⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem ReturnTail.path {base : Val} {c : Invocation base} {s : Cpu} (tail : ReturnTail c s) :
    ∃ events, Replay instructions base c.auth s returnCode events (returned s) := by
  have live : (returned s).ms = none := tail.effect.live
  exact fragment_replay (off := 524) (ops := returnCode) (by decide +kernel)
    tail.pc tail.text c.wrapperCode tail.grants live

theorem returnTrace {base : Val} {c : Invocation base} {s : Cpu} (tail : ReturnTail c s) :
    ∃ events, NativePath base c.auth s events (returned s) ∧ events.length = 8 ∧
      events = Crypto.Ed25519.PublicKey.X86_64.observeScalarCode returnCode s := by
  obtain ⟨ev, trace⟩ := tail.path
  refine ⟨ev, NativePath.ofReturn trace, trace.event_count.trans (by decide +kernel), ?_⟩
  have agrees {code : List Instr} {u v : Cpu} {events : List Event}
      (h : Replay instructions base c.auth u code events v)
      (shared : ∀ i ∈ code, ∀ w, Crypto.BlsFpNeg.X86_64.localAccesses w i =
        Crypto.Poly1305.X86_64.localAccesses w i) :
      events = Crypto.Ed25519.PublicKey.X86_64.observeScalarCode code u := by
    induction h with
    | nil => rfl
    | step _ _ _ seen _ _ ih =>
      rw [Crypto.Ed25519.PublicKey.X86_64.observeScalarCode, shared _ List.mem_cons_self, seen]
      exact congrArg (List.cons _) (ih (fun i has => shared i (List.mem_cons_of_mem _ has)))
  apply agrees trace
  intro i hi w
  simp only [returnCode, Crypto.HMACSHA256.X86_64.returnCode,
    Crypto.HMACSHA256.X86_64.returnSlots, Crypto.HMACSHA256.X86_64.popInstruction,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h | h | h | h | h <;> subst i <;> rfl

theorem returnTailOf {base : Val} {c : Invocation base} {s : Cpu} {events : List Event}
    (index : AtIndex c (boundaryOffset 14) s)
    (kept : ∀ p, (saveArea c.cpu).Contains p → s.mem.read p = (saved c.cpu).mem.read p)
    (status : s.regs.get .rax = 0) (ran : NativePath base c.auth c.cpu events s)
    (rights : Crypto.HMACSHA256.X86_64.ScopedAuthority (borrow base c.cpu) c.auth) :
    ReturnTail c s := by
  have final : boundaryOffset 14 = 524 := by decide +kernel
  refine ⟨by simpa only [final] using index.pc, index.text, index.live, index.stack,
    status, ?_, ?_⟩
  · apply Mem.readN_congr _ _ _ 8
    intro j hj
    have here := caller_region_contains_offset _ c.returnFits j hj
    exact ran.keepsShared rights _ (.inr (.inr (.inl here)))
  · intro i
    rw [← frame_saved_word .entry c.cpu i]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    have here := caller_region_contains_offset _ (saveValid c) (8 * (5 - i.val) + j)
      (by change 8 * (5 - i.val) + j < 48; omega)
    rw [saveBase] at here
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [kept _ here, saved_effect c, (entered_caller_state c.cpu 392#64 7).2.2.2,
      ← frame_saved_memory .entry c.cpu]

theorem Progress.returnTail {base : Val} {c : Invocation base} (p : Progress c 14) :
    ReturnTail c p.cpu :=
  returnTailOf p.index p.saved (p.status (by decide)) p.execution p.rights

end Crypto.Ed25519.PointDouble.X86_64
