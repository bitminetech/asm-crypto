import Proofs.KzgValidateG1.RISCVDispatch
import Proofs.BlsKeyValidate.RISCVExit

set_option maxRecDepth 24000
set_option maxHeartbeats 650000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.Baseline (CallAccess Region)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave savedOffset savedBase reservedStack frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot FrameSlot)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes read_region write_region)
open Crypto.BlsFp2Sgn0.RISCV64 (lift_execute)
open Crypto.BlsFp6Mul.RISCV64 (move)

def lift (ops : List Op) : List Operation := ops.map Operation.baseline

theorem lift_run (ops : List Op) (s : CPU) : run (lift ops) s = runDecoded ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    change run (lift ops) (op.step s) = runDecoded ops (op.step s)
    exact ih _

def spillTrace (base stk : Addr) : List Event :=
  observedAt base 0 2 ::
    (List.range 13).map (fun i => observedAt base (2 + 2 * i) 2
      [.write (stk + BitVec.ofNat 64 (8 * i)) .double]) ++
    [observedAt base 28 2, observedAt base 30 2]

def restoreTrace (base : Addr) (off : Nat) (stk : Addr) : List Event :=
  (List.range 13).map (fun i => observedAt base (off + 2 * i) 2
    [.read (stk + BitVec.ofNat 64 (8 * i)) .double]) ++
  [observedAt base (off + 26) 2, observedAt base (off + 28) 2]

def callTrace (base : Addr) : List Event :=
  [observedAt base 228 2, observedAt base 230 2, observedAt base 232 4]

theorem frame_sites :
    straightCheck 0 (lift capture) = true ∧
    straightCheck 228 (lift delegate) = true ∧
    straightCheck 198 (lift restore) = true ∧
    straightCheck 236 (lift restore) = true := by decide +kernel

local macro "reduce_wrapper" : tactic =>
  `(tactic| simp (config := {decide := true}) [
    scalar, lift, capture, delegate, restore, callerEnter, callerLeave, frameSlots, frameSlot,
    savedOffset, savedBase, move, follows, Operation.width, Operation.step,
    Operation.observe, observations, Crypto.BlsG1InSubgroup.RISCV64.linkedCall, observedAt,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.width, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.width, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, BitVec.add_assoc, BitVec.sub_eq_add_neg])

def stackOp (save : Bool) (slot : FrameSlot) : Operation :=
  scalar (if save then .store .double slot.register 2#5 (savedOffset 0 slot)
    else .load .double slot.register 2#5 (savedOffset 0 slot)) 2

private theorem stackOp_facts (save : Bool) (slot : FrameSlot) (state : CPU)
    (kept : slot.register ≠ 2#5) :
    (stackOp save slot).width = 2 ∧
    ((stackOp save slot).step state).pc = state.pc + 2#64 ∧
    ((stackOp save slot).step state).reg 2#5 = state.reg 2#5 ∧
    (stackOp save slot).observe state =
      .baseline [.fetch state.pc 2, (if save then Access.write else Access.read)
        (state.reg 2#5 + BitVec.ofNat 64 (8 * slot.index)) .double] := by
  cases save <;> unfold stackOp <;> reduce_wrapper
  all_goals simp [Ne.symm kept, CPU.reg]

def slotTrace (save : Bool) (base stk : Addr) : Nat → List FrameSlot → List Event
  | _, [] => []
  | off, slot :: rest =>
    observedAt base off 2 [(if save then Access.write else Access.read)
      (stk + BitVec.ofNat 64 (8 * slot.index)) .double] :: slotTrace save base stk (off+2) rest

private theorem frame_ops {save : Bool} {base : Addr} (slots : List FrameSlot) (off : Nat) (state : CPU)
    (pc : state.pc = base + BitVec.ofNat 64 off) (all : ∀ slot ∈ slots, slot.register ≠ 2#5) :
    let program := slots.map (stackOp save)
    follows program state ∧
    (run program state).pc = base + BitVec.ofNat 64 (off + 2 * slots.length) ∧
    (run program state).reg 2#5 = state.reg 2#5 ∧
    observations program state = slotTrace save base (state.reg 2#5) off slots := by
  induction slots generalizing state off with
  | nil => simp [follows, observations, slotTrace, pc]
  | cons slot rest ih =>
    have step := stackOp_facts save slot state (all slot List.mem_cons_self)
    have nextPC : ((stackOp save slot).step state).pc = base + BitVec.ofNat 64 (off+2) := by
      rw [step.2.1, pc, BitVec.ofNat_add, BitVec.add_assoc]
    obtain ⟨follows', endPC, sameSp, trace⟩ :=
      ih (off+2) ((stackOp save slot).step state) nextPC (fun x hx => all x (List.mem_cons_of_mem _ hx))
    have before : follows ((slot :: rest).map (stackOp save)) state := by
      cases rest with
      | nil => trivial
      | cons h t =>
        change ((stackOp save slot).step state).pc = state.pc + BitVec.ofNat 64 (stackOp save slot).width ∧ _
        exact ⟨by rw [step.1, step.2.1], follows'⟩
    refine ⟨before, ?_, sameSp.trans step.2.2.1, ?_⟩
    · simp only [List.map_cons, run_cons, List.length_cons, endPC]
      congr 2
      omega
    · simp only [List.map_cons, observations, slotTrace, step.2.2.2, trace, step.2.2.1, observedAt, pc]

private theorem frame_straight_tail (save : Bool) (slots : List FrameSlot) (tail : List Operation) (s : CPU)
    (all : ∀ slot ∈ slots, slot.register ≠ 2#5)
    (last : follows tail (run (slots.map (stackOp save)) s)) :
    follows (slots.map (stackOp save) ++ tail) s := by
  induction slots generalizing s with
  | nil => exact last
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, run_cons] at last ⊢
    have facts := stackOp_facts save slot s (all slot List.mem_cons_self)
    have endOk := ih ((stackOp save slot).step s) (fun x h => all x (List.mem_cons_of_mem _ h)) last
    cases h : rest.map (stackOp save) ++ tail with
    | nil => trivial
    | cons x remaining =>
      exact ⟨by rw [facts.1, facts.2.1], h ▸ endOk⟩

def spillHead : Operation := scalar (.addi 2#5 2#5 (-112#64)) 2

def spillTail : List Operation := [.baseline (move 9 10), .baseline (move 18 11)]

def restoreTail : List Operation := [scalar (.addi 2#5 2#5 112#64) 2, scalar .ret 2]

theorem spill_parts :
    lift capture = spillHead :: (frameSlots.map (stackOp true) ++ spillTail) := by decide +kernel

theorem restore_parts :
    lift restore = frameSlots.map (stackOp false) ++ restoreTail := by decide +kernel

private theorem spill_head_effect (s : CPU) :
    (spillHead.step s).pc = s.pc + 2#64 ∧ (spillHead.step s).reg 2#5 = savedBase s ∧
      spillHead.observe s = .baseline [.fetch s.pc 2] := by
  unfold spillHead
  reduce_wrapper
  all_goals simp [CPU.reg]

private theorem no_stack_slot : ∀ slot ∈ frameSlots, slot.register ≠ 2#5 := by decide +kernel

theorem capture_straight (s : CPU) : follows (lift capture) s := by
  rw [spill_parts]
  have linear : follows (frameSlots.map (stackOp true) ++ spillTail) (spillHead.step s) :=
    frame_straight_tail true frameSlots spillTail (spillHead.step s) no_stack_slot (by
      generalize run (List.map (stackOp true) frameSlots) (spillHead.step s) = q
      unfold spillTail
      reduce_wrapper)
  exact ⟨(spill_head_effect s).1, linear⟩

theorem restore_straight (s : CPU) : follows (lift restore) s := by
  rw [restore_parts]
  apply frame_straight_tail false frameSlots restoreTail s no_stack_slot
  generalize run (List.map (stackOp false) frameSlots) s = q
  unfold restoreTail
  reduce_wrapper

theorem spill_observes {base : Addr} {s : CPU} (pc : s.pc = base) :
    observations (lift capture) s = spillTrace base (savedBase s) := by
  rw [spill_parts, observations, observations_append]
  obtain ⟨skip, stack, begin⟩ := spill_head_effect s
  have nextPC : (spillHead.step s).pc = base + BitVec.ofNat 64 2 := by rw [skip, pc]
  obtain ⟨_, endPC, _, trace⟩ := frame_ops (save := true) frameSlots 2 (spillHead.step s) nextPC no_stack_slot
  generalize run (List.map (stackOp true) frameSlots) (spillHead.step s) = q at endPC ⊢
  have tailObs : observations spillTail q = [observedAt base 28 2, observedAt base 30 2] := by
    unfold spillTail
    reduce_wrapper
    all_goals simp [endPC, frameSlots, BitVec.add_assoc]
  rw [begin, pc, trace, stack, tailObs]
  simp [spillTrace, slotTrace, frameSlots, frameSlot, List.range_succ, observedAt, Nat.add_assoc]

theorem restore_observes {base : Addr} {off : Nat} {s : CPU} (pc : s.pc = base + BitVec.ofNat 64 off) :
    observations (lift restore) s = restoreTrace base off (s.reg 2#5) := by
  rw [restore_parts, observations_append]
  obtain ⟨_, endPC, _, trace⟩ := frame_ops (save := false) frameSlots off s pc no_stack_slot
  generalize run (List.map (stackOp false) frameSlots) s = q at endPC ⊢
  have tailObs : observations restoreTail q = [observedAt base (off+26) 2, observedAt base (off+28) 2] := by
    unfold restoreTail
    reduce_wrapper
    all_goals simp [endPC, frameSlots, BitVec.ofNat_add, BitVec.add_assoc]
  rw [trace, tailObs]
  simp [restoreTrace, slotTrace, frameSlots, frameSlot, List.range_succ, BitVec.ofNat_add, BitVec.add_assoc,
    observedAt, Nat.add_assoc]

theorem call_straight (s : CPU) : follows (lift delegate) s := by
  reduce_wrapper

theorem call_observes {base : Addr} {s : CPU} (pc : s.pc = base + 228#64) :
    observations (lift delegate) s = callTrace base := by
  unfold callTrace
  reduce_wrapper
  all_goals simp [pc, BitVec.add_assoc]

theorem delegate_effect {base : Addr} {s t : CPU} (pc : t.pc = base + 228#64)
    (frame : ScanFrame (runDecoded capture s) t) :
    Arrival base s (runDecoded delegate t) := by
  have cap := capture_effect s
  simp (config := {decide := true}) [delegate, runDecoded, move, Crypto.BlsG1InSubgroup.RISCV64.linkedCall,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  constructor <;> simp (config := {decide := true}) [pc, pointBase, Image.riscvPointDelta,
    BitVec.add_assoc, CPU.reg, CPU.put, CPU.advance]
  · exact frame.stack.trans cap.stack
  · exact frame.input.trans cap.input
  · exact frame.output.trans cap.output
  · exact frame.output.trans cap.output

end Crypto.KzgValidateG1.RISCV64
