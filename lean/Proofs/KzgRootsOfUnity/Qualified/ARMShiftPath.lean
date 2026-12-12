import Proofs.KzgRootsOfUnity.Qualified.ARMLiteral
import Proofs.Poly1305.ARM64MacTraceModel

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation dataAccesses CPUProjection GlobalTail)
open Crypto.ARM64.Linked (LinkedExecution PureOperation Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (decodeAt localInstruction checkStraightLine fragment_replay checkStraightLine_permitted)

private structure Sequential (op : Instr) : Prop where
  allowed : Operation op
  programCounter : ∀ s, (execute op s).pc = s.pc + 4#64
  memory : ∀ s, (execute op s).mem = s.mem
  running : ∀ s, (execute op s).status = s.status

private def checked : Nat → List Instr → Bool
  | _, [] => true
  | offset, instruction :: tail =>
      decide (offset < 2 ^ 64 ∧ decodeAt image offset = some instruction) && checked (offset + 4) tail

private theorem schedule {base : Word} {offset : Nat} {code : List Instr} {s : State}
    (exactCode : checked offset code = true) (instructions : ∀ op ∈ code, Sequential op)
    (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents code s) (runDecoded code s) := by
  induction code generalizing s offset with
  | nil => exact .nil _ live
  | cons op tail ih =>
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at exactCode
    have spec := instructions op (by simp)
    have nextLive : (execute op s).status = .Running := (spec.running _).trans live
    have nextCode : (imageAt base .roots).CodeLoaded (execute op s).mem := (spec.memory _).symm ▸ loaded
    have nextPc : (execute op s).pc = base + BitVec.ofNat 64 (offset + 4) := by
      rw [spec.programCounter, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have back := ih exactCode.2 (fun i hi => instructions i (by simp [hi]))
      nextPc nextCode nextLive
    have front := wrapper_step pc exactCode.1.1 exactCode.1.2 loaded live spec.allowed nextLive
    exact front.append back

private theorem right_spec (destination : Reg) : Sequential (.dataProc2 .W64 .LSRV destination destination .x9) := by
  refine ⟨.pure (PureOperation.variableShiftRight64 _ _ _), ?_, ?_, ?_⟩
  all_goals intro s; rw [execute, shift_right_exec]; cases destination <;> rfl

private theorem left_spec (source : Reg) : Sequential (.dataProc2 .W64 .LSLV .x16 source .x10) := by
  refine ⟨.pure (pure_lsl _ _ _), ?_, ?_, ?_⟩
  all_goals intro s; rw [execute, shift_left_exec]; rfl

private theorem or_spec (destination : Reg) :
    Sequential (.logicalShift .W64 .ORR destination destination .x16 .LSL 0) := by
  have allowed : localInstruction (.logicalShift .W64 .ORR destination destination .x16 .LSL 0) = true := rfl
  refine ⟨.localStep allowed, ?_, ?_, ?_⟩
  all_goals intro s; rw [execute, shift_or_exec]; cases destination <;> rfl

theorem exponent_shift_canonical {base : Word} {s : State} (pc : s.pc = base + 0x44#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents exponentShift s) (afterExponentShift s) := by
  have exactCode : checked 0x44 exponentShift = true := by decide +kernel
  have specs (op : Instr) (inShift : op ∈ exponentShift) : Sequential op := by
    simp only [exponentShift, crossShift, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at inShift
    rcases inShift with h | h | h | h | h | h | h | h | h | h <;> subst op
    all_goals first | exact right_spec _ | exact left_spec _ | exact or_spec _
  exact schedule exactCode specs pc loaded live

theorem exponent_shift_path {base : Word} {s : State} (pc : s.pc = base + 0x44#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 10 ∧ LinkedExecution (imageAt base) s events (afterExponentShift s) :=
  ⟨_, (decodedEvents_length _ _).trans rfl, exponent_shift_canonical pc loaded live⟩

private theorem count_zeros_spec : Sequential (.dataProc1 .W64 .CLZ .x9 .x20) := by
  have effect : PureOperation (.dataProc1 .W64 .CLZ .x9 .x20) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s; simp [dataAccesses]
    · intro s; rfl
    · intro s; cases s; rfl
    · intro s; cases s; rfl
  exact ⟨.pure effect, fun _ => rfl, effect.keepsMemory, fun _ => rfl⟩

theorem order_canonical {base : Word} {s : State} (pc : s.pc = base + 0x28#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents orderCode s) (afterOrder s) := by
  let head : Instr := .dataProc1 .W64 .CLZ .x9 .x20
  let tail := orderCode.drop 1
  let next := execute head s
  have headDecode : decodeAt image 0x28 = some head := by decide +kernel
  have tailDecode : checkStraightLine image 0x2c tail = true := by decide +kernel
  have nextPc : next.pc = base + 0x2c#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have nextLoaded : (imageAt base .roots).CodeLoaded next.mem := loaded
  have nextLive : next.status = .Running := live
  have endLive : (runDecoded tail next).status = .Running := by
    change (afterOrder s).status = _
    exact live
  have first := wrapper_step pc (by decide) headDecode loaded live count_zeros_spec.allowed nextLive
  obtain ⟨events, rest⟩ := fragment_replay tailDecode nextPc nextLoaded endLive
  have canonical := rest.decoded_events
  rw [canonical] at rest
  exact first.append (Crypto.ARM64.Linked.replay_linked (routine := Code.roots) rest
    (checkStraightLine_permitted tailDecode))

theorem order_path {base : Word} {s : State} (pc : s.pc = base + 0x28#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 4 ∧ LinkedExecution (imageAt base) s events (afterOrder s) :=
  ⟨_, (decodedEvents_length _ _).trans rfl, order_canonical pc loaded live⟩

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
