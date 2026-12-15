import Proofs.BlsG2Add.ARMChild

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Add.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (Callee)
open Crypto.BlsFp6Mul (reduced)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted decodeAt fragment_replay)

structure AtWrapper (base : Word) (initial state : Arm64.State) (offset : Nat) : Prop where
  pointers : Pointers (layout initial) state
  pc : state.pc = base + BitVec.ofNat 64 offset
  live : state.status = .Running
  code : ImagesLoaded base state
  context : Context base initial state

def operationOutput (base : Word) (stage : Stage) (offset : Nat) (s : Arm64.State) :=
  childOutput base stage (entered stage offset s)

structure StageReplay (base : Word) (stage : Stage) (off : Nat) (s : Arm64.State)
    (events : List InstructionObservation) : Prop where
  fragments : ∃ head tail,
    Replay (Image.wrapper.program base) s (arguments stage) head (stateArgs stage s) ∧
    ChildTrace base (entered stage off s) (operationOutput base stage off s) (stage.callee) tail ∧
    events = head ++ [instructionObservation (call stage off) (stateArgs stage s)] ++ tail
  frame : Crypto.AES128CTR.ARM64.RegisterFrame protectedRegister (entered stage off s) (operationOutput base stage off s)

theorem one_stage {base : Word} {s : Arm64.State} {offset : Nat}
    (c : Invocation base) (baseAligned : base.toNat % 4 = 0) (stage : Stage)
    (atStart : AtWrapper base c.cpu s (offset - 4 * (arguments stage).length))
    (enough : 4 * (arguments stage).length ≤ offset) (fit : offset < 2^64)
    (offsetAligned : offset % 4 = 0)
    (argumentsFit : checkStraightLine program (offset - 4 * (arguments stage).length) (arguments stage) = true)
    (branchFit : decodeAt program offset = some (call stage offset))
    (fresh : stage.fresh)
    (left : reduced (operandValue (layout c.cpu) s.mem stage.left))
    (right : reduced (operandValue (layout c.cpu) s.mem stage.right)) :
    let out := operationOutput base stage offset s
    ∃ trace, LinkedExecution base s trace out ∧ StageReplay base stage offset s trace ∧
      StageEffect (layout c.cpu) stage s.mem out.mem ∧ AtWrapper base c.cpu out (offset+4) := by
  let entry := entered stage offset s
  obtain ⟨pointers, dst, src, rhs, same, entryLive, entryPC, ret⟩ :=
    entered_effect (layout c.cpu) stage s atStart.pointers base offset enough atStart.pc
  have returnAligned : (entry.readReg64 .lr).toNat % 4 = 0 := by
    rw [ret, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),
      Nat.add_mod, baseAligned, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
    omega
  have position : AtChild base (layout c.cpu) stage entry :=
    ⟨entryPC.trans (callee_location base stage.callee).symm, pointers, by split <;> rename_i h <;> simpa [h] using dst, src, rhs, returnAligned, entryLive.trans atStart.live⟩
  have context : Context base c.cpu entry := by
    constructor <;> rw [same]
    exacts [atStart.context.perms, atStart.context.readable, atStart.context.modulus,
      atStart.context.inverse, atStart.context.squared, atStart.context.squareModulus, atStart.context.squareInv]
  obtain ⟨tail, ran⟩ := run_child c stage (fun image => by rw [same]; exact atStart.code image)
    context position fresh (by rwa [same]) (by rwa [same])
  have prepared := argument_effect (layout c.cpu) stage s atStart.pointers
  have argsLive : (stateArgs stage s).status = .Running := prepared.live.trans atStart.live
  obtain ⟨head, firstRun⟩ := fragment_replay argumentsFit atStart.pc (atStart.code .wrapper) argsLive
  have argsAllowed := checkStraightLine_permitted argumentsFit
  have firstPath := replay_linked (routine := .wrapper) firstRun argsAllowed
  have argsPC : (stateArgs stage s).pc = base + BitVec.ofNat 64 offset := by
    rw [prepared.pc, atStart.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have branch := linked_call (stage := stage) argsPC fit argsLive (firstPath.keeps_code atStart.code .wrapper) branchFit
  have path := (firstPath.append branch).append ran.path
  have effect := ran.effect
  rw [same] at effect
  exact ⟨_, path, ⟨⟨_, _, firstRun, ran.replay, rfl⟩, ran.frame⟩, effect,
    ⟨ran.pointers, ran.returned.trans ret, ran.live, LinkedExecution.keeps_code path atStart.code,
      atStart.context.after_child c path effect⟩⟩

end Crypto.BlsG2Add.ARM64
