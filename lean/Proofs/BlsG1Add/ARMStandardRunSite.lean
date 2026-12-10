import Proofs.BlsG1Add.ARMStandardChild
import Proofs.BlsG1Add.ARMStandardEntry
import Proofs.BlsFp2Mul.ScalarMemory

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.ARM64 (layout Pointers)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree fieldRegion)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted decodeAt fragment_replay)
open Crypto.ChaCha20.ARM64 (execute)


theorem Context.after_child {base : Word} {i a b : Arm64.State} {stage : Stage}
    (c : Invocation base) (context : Context base i a)
    (state : ChildResult (layout c.cpu) stage a b) : Context base i b := by
  have same (op : Operation) (p : Word) (pool : (constantPool base op).Contains p) : b.mem.cells p = a.mem.cells p := by
    apply state.effect.frame
    · exact fun hit => c.stackPool op p ⟨spill_inside c p hit, pool⟩
    · exact fun hit => c.stackPool op p ⟨work_inside c p (workSlot_inside (layout_valid c) stage.output p hit), pool⟩
  refine ⟨fun p => (state.perms p).trans (context.perms p), fun p n h => state.reads p n (context.readable p n h), ?_, ?_⟩
  · intro op
    rw [← context.modulus op]
    have size : 48 ≤ (constantPool base op).bytes := by cases op <;> simp [constantPool]
    have fieldValid : (fieldRegion (constantPool base op).base).Valid := by
      have fit := c.poolValid op
      change (constantPool base op).base.toNat + (constantPool base op).bytes ≤ 2^64 at fit
      change (constantPool base op).base.toNat + 48 ≤ 2^64
      omega
    apply read_field_agree _ fieldValid
    intro p inside
    apply same op
    change (constantPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (constantPool base op).base.toNat + 48 at inside
    change (constantPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (constantPool base op).base.toNat + (constantPool base op).bytes
    omega
  · rw [← context.inverse]
    apply read64_eq_of_cells
    intro j
    apply same .mul
    rw [show 48#64 = BitVec.ofNat 64 48 by rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.poolValid .mul) _ (by change 48+j.val < 56; have := j.isLt; omega)

theorem loaded_after_replay {base : Word} {s t : Arm64.State} {code : List Arm64.Instr}
    {program : Arm64.Program} {events : List InstructionObservation}
    (run : Replay program s code events t)
    (allowed : code.all Crypto.Poly1305.ARM64.localInstruction = true)
    (loaded : ImagesLoaded base s) : ImagesLoaded base t := by
  induction run with
  | nil => exact loaded
  | @step cpu _ instruction _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact ih allowed.2 (fun image => Crypto.Poly1305.ARM64.local_codeLoaded instruction allowed.1 cpu (loaded image))

structure AtWrapper (base : Word) (initial state : Arm64.State) (offset : Nat) : Prop where
  pointers : Pointers (layout initial) state
  pc : state.pc = base + BitVec.ofNat 64 offset
  live : state.status = .Running
  code : ImagesLoaded base state
  context : Context base initial state

def childOutput (stage : Stage) (offset : Nat) (s : Arm64.State) :=
  runDecoded (childCode stage.operation) (entered stage offset s)

structure StageReplay (base : Word) (stage : Stage) (off : Nat) (s : Arm64.State)
    (events : List InstructionObservation) : Prop where
  fragments : ∃ head tail,
    Replay (Image.wrapper.program base) s (arguments stage) head (stateArgs stage s) ∧
    Replay ((child stage.operation).program base) (entered stage off s) (childCode stage.operation) tail
      (childOutput stage off s) ∧
    events = head ++ [instructionObservation (call (delta stage.operation) off) (stateArgs stage s)] ++ tail
  zero : (childOutput stage off s).readReg64 .x0 = 0#64

private theorem child_replay (base : Word) (op : Operation) (s : Arm64.State)
    (position : s.pc = ((child op).program base).base)
    (code : ((child op).program base).CodeLoaded s.mem)
    (live : (runDecoded (childCode op) s).status = .Running) :
    ∃ trace, Replay ((child op).program base) s (childCode op) trace (runDecoded (childCode op) s) := by
  cases op
  · exact fragment_replay (off := 0) (by decide +kernel) (by simpa using position) code live
  · exact fragment_replay (off := 0) (by decide +kernel) (by simpa using position) code live
  · exact fragment_replay (off := 0) Crypto.BlsFpMul.ARM64.StandardCall.image_decodes (by simpa using position) code live

private theorem child_allowed (op : Operation) :
    (childCode op).all Crypto.Poly1305.ARM64.localInstruction = true := by
  cases op
  · decide +kernel
  · decide +kernel
  · exact Crypto.BlsFpMul.ARM64.StandardCall.allowedCode

theorem one_stage {base : Word} {s : Arm64.State} {offset : Nat}
    (c : Invocation base) (stage : Stage) (atStart : AtWrapper base c.cpu s (offset-12))
    (enough : 12 ≤ offset) (fit : offset < 2^64)
    (argumentsFit : checkStraightLine program (offset-12) (arguments stage) = true)
    (branchFit : decodeAt program offset = some (call (delta stage.operation) offset))
    (left : operandValue (layout c.cpu) s.mem stage.left < modulus)
    (right : operandValue (layout c.cpu) s.mem stage.right < modulus) :
    let out := childOutput stage offset s
    ∃ trace, LinkedExecution base s trace out ∧ StageReplay base stage offset s trace ∧
      StageEffect (layout c.cpu) stage s.mem out.mem ∧ AtWrapper base c.cpu out (offset+4) := by
  let entry := entered stage offset s
  let out := childOutput stage offset s
  obtain ⟨pointers, dst, src, rhs, same, entryLive, entryPC, ret⟩ :=
    entered_effect (layout c.cpu) stage s atStart.pointers base offset enough atStart.pc
  have position : AtChild base (layout c.cpu) stage entry := ⟨entryPC, pointers, dst, src, rhs⟩
  have context : Context base c.cpu entry := by
    constructor <;> rw [same]
    exacts [atStart.context.perms, atStart.context.readable, atStart.context.modulus, atStart.context.inverse]
  have ran : ChildResult (layout c.cpu) stage entry out :=
    run_child c position context (by rwa [same]) (by rwa [same])
  have outLive : out.status = .Running := ran.live.trans (entryLive.trans atStart.live)
  have prepared := argument_effect (layout c.cpu) stage s atStart.pointers
  have argsLive : (stateArgs stage s).status = .Running := prepared.live.trans atStart.live
  obtain ⟨first, firstRun⟩ := fragment_replay argumentsFit atStart.pc (atStart.code .wrapper) argsLive
  have argsAllowed := checkStraightLine_permitted argumentsFit
  have argsLoaded := loaded_after_replay firstRun argsAllowed atStart.code
  have argsPC : (stateArgs stage s).pc = base + BitVec.ofNat 64 offset := by
    rw [prepared.pc, atStart.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have branch := linked_call (stage := stage) argsPC fit argsLive (argsLoaded .wrapper) branchFit
  have loaded : ImagesLoaded base entry := fun image => by rw [same]; exact atStart.code image
  have imageBase := child_base base stage.operation
  obtain ⟨tail, tailRun⟩ := child_replay base stage.operation entry (entryPC.trans imageBase.symm)
    (loaded _) outLive
  have childAllowed := child_allowed stage.operation
  have finish := loaded_after_replay tailRun childAllowed loaded
  have effect := ran.effect
  rw [same] at effect
  exact ⟨_, ((replay_linked (routine := .wrapper) firstRun argsAllowed).append branch).append
      (replay_linked (routine := child stage.operation) tailRun childAllowed),
    ⟨⟨_, _, firstRun, tailRun, rfl⟩, ran.zero⟩, effect,
    ⟨ran.pointers, ran.returned.trans ret, outLive, finish, context.after_child c ran⟩⟩

end Crypto.BlsG1Add.Standard.ARM64
