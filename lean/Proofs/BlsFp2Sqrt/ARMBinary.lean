import Proofs.BlsFp2Sqrt.ARMScalarStage

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldRegion fieldValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.Poly1305.ARM64 (Replay)

def rightAddress (base : Address) (s : State) (site : CallSite) : Address :=
  if site.half then (halfArea base).base
  else ((site.thirdArg.getD (.work 0)).address base s)

private theorem right_argument {base : Address} {origin e : State} {site : CallSite}
    (entry : Entered base origin e site) (third : site.half = true ∨ site.thirdArg.isSome = true) :
    e.readReg64 .x2 = rightAddress base origin site := by
  unfold rightAddress
  split
  · exact entry.half (by assumption)
  · rcases third with half | present
    · contradiction
    · cases available : site.thirdArg with
      | none => simp [available] at present
      | some operand =>
        exact entry.arg2 operand available

private theorem readable_right {base : Address} (c : Invocation base) {s : State} {site : CallSite}
    (ctx : Context base c.cpu s) : Readable base c.cpu s (rightAddress base c.cpu site) := by
  unfold rightAddress
  split
  · exact half_readable c ctx
  · exact operand_readable c ctx _

private theorem mul_memory {base : Address} (c : Invocation base) {s : State}
    (pointers : Pointers base c.cpu s) (p : Address) (outside : ¬(childArea c.cpu).Contains p) :
    (BlsFpMul.ARM64.frameMemory s).cells p = s.mem.cells p := by
  have apart : ¬(nestedFrame s 32).Contains p :=
    fun hit => outside (nested_frame_inside c pointers 32 (by decide) p hit)
  have delta := caller_outside_delta _ (nested_frame_valid c pointers 32 (by decide)) p apart
  unfold BlsFpMul.ARM64.frameMemory
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ delta

def leftValue (base : Address) (origin s : State) (site : CallSite) : Nat :=
  fieldValue s.mem (site.secondArg.address base origin)

def rightValue (base : Address) (origin s : State) (site : CallSite) : Nat :=
  fieldValue s.mem (rightAddress base origin site)

theorem product_stage {base : Address} (c : Invocation base) {s : State} (site : CallSite)
    (member : site ∈ callSites) (operation : site.routine = .multiply)
    (before : Cursor base c.cpu s site.start) (target : Fin 4) (writes : site.firstArg = .work target)
    (third : site.half = true ∨ site.thirdArg.isSome = true)
    (canonical : rightValue base c.cpu s site < modulus) :
    ∃ out first child, LinkedExecution (imageAt base) s (first ++ child) out ∧
      Dispatch base c.cpu s site first ∧
      Replay (imageAt base .multiply) (called site s) BlsFpMul.ARM64.code child out ∧
      Updated base c.cpu s out site.offset target
        (BlsFpMul.referenceValue (leftValue base c.cpu s site) (rightValue base c.cpu s site)) := by
  obtain ⟨front, entered⟩ := dispatch before.pointers before.pc before.live
    (work_aligned c before.pointers) c.alignedPC before.context member
  let e := called site s
  have ctx := call_context c before.context entered
  have pc : e.pc = mulAt base := by rw [entered.entry.pc, operation]; rfl
  have dst : e.readReg64 .x0 = (slot c.cpu target).base := by rw [entered.entry.arg0, writes]; rfl
  have right := right_argument entered.entry third
  have leftReadable := (entered.entry.arg1).symm ▸ operand_readable c ctx site.secondArg
  have rightReadable := right.symm ▸ readable_right (site := site) c ctx
  have leftNumber : fieldValue e.mem (e.readReg64 .x1) = leftValue base c.cpu s site := by
    rw [entered.entry.arg1, entered.memory]
    rfl
  have rightNumber : fieldValue e.mem (e.readReg64 .x2) = rightValue base c.cpu s site := by
    rw [right, entered.memory]
    rfl
  have operands := multiply_operands c ctx pc target entered.entry.pointers dst leftReadable
    rightReadable (rightNumber.symm ▸ canonical)
  obtain ⟨inner, replay, body, ⟨result⟩⟩ := product_run pc (ctx.loaded .multiply)
    entered.entry.live operands (dst.symm ▸ slot_valid c target)
  obtain ⟨path, updated⟩ := complete_scalar c before member entered body target writes result
    (mul_memory c entered.entry.pointers)
  rw [leftNumber, rightNumber] at updated
  exact ⟨_, _, _, path, entered, replay, updated⟩

theorem addition_stage {base : Address} (c : Invocation base) {s : State} (site : CallSite)
    (member : site ∈ callSites) (operation : site.routine = .addition)
    (before : Cursor base c.cpu s site.start) (target : Fin 4) (writes : site.firstArg = .work target)
    (third : site.half = true ∨ site.thirdArg.isSome = true)
    (canonicalLeft : leftValue base c.cpu s site < modulus)
    (canonicalRight : rightValue base c.cpu s site < modulus) :
    ∃ out first child, LinkedExecution (imageAt base) s (first ++ child) out ∧
      Dispatch base c.cpu s site first ∧
      Replay (imageAt base .addition) (called site s) BlsFpAdd.ARM64.code child out ∧
      Updated base c.cpu s out site.offset target
        ((leftValue base c.cpu s site + rightValue base c.cpu s site) % modulus) := by
  obtain ⟨front, entered⟩ := dispatch before.pointers before.pc before.live
    (work_aligned c before.pointers) c.alignedPC before.context member
  let e := called site s
  have ctx := call_context c before.context entered
  have pc : e.pc = addAt base := by rw [entered.entry.pc, operation]; rfl
  have dst : e.readReg64 .x0 = (slot c.cpu target).base := by rw [entered.entry.arg0, writes]; rfl
  have right := right_argument entered.entry third
  have leftReadable := (entered.entry.arg1).symm ▸ operand_readable c ctx site.secondArg
  have rightReadable := right.symm ▸ readable_right (site := site) c ctx
  have leftNumber : fieldValue e.mem (e.readReg64 .x1) = leftValue base c.cpu s site := by
    rw [entered.entry.arg1, entered.memory]
    rfl
  have rightNumber : fieldValue e.mem (e.readReg64 .x2) = rightValue base c.cpu s site := by
    rw [right, entered.memory]
    rfl
  have operands := addition_operands c ctx pc target dst leftReadable rightReadable
    (leftNumber.symm ▸ canonicalLeft) (rightNumber.symm ▸ canonicalRight)
  obtain ⟨inner, replay, body, ⟨result⟩⟩ := addition_run pc (ctx.loaded .addition)
    entered.entry.live operands (dst.symm ▸ slot_valid c target)
  obtain ⟨path, updated⟩ := complete_scalar c before member entered body target writes result (fun _ _ => rfl)
  rw [leftNumber, rightNumber] at updated
  exact ⟨_, _, _, path, entered, replay, updated⟩

end Crypto.BlsFp2Sqrt.ARM64
