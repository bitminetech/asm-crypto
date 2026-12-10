import Proofs.BlsG1Add.X86ADXDispatch

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (byteView byteView_write64 Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.Keccak256 (byteLength)

theorem enter_frame {base : Val} (c : Invocation base) {before s : Cpu} {off : Nat}
    (mem : s.mem = before.mem.writeSize .q (callSlot c.cpu).base (resume base off))
    (p : Val) (away : ¬(layout c.cpu).spill.Contains p) :
    (byteView s.mem).cells p = (byteView before.mem).cells p := by
  rw [mem,byteView_write64]
  apply write64_cells_outside
  apply caller_outside_delta _ (call_slot_valid c)
  intro hit
  exact away (call_slot_inside c p hit)


def outputState (base : Val) (stage : Stage) (off : Nat) (s : Cpu) :=
  execute (leafCode stage.operation) (nestedEntry base stage off s)

structure AtWrapper {base : Val} (c : Invocation base) (s : Cpu) (off : Nat) : Prop where
  ready : BeforeSite base c s off
  pool : Pool base s

structure StageWalk {base : Val} (c : Invocation base) (stage : Stage) (off : Nat)
    (s : Cpu) (events : List Event) : Prop where
  fragments : ∃ before body,
    LinkedReplay (family base) c.authority s before (nestedEntry base stage off s) ∧
    before.length = (arguments stage).length+1 ∧
    before = wrapperEvents (arguments stage) s ++
      [((prepared stage s).rip, call stage off, [⟨true,(prepared stage s).regs.get .rsp-8#64,8⟩])] ∧
    AtLeaf (layout c.cpu) stage (nestedEntry base stage off s) ∧
    (nestedEntry base stage off s).rip = callee base stage ∧
    LeafReplay c stage.operation (nestedEntry base stage off s) body ∧
    events = before ++ body

theorem run_site {base : Val} (c : Invocation base) (stage : Stage) {off site : Nat} {s : Cpu}
    (atStart : AtWrapper c s off) (address : off + argumentBytes stage = site)
    (checked : checkFragment off (arguments stage) = true)
    (decoded : instructionAt site = some (call stage site))
    (fits : site+5 ≤ byteLength StandardImage.x86ADXInstructions) (bound : site < 2^64)
    (calleeOK : canonical (callee base stage) = true) (returnOK : canonical (resume base site) = true)
    (left : operandValue (layout c.cpu) (byteView s.mem) stage.left < modulus)
    (right : operandValue (layout c.cpu) (byteView s.mem) stage.right < modulus) :
    let out := outputState base stage site s
    ∃ trace, LinkedReplay (family base) c.authority s trace out ∧ StageWalk c stage site s trace ∧
      AtWrapper c out (site+5) ∧ StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem) := by
  let entry := nestedEntry base stage site s
  let out := outputState base stage site s
  obtain ⟨prefixTrace,head,count,seen,placedOn,maps,live,pc,mem⟩ :=
    enter_call c stage atStart.ready address checked decoded fits bound calleeOK
  have returnLink := after_call_link c placedOn mem
  have safe : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true := by
    rw [returnLink]; exact returnOK
  have frame := enter_frame c mem
  have same (operand : Operand) :
      operandValue (layout c.cpu) (byteView entry.mem) operand =
        operandValue (layout c.cpu) (byteView s.mem) operand := by
    unfold operandValue
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ (by have v := (region_operand c operand).1; cases operand <;> exact v)
    intro p here
    have within : (operand.region (layout c.cpu)).Contains p := by cases operand <;> exact here
    exact frame p (fun hit => spill_operand c operand p ⟨hit,within⟩)
  obtain ⟨bodyTrace,body,ordinary,effect,rbx,rbp,r12,stack,back,active,zero⟩ :=
    child_pipeline c placedOn maps pc live (pool_kept c head atStart.pool) safe
      ((same stage.left).symm ▸ left) ((same stage.right).symm ▸ right)
  have value : StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem) := by
    refine ⟨?_, ?_⟩
    · change temporaryValue (layout c.cpu) (byteView (execute (leafCode stage.operation) entry).mem) stage.output = _
      rw [effect.output,same,same]
    · intro p noSpill noResult
      exact (effect.frame p noSpill noResult).trans (frame p noSpill)
  have both := head.append body
  have sp : out.regs.get .rsp = (layout c.cpu).work := by
    change (execute (leafCode stage.operation) entry).regs.get .rsp = _
    rw [stack,placedOn.stack,BitVec.sub_add_cancel]
  have returned : out.rip = base+BitVec.ofNat 64 (site+5) := back.trans returnLink
  have pointers : Pointers (layout c.cpu) out := ⟨rbx.trans placedOn.first,rbp.trans placedOn.second,r12.trans placedOn.output,sp⟩
  exact ⟨_,both,⟨_,_,head,count,seen,placedOn,pc,ordinary,rfl⟩,
    ⟨⟨returned,pointers,atStart.ready.placed.after both c.codeRights,active⟩,
      pool_kept c body (pool_kept c head atStart.pool)⟩,value⟩

end Crypto.BlsG1Add.Standard.X86_64.ADX
