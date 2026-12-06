import Proofs.BlsG1AddAffine.X86LeafAddSub
import Proofs.BlsG1AddAffine.X86LeafMul

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (Operation)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64 Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFp2Mul.X86_64 (ScalarResult CapturedRegisters backingMemory)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

attribute [local irreducible] execute nestedEntry

def leafCode : Operation → List Instr
  | .add => Crypto.BlsFpAdd.X86_64.code
  | .sub => Crypto.BlsFpSub.X86_64.program
  | .mul => Crypto.BlsFpMul.X86_64.code

structure Pool (base : Val) (s : Cpu) : Prop where
  modulus : memoryWords s (poolRegion base).base = modulusWords
  inverse : s.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem initial_pool {base : Val} (c : Invocation base) : Pool base c.cpu :=
  ⟨(words_view _ _).trans c.modulusMatches,c.inverseMatches⟩

theorem pool_kept {base : Val} (c : Invocation base) {s t : Cpu} {trace : List Event}
    (walk : LinkedReplay (family base) c.authority s trace t) (initial : Pool base s) : Pool base t := by
  have pointwise (p : Val) (h : (poolRegion base).Contains p) :
      (byteView t.mem).cells p = (byteView s.mem).cells p := by
    have equal : t.mem.read p = s.mem.read p := by
      apply walk.keeps_unwritable
      intro w
      rcases c.scopeAuthority.write p w with dest | stack
      · exact c.outPool p ⟨dest,h⟩
      · exact c.stackPool p ⟨stack,h⟩
    simp only [byteView, Arm64.Memory.ofFn, equal]
  constructor
  · rw [words_view, ← initial.modulus, words_view]
    have valid : (fieldRegion (poolRegion base).base).Valid := by
      have h := c.poolValid
      change (poolRegion base).base.toNat+104 ≤ 2^64 at h
      change (poolRegion base).base.toNat+48 ≤ 2^64
      omega
    apply read_field_agree _ valid
    intro p inside
    apply pointwise
    change (poolRegion base).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion base).base.toNat+48 at inside
    exact ⟨inside.1,by change p.toNat < (poolRegion base).base.toNat+104; omega⟩
  · rw [byteView_read64, ← initial.inverse,byteView_read64]
    apply read64_eq_of_cells
    intro (j : Fin 8)
    apply pointwise
    rw [show 48#64 = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by change (48 : Nat) + j.val < 104; have := j.isLt; omega)

theorem enter_frame {base : Val} (c : Invocation base) {before s : Cpu} {off : Nat}
    (mem : s.mem = before.mem.writeSize .q (callSlot c.cpu).base (resume base off))
    (p : Val) (away : ¬(layout c.cpu).spill.Contains p) :
    (byteView s.mem).cells p = (byteView before.mem).cells p := by
  rw [mem,byteView_write64]
  apply write64_cells_outside
  apply caller_outside_delta _ (call_slot_valid c)
  intro hit
  exact away (call_slot_inside c p hit)

theorem canonical_operand {base : Val} (c : Invocation base) {before s : Cpu} {stage : Stage}
    (atLeaf : AtLeaf (layout c.cpu) stage s) (frame : ∀ p, ¬(layout c.cpu).spill.Contains p →
      (byteView s.mem).cells p = (byteView before.mem).cells p)
    (left : operandValue (layout c.cpu) (byteView before.mem) stage.left < modulus)
    (right : operandValue (layout c.cpu) (byteView before.mem) stage.right < modulus) :
    (memoryWords s (s.regs.get .rsi)).value < modulus ∧ (memoryWords s (s.regs.get .rdx)).value < modulus := by
  have same (operand : Operand) :
      readWords (byteView s.mem) (operand.region (layout c.cpu)).base =
        readWords (byteView before.mem) (operand.region (layout c.cpu)).base := by
    have good : (fieldRegion (operand.region (layout c.cpu)).base).Valid := by
      have v := (region_operand c operand).1
      cases operand <;> exact v
    apply read_field_agree _ good
    intro p here
    have within : (operand.region (layout c.cpu)).Contains p := by cases operand <;> exact here
    exact frame p (fun hit => spill_operand c operand p ⟨hit,within⟩)
  constructor
  · rw [words_view,atLeaf.left,same]; exact left
  · rw [words_view,atLeaf.right,same]; exact right

def outputState (base : Val) (stage : Stage) (off : Nat) (s : Cpu) :=
  execute (leafCode stage.operation) (nestedEntry base stage off s)

structure LeafReplay {base : Val} (c : Invocation base) (op : Operation)
    (s : Cpu) (events : List Event) : Prop where
  native : match op with
    | .add => Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.x86Instructions (Image.add.address base)
        c.authority s Crypto.BlsFpAdd.X86_64.code events (execute (leafCode .add) s)
    | .sub => Crypto.X86_64.FieldReplay.Replay Image.sub.decoder Crypto.BlsFpSub.x86Instructions (Image.sub.address base)
        c.authority s Crypto.BlsFpSub.X86_64.program events (execute (leafCode .sub) s)
    | .mul => Crypto.BlsFpMul.X86_64.Inputs s (Image.mul.address base) ∧
        events = Crypto.BlsFpMul.X86_64.observe Crypto.BlsFpMul.X86_64.code s

theorem dispatch_leaf {base : Val} (c : Invocation base) (stage : Stage) {s entry : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) stage entry) (placed : Placed base entry)
    (pc : entry.rip = callee base stage) (live : entry.ms = none) (pool : Pool base entry)
    (ret : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true)
    (frame : ∀ p, ¬(layout c.cpu).spill.Contains p → (byteView entry.mem).cells p = (byteView s.mem).cells p)
    (left : operandValue (layout c.cpu) (byteView s.mem) stage.left < modulus)
    (right : operandValue (layout c.cpu) (byteView s.mem) stage.right < modulus) :
    let out := execute (leafCode stage.operation) entry
    ∃ events, LinkedReplay (family base) c.authority entry events out ∧
      LeafReplay c stage.operation entry events ∧
      Nonempty (ScalarResult (scalarOperation stage.operation) entry out) ∧ CapturedRegisters entry out ∧
      StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem) := by
  obtain ⟨leftWord,rightWord⟩ := canonical_operand c atLeaf frame left right
  have wx := (c.codeRights .wrapper).separate
  rcases stage with ⟨op,i,a,b⟩
  cases op with
  | add =>
    obtain ⟨events,path,view,⟨result⟩,regs⟩ := run_add c atLeaf placed pc live pool.modulus leftWord rightWord wx ret
    exact ⟨events,path,⟨view⟩,⟨result⟩,regs,scalar_to_stage atLeaf (layout_valid c) result frame frame⟩
  | sub =>
    obtain ⟨events,path,view,⟨result⟩,regs⟩ := run_sub c atLeaf placed pc live pool.modulus leftWord rightWord wx ret
    exact ⟨events,path,⟨view⟩,⟨result⟩,regs,scalar_to_stage atLeaf (layout_valid c) result frame frame⟩
  | mul =>
    obtain ⟨events,path,⟨result⟩,regs,input,view⟩ := run_mul c atLeaf placed pc live pool.modulus pool.inverse rightWord ret
    have backing (p : Val) (away : ¬(layout c.cpu).spill.Contains p) :
        (backingMemory .multiply entry).cells p = (byteView s.mem).cells p :=
      (pushed_frame c atLeaf p away).trans (frame p away)
    exact ⟨events,path,⟨input,view⟩,⟨result⟩,regs,scalar_to_stage atLeaf (layout_valid c) result frame backing⟩

end Crypto.BlsG1AddAffine.X86_64
