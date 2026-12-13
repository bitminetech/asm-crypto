import Proofs.Poly1305.X86LeafPath
import Proofs.Poly1305.X86Emit

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (dataAccesses operandAccess Event)
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)

def emitImage : LeafImage := ⟨emitInstructions, emitPrefix, .rdi, .rsi, 64, 16⟩

private def admitted (i : Instr) : Bool :=
  match i.op with
  | .cmov .ne .q _ (.reg _ false) => true
  | _ => (leafScalar i.op).isSome

private theorem admitted_form (i : Instr) (known : admitted i = true) : LocalForm i := by
  obtain ⟨op, len⟩ := i
  unfold admitted at known
  split at known
  · rename_i dst src shape
    exact .conditional dst src len (congrArg (fun op => Instr.mk op len) shape)
  · exact .scalar (leafScalar_sound ⟨op, len⟩ known)

private theorem all_admitted : emitProgram.all admitted = true := by decide +kernel

macro "emit_access" : tactic => `(tactic|
  simp (config := {decide := true}) [localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess, stateOperand, keyOperand,
    emitImage, LeafImage.source, LeafImage.target, fromReg, Ea.addr, Ea.offset, Size.bytes, BitVec.add_comm])

set_option maxHeartbeats 3100000 in
private theorem access_form (s : Cpu) (i : Instr) (member : i ∈ emitProgram) :
    (localAccesses s i = some []) ∨ (localAccesses s i = some [⟨false, linkPtr s, 8⟩]) ∨
      (∃ off, off + 8 ≤ emitImage.sourceBytes ∧
        localAccesses s i = some [⟨false, emitImage.source s + BitVec.ofNat 64 off, 8⟩]) ∨
      (∃ off, off + 8 ≤ emitImage.targetBytes ∧
        localAccesses s i = some [⟨true, emitImage.target s + BitVec.ofNat 64 off, 8⟩]) := by
  simp only [emitProgram, emitPrefix, returnInstr, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | (right; right; left
       first | (refine ⟨0, by decide, ?_⟩; emit_access; done) | (refine ⟨8, by decide, ?_⟩; emit_access; done) |
         (refine ⟨16, by decide, ?_⟩; emit_access; done) | (refine ⟨48, by decide, ?_⟩; emit_access; done) |
         (refine ⟨56, by decide, ?_⟩; emit_access; done))
    | (right; right; right
       first | (refine ⟨0, by decide, ?_⟩; emit_access; done) | (refine ⟨8, by decide, ?_⟩; emit_access; done))

private theorem emit_context (i : Instr) (member : i ∈ emitPrefix) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ emitImage.source (step i s) = emitImage.source s ∧
      emitImage.target (step i s) = emitImage.target s ∧ linkPtr (step i s) = linkPtr s := by
  simp only [emitPrefix, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [step_mov, step_add_operand, step_adc_operand, step_cmov, step_test, step_emit_status,
    live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, fromReg, stateOperand,
    keyOperand, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Cpu.setFlags, Cpu.undefBit, Regs.get_set_ne,
    emitImage, LeafImage.source, LeafImage.target, linkPtr]

private theorem access_public {s t : Cpu} (same : SameLeafAddresses emitImage s t) (i : Instr)
    (member : i ∈ emitProgram) : localAccesses s i = localAccesses t i := by
  have source := same.source
  have target := same.target
  have stack := same.stack
  simp only [emitImage, LeafImage.source, LeafImage.target, linkPtr] at source target stack
  simp only [emitProgram, emitPrefix, returnInstr, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp [localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess, stateOperand, keyOperand, fromReg,
    Ea.addr, Ea.offset, source, target, stack, same.pc]

private theorem emit_rules : LeafRules emitImage where
  form i member := admitted_form i (List.all_eq_true.mp all_admitted i member)
  accesses := access_form
  context := emit_context
  publicAccesses := access_public

private theorem emit_path_checked : checkLeafPath emitImage 0 emitProgram = true := by decide +kernel

theorem emit_replay {base : Val} {authority : Authority} (s : Cpu) (pc : s.rip = base)
    (image : loaded emitInstructions base s) (live : s.ms = none) (entry : LeafGrants emitImage base authority s)
    (separation : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay emitInstructions base authority s emitProgram events (execute emitProgram s) :=
  leaf_fragment emit_rules emit_path_checked (fun _ hit => hit) (by simpa using pc) image live entry separation

theorem emit_replay_with_accesses {base : Val} {authority : Authority} (s : Cpu) (pc : s.rip = base)
    (image : loaded emitInstructions base s) (live : s.ms = none) (entry : LeafGrants emitImage base authority s)
    {scope : BorrowScope}
    (code : ∀ j < Crypto.Keccak256.byteLength emitInstructions, scope.protected (base + BitVec.ofNat 64 j))
    (state : ∀ j < 64, scope.protected (emitImage.source s + BitVec.ofNat 64 j))
    (link : ∀ j < 8, scope.protected (linkPtr s + BitVec.ofNat 64 j))
    (tag : ∀ j < 16, scope.exclusive (emitImage.target s + BitVec.ofNat 64 j))
    (separate : ∀ j < Crypto.Keccak256.byteLength emitInstructions, ¬scope.exclusive (base + BitVec.ofNat 64 j)) :
    ∃ events, Replay emitInstructions base authority s emitProgram events (execute emitProgram s) ∧
      ∀ e ∈ events, CallAccess scope (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2) :=
  leaf_fragment_with_accesses emit_rules emit_path_checked (fun _ hit => hit) (by simpa using pc)
    image live entry code state link tag separate

theorem emit_public_trace {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (one : Replay emitInstructions base a s emitProgram left outS)
    (other : Replay emitInstructions base b t emitProgram right outT)
    (same : SameLeafAddresses emitImage s t) : left = right :=
  leaf_public_trace emit_rules one other same emit_path_checked (fun _ hit => hit)

end Crypto.Poly1305.X86_64
