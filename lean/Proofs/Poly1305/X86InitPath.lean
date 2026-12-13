import Proofs.Poly1305.X86LeafPath

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarLeaf ScalarForm DataByte dataAccesses ObservedByte Event scalar_memory_effect)
open Crypto.ChaCha20.X86_64 (fromReg execute returnInstr)

def initImage : LeafImage := ⟨initInstructions, initPrefix, .rdi, .rsi, 32, 64⟩
def keyPtr (s : Cpu) := initImage.source s
def statePtr (s : Cpu) := initImage.target s
abbrev InitGrants := LeafGrants initImage
abbrev SameInitAddresses := SameLeafAddresses initImage

private theorem all_scalar : initProgram.all (fun i => (leafScalar i.op).isSome) = true := by decide +kernel

macro "init_operand" : tactic =>
  `(tactic| simp (config := {decide := true}) [dataAccesses, Crypto.X86_64.operandAccess,
    initKeyOperand, initStateOperand, keyPtr, statePtr, initImage, LeafImage.source, LeafImage.target, fromReg, Ea.addr, Ea.offset, Size.bytes, BitVec.add_comm])

set_option maxHeartbeats 2800000 in
private theorem access_form (s : Cpu) (i : Instr) (member : i ∈ initProgram) :
    (dataAccesses i s = some []) ∨ (dataAccesses i s = some [⟨false, linkPtr s, 8⟩]) ∨
      (∃ j < 4, dataAccesses i s = some [⟨false, keyPtr s + BitVec.ofNat 64 (8 * j), 8⟩]) ∨
      (∃ j < 8, dataAccesses i s = some [⟨true, statePtr s + BitVec.ofNat 64 (8 * j), 8⟩]) := by
  simp only [initProgram, initPrefix, returnInstr, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | (right; right; left
       first | (refine ⟨0, by decide, ?_⟩; init_operand; done) | (refine ⟨1, by decide, ?_⟩; init_operand; done) |
         (refine ⟨2, by decide, ?_⟩; init_operand; done) | (refine ⟨3, by decide, ?_⟩; init_operand; done))
    | (right; right; right
       first | (refine ⟨0, by decide, ?_⟩; init_operand; done) | (refine ⟨1, by decide, ?_⟩; init_operand; done) |
         (refine ⟨2, by decide, ?_⟩; init_operand; done) | (refine ⟨3, by decide, ?_⟩; init_operand; done) |
         (refine ⟨4, by decide, ?_⟩; init_operand; done) | (refine ⟨5, by decide, ?_⟩; init_operand; done) |
         (refine ⟨6, by decide, ?_⟩; init_operand; done) | (refine ⟨7, by decide, ?_⟩; init_operand; done))

private theorem init_context (i : Instr) (member : i ∈ initPrefix) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ keyPtr (step i s) = keyPtr s ∧ statePtr (step i s) = statePtr s ∧
      linkPtr (step i s) = linkPtr s := by
  simp only [initPrefix, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [step_mov, step_and, step_shr_two, step_add,
    live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    fromReg, initStateOperand, initKeyOperand, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Cpu.setFlags, Cpu.undefBit,
    Regs.get_set_ne, keyPtr, statePtr, initImage, LeafImage.source, LeafImage.target, linkPtr]

private theorem data_public (i : Instr) {s t : Cpu} (same : SameInitAddresses s t)
    (member : i ∈ initProgram) : dataAccesses i s = dataAccesses i t := by
  have key := same.source
  have state := same.target
  have sp := same.stack
  simp only [keyPtr, statePtr, initImage, LeafImage.source, LeafImage.target, linkPtr] at key state sp
  simp only [initProgram, initPrefix, returnInstr, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp [dataAccesses, Crypto.X86_64.operandAccess, initKeyOperand, initStateOperand, fromReg, Ea.addr,
    Ea.offset, key, state, sp, same.pc]

private theorem init_rules : LeafRules initImage where
  form i member := .scalar (leafScalar_sound i (List.all_eq_true.mp all_scalar i member))
  accesses s i member := by
    rw [scalar_accesses (leafScalar_sound i (List.all_eq_true.mp all_scalar i member))]
    rcases access_form s i member with none | ret | load | store
    · exact .inl none
    · exact .inr (.inl ret)
    · obtain ⟨j, hj, reads⟩ := load
      exact .inr (.inr (.inl ⟨8 * j, by change 8 * j + 8 ≤ 32; omega, reads⟩))
    · obtain ⟨j, hj, writes⟩ := store
      exact .inr (.inr (.inr ⟨8 * j, by change 8 * j + 8 ≤ 64; omega, writes⟩))
  context := init_context
  publicAccesses same i member := by
    have form := leafScalar_sound i (List.all_eq_true.mp all_scalar i member)
    rw [scalar_accesses form, scalar_accesses form]
    exact data_public i same member

private theorem init_path_checked : checkLeafPath initImage 0 initProgram = true := by decide +kernel

theorem init_replay {base : Val} {authority : Authority} (s : Cpu) (pc : s.rip = base)
    (image : loaded initInstructions base s) (live : s.ms = none) (entry : InitGrants base authority s)
    (separation : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay initInstructions base authority s initProgram events (execute initProgram s) :=
  leaf_fragment init_rules init_path_checked (fun _ hit => hit) (by simpa using pc) image live entry separation

theorem init_replay_with_accesses {base : Val} {authority : Authority} (s : Cpu) (pc : s.rip = base)
    (image : loaded initInstructions base s) (live : s.ms = none) (entry : InitGrants base authority s)
    {scope : BorrowScope}
    (code : ∀ j < Crypto.Keccak256.byteLength initInstructions, scope.protected (base + BitVec.ofNat 64 j))
    (key : ∀ j < 32, scope.protected (keyPtr s + BitVec.ofNat 64 j))
    (link : ∀ j < 8, scope.protected (linkPtr s + BitVec.ofNat 64 j))
    (state : ∀ j < 64, scope.exclusive (statePtr s + BitVec.ofNat 64 j))
    (separate : ∀ j < Crypto.Keccak256.byteLength initInstructions, ¬scope.exclusive (base + BitVec.ofNat 64 j)) :
    ∃ events, Replay initInstructions base authority s initProgram events (execute initProgram s) ∧
      ∀ e ∈ events, CallAccess scope (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2) :=
  leaf_fragment_with_accesses init_rules init_path_checked (fun _ hit => hit) (by simpa using pc)
    image live entry code key link state separate

theorem init_public_trace {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (one : Replay initInstructions base a s initProgram left outS)
    (other : Replay initInstructions base b t initProgram right outT) (same : SameInitAddresses s t) : left = right :=
  leaf_public_trace init_rules one other same init_path_checked (fun _ hit => hit)

end Crypto.Poly1305.X86_64
