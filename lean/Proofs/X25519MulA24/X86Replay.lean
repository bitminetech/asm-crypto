import Proofs.X25519MulA24.X86Serial
import Proofs.Poly1305.X86LeafPath
import Proofs.X86_64.PlatformFrame

namespace Crypto.X25519.MulA24.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (ScalarForm ScalarLeaf Event dataAccesses operandAccess platformState scalar_platform_frame)
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)
open Crypto.Poly1305.X86_64 (LeafImage LeafGrants LeafRules localAccesses LocalForm SameLeafAddresses Replay loaded
  checkLeafPath leaf_fragment leaf_public_trace linkPtr loadWord saveWord)

def leaf : LeafImage := ⟨instructions, body, .rsi, .rdi, 32, 32⟩

private def scalarShape : Op → Option ScalarForm
  | .mov sz d s => some (.mov sz d s)
  | .bin op sz d s => some (.bin op sz d s)
  | .ret => some .ret
  | _ => none

private def admitted (op : Op) : Bool :=
  match op with
  | .muldiv .mul .q (.reg _ false) | .imulr .q _ (.reg _ false) _ => true
  | _ => (scalarShape op).isSome

private theorem local_form (i : Instr) (allowed : admitted i.op = true) : LocalForm i := by
  obtain ⟨op, width⟩ := i
  unfold admitted at allowed
  split at allowed
  · rename_i r exactOp
    exact .multiply r width (congrArg (fun k => Instr.mk k width) exactOp)
  · rename_i dst src imm exactOp
    exact .multiplyLow dst src imm width (congrArg (fun k => Instr.mk k width) exactOp)
  · have sound (f : ScalarForm) (h : scalarShape op = some f) : op = f.op := by
      unfold scalarShape at h
      split at h <;> simp_all [ScalarForm.op]
      all_goals subst f <;> rfl
    cases shape : scalarShape op with
    | none => simp [shape] at allowed
    | some f => exact .scalar ⟨f, sound f shape⟩

macro "a24_access" : tactic => `(tactic|
  simp (config := {decide := true}) [localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    leaf, LeafImage.source, LeafImage.target, linkPtr, loadWord, saveWord, factorMove, mov, umul,
    add, adcHigh, multiplyTop, Crypto.X25519.Add.X86_64.foldLow,
    Crypto.X25519.Add.X86_64.captureCarry, Crypto.X25519.Add.X86_64.restrictCarry,
    fromReg, Ea.addr, Ea.offset, BitVec.add_assoc, returnInstr])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem access_form (s : Cpu) (i : Instr) (member : i ∈ leaf.code) :
    (localAccesses s i = some []) ∨ (localAccesses s i = some [⟨false, linkPtr s, 8⟩]) ∨
      (∃ off, off + 8 ≤ leaf.sourceBytes ∧
        localAccesses s i = some [⟨false, leaf.source s + BitVec.ofNat 64 off, 8⟩]) ∨
      (∃ off, off + 8 ≤ leaf.targetBytes ∧
        localAccesses s i = some [⟨true, leaf.target s + BitVec.ofNat 64 off, 8⟩]) := by
  simp only [LeafImage.code, leaf, body, scale, firstProduct, middleProduct, highProduct,
    Crypto.X25519.Add.X86_64.foldWords, Crypto.X25519.Add.X86_64.stores, List.cons_append,
    List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | (right; right; left
       first | (refine ⟨0, by decide, ?_⟩; a24_access; done) | (refine ⟨8, by decide, ?_⟩; a24_access; done) |
         (refine ⟨16, by decide, ?_⟩; a24_access; done) | (refine ⟨24, by decide, ?_⟩; a24_access; done))
    | (right; right; right
       first | (refine ⟨0, by decide, ?_⟩; a24_access; done) | (refine ⟨8, by decide, ?_⟩; a24_access; done) |
         (refine ⟨16, by decide, ?_⟩; a24_access; done) | (refine ⟨24, by decide, ?_⟩; a24_access; done))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
private theorem context (i : Instr) (member : i ∈ leaf.body) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ leaf.source (step i s) = leaf.source s ∧ leaf.target (step i s) = leaf.target s ∧
      linkPtr (step i s) = linkPtr s := by
  simp only [LeafImage.code, leaf, body, scale, firstProduct, middleProduct, highProduct,
    Crypto.X25519.Add.X86_64.foldWords, Crypto.X25519.Add.X86_64.stores, List.cons_append,
    List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.writeMem,
    Cpu.undefBit, Cpu.setMdPair, imulrEncodable, Regs.get_set_ne,
    factorMove, mov, umul, add, adcHigh, multiplyTop, loadWord, saveWord, fromReg,
    Crypto.X25519.Add.X86_64.foldLow, Crypto.X25519.Add.X86_64.captureCarry, Crypto.X25519.Add.X86_64.restrictCarry,
    leaf, LeafImage.source, LeafImage.target, linkPtr]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem accesses_public {s t : Cpu} (same : SameLeafAddresses leaf s t) (i : Instr)
    (member : i ∈ leaf.code) : localAccesses s i = localAccesses t i := by
  have source := same.source
  have target := same.target
  have stack := same.stack
  simp only [leaf, LeafImage.source, LeafImage.target, linkPtr] at source target stack
  simp only [LeafImage.code, leaf, body, scale, firstProduct, middleProduct, highProduct,
    Crypto.X25519.Add.X86_64.foldWords, Crypto.X25519.Add.X86_64.stores, List.cons_append,
    List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp [localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    factorMove, mov, umul, add, adcHigh, multiplyTop, loadWord, saveWord, fromReg,
    Crypto.X25519.Add.X86_64.foldLow, Crypto.X25519.Add.X86_64.captureCarry, Crypto.X25519.Add.X86_64.restrictCarry,
    Ea.addr, Ea.offset, source, target, stack, same.pc, returnInstr]

set_option maxRecDepth 16384 in
private theorem leaf_rules : LeafRules leaf where
  form i member := local_form i (List.all_eq_true.mp (by decide +kernel : leaf.code.all (fun i => admitted i.op) = true) i member)
  accesses := access_form
  context := context
  publicAccesses := accesses_public

set_option maxRecDepth 16384 in
private theorem path_checked : checkLeafPath leaf 0 program = true := by decide +kernel

private theorem code_exact : leaf.code = program := program_body.symm

open Crypto.Poly1305.X86_64 (leaf_fragment leaf_public_trace)

theorem native_trace {base : Val} {authority : Authority} (s : Cpu) (pc : s.rip = base)
    (image : loaded instructions base s) (live : s.ms = none) (entry : LeafGrants leaf base authority s)
    (separation : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay instructions base authority s program events (execute program s) :=
  leaf_fragment leaf_rules path_checked (fun i hit => (show i ∈ leaf.code by rw [code_exact]; exact hit)) (by simpa using pc) image live entry separation

theorem public_trace {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (one : Replay instructions base a s program left outS)
    (other : Replay instructions base b t program right outT)
    (same : SameLeafAddresses leaf s t) : left = right :=
  leaf_public_trace leaf_rules one other same path_checked (fun i hit => (show i ∈ leaf.code by rw [code_exact]; exact hit))

private theorem platform_local (i : Instr) (s : Cpu) (live : s.ms = none) (form : LocalForm i) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar known => exact scalar_platform_frame i s known
  | conditional d r width same | multiply r width same =>
    subst i
    simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setMdPair, Flags.mulFlags, platformState]
  | multiplyLow d r imm width same =>
    subst i
    cases imm <;>
      simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
        Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, imulrEncodable, Flags.mulFlags, platformState]
  | multiplyMemory ea len unlocked same =>
    subst i
    change platformState (step (Crypto.X86_64.mulOperand (.mem ea) len) s) = platformState s
    rw [Crypto.X86_64.step_multiply_memory s ea len live unlocked]
    rfl

theorem replay_keeps_platform {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (run : Replay instructions base authority s ops events t) :
    platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ next ih => exact ih.trans (platform_local _ _ live form)

end Crypto.X25519.MulA24.X86_64
