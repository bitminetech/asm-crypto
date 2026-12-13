import Proofs.Ed25519Verify.X86Schedule
import Proofs.Ed25519Verify.X86Code
import Proofs.ChaCha20.X86BlockLocality

namespace Crypto.Ed25519.Verify.X86_64.Native

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ReportedAccess ReadsAgree ObservedByte MemoryEffect)
open Crypto.Ed25519.Verify.X86_64 (image decode)
open Crypto.Keccak256 (byteLength)

inductive VecOp where
  | load (reg : XmmReg) (base : GPR) (displacement : Val) (length : Nat)
  | store (reg : XmmReg) (base : GPR) (displacement : Val) (length : Nat)
  | zero

def vecAddress (base : GPR) (displacement : Val) : Ea := { base := some base, disp := displacement }

def VecOp.instr : VecOp → Instr
  | .load reg base displacement length => ⟨.vload .dqu reg (vecAddress base displacement), length⟩
  | .store reg base displacement length => ⟨.vstore .dqu (vecAddress base displacement) reg, length⟩
  | .zero => ⟨.vbin .xor .x0 .x0, 4⟩

def VecOp.accesses (s : Cpu) : VecOp → List DataAccess
  | .load _ base displacement _ => [⟨false, s.regs.get base + displacement, 16⟩]
  | .store _ base displacement _ => [⟨true, s.regs.get base + displacement, 16⟩]
  | .zero => []

def VecOp.valid : VecOp → Prop
  | .load reg _ _ _ => reg = .x0 ∨ reg = .x1
  | _ => True

def VecOp.apply (s : Cpu) (op : VecOp) : Cpu :=
  let next := s.rip + BitVec.ofNat 64 op.instr.len
  match op with
  | .load reg base displacement _ => (s.setXmm reg (s.readMem128 (s.regs.get base + displacement))).setRip next
  | .store reg base displacement _ => (s.writeMem128 (s.regs.get base + displacement) (s.getXmm reg)).setRip next
  | .zero => (s.setXmm .x0 0).setRip next

theorem VecOp.effect (op : VecOp) (s : Cpu) (live : s.ms = none) :
    step op.instr s = op.apply s := by
  cases op <;>
    simp (config := {decide := true}) [VecOp.instr, VecOp.apply, step, Cpu.stopped, live,
      Op.lockIllegal, VMovKind.aligned, vecAddress, Ea.addr, Ea.offset, vbinFlags, VBinKind.isMinMax,
      vbinApply]

private theorem xmm_frame (s : Cpu) (reg : XmmReg) (volatile : reg = .x0 ∨ reg = .x1)
    (value : BitVec 128) (pc : Val) :
    platformState ((s.setXmm reg value).setRip pc) = platformState s := by
  simp only [Prod.mk.injEq, platformState, Cpu.setRip, Cpu.setXmm, true_and]
  constructor
  · cases reg <;> rfl
  · funext r
    change (s.xmm.set reg value).get r.val = s.xmm.get r.val
    exact Xmms.get_set_ne _ _ _ _ (fun h =>
      volatile.elim (fun v => r.property.1 (h.symm.trans v)) (fun v => r.property.2 (h.symm.trans v)))

open private load128 overlay from Proofs.ChaCha20.X86BlockLocality

theorem VecOp.safe (op : VecOp) (s : Cpu) (live : s.ms = none) (valid : op.valid) :
    SafeEffect s op.instr (op.accesses s) := by
  refine ⟨?_, ?_⟩
  · rw [op.effect s live]
    cases op with
    | load r base disp len => exact xmm_frame _ _ valid _ _
    | store r base disp len => rfl
    | zero => exact xmm_frame _ _ (.inl rfl) _ _
  · intro m reads
    have model := op.effect s live
    have changed := op.effect {s with mem := m} live
    rw [model, changed]
    cases op with
    | load reg base displacement length =>
      have read := load128 reads (s.regs.get base + displacement) (List.mem_cons_self ..)
      refine ⟨.scalar .none, fun _ h => False.elim h, rfl, ?_⟩
      change (({s with mem := m} : Cpu).setXmm reg
        (({s with mem := m} : Cpu).readMem128 (s.regs.get base + displacement))).setRip
          (s.rip + BitVec.ofNat 64 length) =
        {((s.setXmm reg (s.readMem128 (s.regs.get base + displacement))).setRip
          (s.rip + BitVec.ofNat 64 length)) with mem := m}
      rw [show ({s with mem := m} : Cpu).readMem128 (s.regs.get base + displacement) = _ from read]
      rfl
    | store reg base displacement length =>
      refine ⟨.vector (s.regs.get base + displacement) (s.getXmm reg), ?_, rfl, rfl⟩
      rintro p ⟨j, fit, whereP⟩
      exact ⟨_, List.mem_cons_self .., rfl, j, fit, whereP⟩
    | zero => exact ⟨.scalar .none, fun _ h => False.elim h, rfl, rfl⟩

theorem VecOp.transition (op : VecOp) (s : Cpu) :
    (op.apply s).rip = s.rip + BitVec.ofNat 64 op.instr.len ∧
    (op.apply s).regs = s.regs ∧ (op.apply s).ms = s.ms := by
  cases op <;> exact ⟨rfl, rfl, rfl⟩

#print axioms VecOp.safe

open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded loaded)

def VecOp.relativeAccess (op : VecOp) (regs : Regs) : List DataAccess :=
  match op with
  | .load _ base displacement _ => [⟨false, regs.get base + displacement, 16⟩]
  | .store _ base displacement _ => [⟨true, regs.get base + displacement, 16⟩]
  | .zero => []

theorem VecOp.accessFromRegs (op : VecOp) (s : Cpu) :
    op.accesses s = op.relativeAccess s.regs := by cases op <;> rfl

def vectorRun (ops : List VecOp) (s : Cpu) : Cpu :=
  ops.foldl VecOp.apply s

def vectorTrace (ops : List VecOp) (pc : Val) (regs : Regs) : List Event :=
  match ops with
  | [] => []
  | op :: tail => (pc, op.instr, op.relativeAccess regs) ::
      vectorTrace tail (pc + BitVec.ofNat 64 op.instr.len) regs

def vectorBytes (ops : List VecOp) := (ops.map (fun op => op.instr.len)).sum

def vectorDecoded (offset : Nat) (ops : List VecOp) : Prop :=
  match ops with
  | [] => True
  | op :: tail => decodeAt decode image offset = some op.instr ∧ offset < 2 ^ 64 ∧
      offset + op.instr.len ≤ byteLength image ∧ op.valid ∧ vectorDecoded (offset + op.instr.len) tail

def VectorAccess (scope : BorrowScope) (ops : List VecOp) (regs : Regs) : Prop :=
  ∀ op ∈ ops, (∀ p, ObservedByte (op.relativeAccess regs) false p → scope.protected p) ∧
    (∀ p, ObservedByte (op.relativeAccess regs) true p → scope.exclusive p)

theorem vectorRun_effect (ops : List VecOp) (s : Cpu) :
    (vectorRun ops s).rip = s.rip + BitVec.ofNat 64 (vectorBytes ops) ∧
    (vectorRun ops s).regs = s.regs ∧ (vectorRun ops s).ms = s.ms := by
  induction ops generalizing s with
  | nil => exact ⟨by simp [vectorRun, vectorBytes], rfl, rfl⟩
  | cons op tail ih =>
    have effect := op.transition s
    have run := ih (op.apply s)
    refine ⟨?_, run.2.1.trans effect.2.1, run.2.2.trans effect.2.2⟩
    change (vectorRun tail (op.apply s)).rip = _
    rw [run.1, effect.1]
    simp only [vectorBytes, List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

theorem vector_run {scope base offset ops s}
    (decoded : vectorDecoded offset ops) (pc : s.rip = base + BitVec.ofNat 64 offset)
    (live : s.ms = none) (text : loaded image base s) (access : VectorAccess scope ops s.regs)
    (held : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (stable : ∀ j < byteLength image, ¬scope.exclusive (base + BitVec.ofNat 64 j)) :
    Replay scope s (vectorTrace ops s.rip s.regs) (vectorRun ops s) := by
  induction ops generalizing offset s with
  | nil => exact .nil _
  | cons op tail ih =>
    obtain ⟨code, fits, codeLimit, valid, rest⟩ := decoded
    have fetched := fetch_loaded text pc fits code
    have effect := op.transition s
    have access0 := access op List.mem_cons_self
    have arg : CallAccess scope (ReportedAccess s.rip op.instr (op.accesses s)) := by
      refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
      · rintro p (⟨j, bound, rfl⟩ | h)
        · change j < op.instr.len at bound
          rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact held _ (by omega)
        · rw [op.accessFromRegs] at h
          exact access0.1 p h
      · intro p h
        change ObservedByte (op.accesses s) true p at h
        rw [op.accessFromRegs] at h
        exact access0.2 p h
    have one : Replay scope s [(s.rip, op.instr, op.accesses s)] (op.apply s) := by
      rw [← op.effect s live]
      exact .step ⟨decode, image, base, held, fetched⟩ live (op.safe s live valid) arg (.nil _)
    have textNext : loaded image base (op.apply s) := by
      intro j fit
      exact (congrArg UInt8.ofBitVec (one.frame _ (stable _ fit))).trans (text j fit)
    have pcNext : (op.apply s).rip = base + BitVec.ofNat 64 (offset + op.instr.len) := by
      rw [effect.1, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have accessNext : VectorAccess scope tail (op.apply s).regs := by
      rw [effect.2.1]
      exact fun x h => access x (List.mem_cons_of_mem _ h)
    have back := ih rest pcNext (effect.2.2.trans live) textNext accessNext
    rw [effect.1, effect.2.1] at back
    have both := one.append back
    simpa only [vectorTrace, vectorRun, List.foldl_cons, List.singleton_append, op.accessFromRegs] using both

#print axioms vector_run

end Crypto.Ed25519.Verify.X86_64.Native
