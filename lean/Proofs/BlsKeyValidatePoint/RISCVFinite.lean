import Proofs.BlsKeyValidatePoint.RISCVDispatch
import Proofs.BlsKeyValidatePoint.Reference
import Proofs.BlsG1InSubgroup.RISCVWrapperPublic

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees)
open Crypto.Baseline (Region)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded observations_length)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.BlsG1Double.RISCV64 (loop testCycle ReadWindow)
open Crypto.BlsG1Uncompress.RISCV64 (readPoint insn read_region)
open Crypto.BlsG1InSubgroup.RISCV64 (Probe loopObservations probe_public probe_grants probe_setup_grants)
open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded checkFragment)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_exec restricted_read8 restricted_scope)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)

def probe : Probe := .productZ
def infinityGuard : Op := insn (.branch .eq 5 0 74) 4
def guardEvents (base : Addr) : List (List Access) := [[.fetch (base + 64#64) 4]]

def scanEvents (s : CPU) : List (List Access) :=
  observations (probe.args.map Op.core) s ++ loopObservations testCycle (execute probe.args s) 6

theorem scan_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    scanEvents s = scanEvents t :=
  probe_public probe pc (by change s.reg 2#5 + 96#64 = t.reg 2#5 + 96#64; rw [sp])

theorem scan_length (s : CPU) : (scanEvents s).length = 33 := by
  simp only [scanEvents, loopObservations, List.length_append, observations_length]
  rfl

private theorem scan_memory_window {initial s : CPU} (h : CallerMemory initial)
    (sp : s.reg 2#5 = initial.reg 2#5 - 272#64) {memory : Crypto.RISCV64.Memory}
    (read : ∀ p, (fullStack initial).Contains p → memory.canRead p 1 = true) :
    ReadWindow ⟨probe.address s, 48⟩ memory := by
  intro j aligned fit
  have position : probe.address s + BitVec.ofNat 64 j =
      (fullStack initial).base + BitVec.ofNat 64 (2592 + j) := by
    change s.reg 2#5 + 96#64 + _ = _
    rw [sp, BitVec.ofNat_add]
    unfold fullStack
    dsimp only
    bv_omega
  change (Access.read (probe.address s + BitVec.ofNat 64 j) .double).permitted memory = true
  rw [position]
  exact read_region _ _ (full_stack_valid h) read .double (2592 + j)
    (by change 2592 + j + 8 ≤ 2768; change j + 8 ≤ 48 at fit; omega)
    (full_stack_aligned h) (by change (2592 + j) % 8 = 0; omega)

private theorem scan_keeps (s : CPU) (r : Crypto.RISCV64.Reg)
    (setup : ∀ op ∈ probe.args.map Op.core, op.registerTarget ≠ some r)
    (cycle : ∀ op ∈ testCycle.map Op.core, op.registerTarget ≠ some r) :
    (probe.scanned s).reg r = s.reg r := by
  have keep (ops : List Crypto.Poly1305.RISCV64.Op) (t : CPU)
      (h : ∀ op ∈ ops.map Op.core, op.registerTarget ≠ some r) :
      (execute ops t).reg r = t.reg r := by
    rw [← Crypto.AES128CTR.RISCV64.run_core]
    exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ h
  have loopKeep (n : Nat) : (loop testCycle n (execute probe.args s)).reg r = (execute probe.args s).reg r := by
    induction n with
    | zero => rfl
    | succ n ih => exact (keep testCycle _ cycle).trans ih
  exact (loopKeep 6).trans (keep probe.args s setup)

private theorem finite_branch {base : Addr} {s : CPU} (pc : s.pc = base + 64#64) :
    (runDecoded [infinityGuard] s).pc = base + (if s.reg 5#5 = 0#64 then 138#64 else 68#64) ∧
    (runDecoded [infinityGuard] s).regs = s.regs ∧ (runDecoded [infinityGuard] s).mem = s.mem := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases eq : s.reg 5#5 = 0#64 <;>
    simp [infinityGuard, insn, Crypto.Poly1305.RISCV64.scalar, runDecoded, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, zero, Crypto.RISCV64.CPU.advance,
      pc, eq, BitVec.add_assoc]

theorem retire_finite {base : Addr} {initial s : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine} {point : BlsG1Neg.Point}
    (pc : s.pc = base + 40#64) (pending : Pending base initial s)
    (h : Resources base initial)
    (read : ∀ p, (fullStack initial).Contains p → s.mem.canRead p 1 = true)
    (stored : readPoint s.mem (pointSlot initial).base = point)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ n t, Path (scopeAt base initial) env tick machine s (scanEvents s ++ guardEvents base) n t ∧
      t.pc = base + (if finite point then 68#64 else 138#64) ∧ Pending base initial t ∧
      readPoint t.mem (pointSlot initial).base = point := by
  let scope := scopeAt base initial
  let localCPU := view scope s
  have placed := pending.code h env
  have localImage : Loaded riscvInstructions base localCPU.mem := by
    intro j hj
    change UInt8.ofBitVec ((view scope s).mem.read8 _) = _
    rw [view_mem, restricted_read8]
    exact placed.image j hj
  have exec : s.mem.canExec base (byteLength riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp placed.place.executable j (by omega)
  have align : base.toNat % 2 = 0 := by have := h.aligned; omega
  have localCode : CodeGrants riscvInstructions base localCPU :=
    ⟨align, by rw [show localCPU.mem = _ from view_mem _ _, restricted_exec placed.held]; exact exec⟩
  have first : checkFragment riscvInstructions 40 (probe.args.map Op.core) = true := by decide +kernel
  have body : checkFragment riscvInstructions (40+8) (testCycle.map Op.core) = true := by decide +kernel
  have localPath := probe.replay_at 40 first body (show localCPU.pc = _ from pc) localImage localCode
    (probe_setup_grants probe localCPU)
    (probe_grants probe (scan_memory_window (s := localCPU) h.memory pending.stack (stack_read_view (base := base) read)))
  have access := localPath.borrowed_accesses (restricted_scope scope s.mem)
  change ∀ e ∈ scanEvents localCPU, _ at access
  rw [scan_public (s := localCPU) (t := s) rfl rfl] at access
  have replay := probe.replay_at 40 first body pc placed.image ⟨align, exec⟩
    (probe_setup_grants probe s) (probe_grants probe (scan_memory_window h.memory pending.stack read))
  obtain ⟨midM, mid, run, ready, system, agree⟩ :=
    retire_owned_replay replay access placed h.ram board state
  have path : Path scope env tick machine s (scanEvents s) midM mid := ⟨run, ready, system, access⟩
  obtain ⟨acc, pos, memory⟩ := probe.scan_result s
  have keep (p : Addr) (held : scope.protected p) : mid.mem.cells p = s.mem.cells p :=
    (agree.memory p held).symm.trans (congrArg (·.cells p) memory)
  have pendingMid := pending.advance h.memory
    ((native_agree_reg agree _).trans (scan_keeps s 2 (by decide +kernel) (by decide +kernel)))
    ((native_agree_reg agree _).trans (scan_keeps s 18 (by decide +kernel) (by decide +kernel)))
    ((native_agree_reg agree _).trans (scan_keeps s 3 (by decide +kernel) (by decide +kernel)))
    ((native_agree_reg agree _).trans (scan_keeps s 4 (by decide +kernel) (by decide +kernel)))
    (fun p held _ => keep p held)
  have midPC : mid.pc = base + 64#64 := by
    rw [← agree.pc, pos, pc, BitVec.add_assoc]
    rfl
  change (probe.scanned s).reg 5#5 = _ at acc
  have flag : mid.reg 5#5 = 0#64 ↔ finite point = false := by
    have z : (readWords s.mem (probe.address s)).bytes = point.z := by
      have slot : (pointSlot initial).base = s.reg 2#5 := by
        rw [pending.stack]
        unfold pointSlot BlsFp12Conjugate.slice fullStack
        dsimp only
        bv_omega
      change (readWords s.mem (s.reg 2#5 + 96#64)).bytes = point.z
      rw [← slot]
      exact congrArg (·.z) stored
    have eq := Crypto.BlsG1Add.zero_reduce (readWords s.mem (probe.address s))
    rw [← Crypto.BlsFpNeg.ofLE_words, z] at eq
    rw [native_agree_reg agree _, acc, ← beq_iff_eq]
    change ((readWords s.mem (probe.address s)).orReduce == (0 : Addr)) = true ↔ _
    rw [eq]
    simp [finite]
  have checked : checkFragment riscvInstructions 64 [infinityGuard] = true := by decide +kernel
  obtain ⟨n,t,tail,done⟩ := retire_no_data (env := env) (tick := tick + (scanEvents s).length)
    checked midPC (by decide +kernel) (by rfl) h (pendingMid.code h env) (board.of_system system) ready
  have tailTrace : observations [infinityGuard] mid = guardEvents base := by
    change [[Access.fetch mid.pc 4]] = [[Access.fetch (base + 64#64) 4]]
    rw [midPC]
  rw [tailTrace] at tail
  obtain ⟨pos, regs, memory⟩ := finite_branch midPC
  have same (r : Crypto.RISCV64.Reg) : t.reg r = mid.reg r := by
    rw [native_agree_reg done r]
    simp only [Crypto.RISCV64.CPU.reg, regs]
  have held (p : Addr) (inScope : scope.protected p) : t.mem.cells p = mid.mem.cells p :=
    (done.memory p inScope).symm.trans (congrArg (·.cells p) memory)
  refine ⟨n,t,path.append tail,?_,pendingMid.advance h.memory (same _) (same _) (same _) (same _)
    (fun p inside _ => held p inside),?_⟩
  · rw [← done.pc, pos]
    cases ok : finite point
    · rw [if_pos (flag.mpr ok)]
      rfl
    · rw [if_neg (fun zero => by have impossible := flag.mp zero; simp [ok] at impossible)]
      rfl
  · refine (same_point_cells (point_slot_valid h.memory) (fun p hit => ?_)).trans stored
    have inside : scope.protected p := .inr (.inl (point_slot_inside h.memory hit))
    exact (held p inside).trans (keep p inside)

end Crypto.BlsKeyValidatePoint.RISCV64
