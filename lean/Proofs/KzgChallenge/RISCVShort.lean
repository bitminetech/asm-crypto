import Proofs.KzgChallenge.RISCVFull

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (Op Replay execute DataGrants loaded CodeGrants)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions enteredFrame enteredFrame_reg enteredFrame_memory
  enteredFrame_pc enteredFrame_sp enterCode returnCode frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Qualified (guarded rejected)

def shortFrame (s : CPU) : Region := ⟨s.reg 2#5 - 112#64, 112⟩
def allocation (s : CPU) : Region := ⟨s.reg 12#5, (s.mem.read64 (s.reg 12#5)).toNat⟩

def shortShared (image : Image) (base : Addr) (s : CPU) : List Region :=
  [blobRegion s, commitmentRegion s, resultRegion s, allocation s, capacityRegion s, codeRegion image base]

def shortScope (image : Image) (base : Addr) (s : CPU) : BorrowScope where
  shared p := ∃ r ∈ shortShared image base s, r.Contains p
  exclusive p := (shortFrame s).Contains p

structure Short (image : Image) (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  aligned : base.toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 112 ≤ (cpu.reg 2#5).toNat
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  headerAligned : (cpu.reg 12#5).toNat % 8 = 0
  header : 8 ≤ (allocation cpu).bytes
  short : (allocation cpu).bytes < 131240
  valid : ∀ r ∈ shortShared image base cpu, r.Valid
  validStack : (shortFrame cpu).Valid
  disjoint : ∀ r ∈ shortShared image base cpu, (shortFrame cpu).Disjoint r
  code : loaded image.chunks base cpu
  executable : cpu.mem.canExec base (byteLength image.chunks + 2) = true
  readable : ∀ p, (shortScope image base cpu).protected p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (shortFrame cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (shortScope image base cpu) cpu.mem

variable {image : Image} {base : Addr}

theorem Short.header_outside (c : Short image base) : Qualified.capacityOutside c.cpu := by
  intro i
  have member : capacityRegion c.cpu ∈ shortShared image base c.cpu := by simp [shortShared]
  have here := caller_region_contains_offset _ (c.valid _ member) i.val i.isLt
  have delta := caller_outside_delta _ c.validStack _ (fun h => c.disjoint _ member _ ⟨h, here⟩)
  exact Nat.le_trans (by decide : 104 ≤ 112) delta

theorem Short.grants (c : Short image base) : CodeGrants image.chunks base c.cpu := by
  refine ⟨c.aligned, ?_⟩
  have can := c.executable
  unfold Arm64.Memory.canExec at can ⊢
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    (fun j hj => (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp can j (by omega))

def shortOps (image : Image) : List Op :=
  (entryPrefix image ++ fragmentOps image .short) ++ fragmentOps image .exit

private theorem status_frame (s : CPU) :
    let out := execute (fragmentOps image .short) s
    out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 := by
  rw [(Qualified.capacity_ops image).2.1]
  simp (config := {decide := true}) [execute, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]

theorem Short.post_status (c : Short image base) :
    let body := execute (fragmentOps image .short) (guarded image c.cpu)
    body.mem = (framed c.cpu).mem ∧ body.reg 2#5 = c.cpu.reg 2#5 - 112#64 := by
  have h := Qualified.guard_effect (framed c.cpu)
  have keep := status_frame (image := image) (guarded image c.cpu)
  have g : guarded image c.cpu = execute Qualified.guardCode (framed c.cpu) := by
    rw [guarded, Qualified.save_execution, (Qualified.capacity_ops image).1]
    rfl
  refine ⟨keep.1.trans ?_, keep.2.trans ?_⟩
  · rw [g]; exact h.1
  · rw [g]; exact h.2.1.trans (enteredFrame_sp .key c.cpu)

open Crypto.Poly1305.RISCV64 (observations)
open Crypto.X25519.Add.RISCV64 (execute_append)

private theorem short_status_public {s t : CPU} (pc : s.pc = t.pc) :
    observations (fragmentOps image .short) s = observations (fragmentOps image .short) t := by
  rw [(Qualified.capacity_ops image).2.1]
  change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
  rw [pc]

theorem Short.public_events {a b : Short image base} (p : SameRegisters a.cpu b.cpu) :
    observations (shortOps image) a.cpu = observations (shortOps image) b.cpu := by
  have left := Qualified.reject_effect image a.cpu a.header_outside a.returnAligned a.short
  have right := Qualified.reject_effect image b.cpu b.header_outside b.returnAligned b.short
  have pc : (guarded image a.cpu).pc = (guarded image b.cpu).pc := by rw [left.1, right.1, p.pc]
  have prefixRun (s : CPU) : execute (entryPrefix image) s = guarded image s := by
    rw [entryPrefix, execute_append]; rfl
  have tail := restore_public image
    (s := execute (fragmentOps image .short) (guarded image a.cpu))
    (t := execute (fragmentOps image .short) (guarded image b.cpu))
    (by rw [left.2.1, right.2.1, p.pc])
    (by rw [a.post_status.2, b.post_status.2, p.sp])
  rw [shortOps, observations_append, observations_append, observations_append, observations_append,
    execute_append, execute_append, prefixRun, prefixRun, prefix_public image p, short_status_public pc, tail]

theorem Short.serial (c : Short image base) :
    ∃ trace, Replay image.chunks base c.cpu (shortOps image) trace (rejected image c.cpu) := by
  have aligned : (c.cpu.reg 2#5 - 112#64).toNat % 8 = 0 := by
    have h := Crypto.HMACSHA256.stackRegion_aligned _ 112 c.stackAligned (by decide) c.stackAvailable
    change (c.cpu.reg 2#5 - 112#64).toNat % 16 = 0 at h
    omega
  have write := caller_region_write c.cpu.mem _ c.validStack c.writable 0 112 (by change _ ≤ 112; decide)
  have ready : DataGrants (fragmentOps image .save) c.cpu := by
    have code : fragmentOps image .save = (enterCode .key).map fun i => Op.core (.core i) := by
      cases image <;> decide +kernel
    rw [code]
    exact save_grants _ aligned (by simpa [shortFrame] using write)
  obtain ⟨save, first⟩ := fetched_fragment image base .save c.cpu
    (by simpa [Fragment.offset] using c.pc) c.code c.grants ready
  rw [Qualified.save_execution] at first
  obtain ⟨code, rights⟩ := first.keeps_code c.code c.grants
  have member : capacityRegion c.cpu ∈ shortShared image base c.cpu := by simp [shortShared]
  have read := caller_region_read c.cpu.mem _ (c.valid _ member)
    (fun p hit => c.readable p (.inl ⟨_, member, hit⟩)) 0 8 (by change _ ≤ 8; decide)
  have guardReady : DataGrants (fragmentOps image .capacity) (framed c.cpu) := by
    have safe : (framed c.cpu).mem.canRead (c.cpu.reg 12#5) 8 = true := by
      rw [framed, enteredFrame_memory]
      apply writeWords_canRead
      simpa [capacityRegion] using read
    rw [(Qualified.capacity_ops image).1]
    refine ⟨?_, rfl, rfl, rfl, trivial⟩
    change [Access.read ((framed c.cpu).reg 12#5 + 0#64) .double].all
      (Access.permitted (framed c.cpu).mem) = true
    rw [BitVec.add_zero, framed, enteredFrame_reg _ _ _ (by decide)]
    simp [Access.permitted, Crypto.RISCV64.Width.bytes, c.headerAligned, framed] at safe ⊢
    exact safe
  obtain ⟨check, second⟩ := fetched_fragment image base .capacity (framed c.cpu)
    (by rw [framed, enteredFrame_pc, c.pc]; rfl) code rights guardReady
  have front : Replay image.chunks base c.cpu (entryPrefix image) (save ++ check) (guarded image c.cpu) := by
    rw [Qualified.guarded, Qualified.save_execution]
    exact first.append second
  obtain ⟨inside, available⟩ := front.keeps_code c.code c.grants
  have branch := Qualified.reject_effect image c.cpu c.header_outside c.returnAligned c.short
  obtain ⟨status, third⟩ := fetched_fragment image base .short (guarded image c.cpu)
    (by rw [branch.1, c.pc]; rfl) inside available
    (by rw [(Qualified.capacity_ops image).2.1]; exact ⟨rfl, trivial⟩)
  let body := execute (fragmentOps image .short) (guarded image c.cpu)
  have same := c.post_status
  have stackRead : body.mem.canRead (body.reg 2#5) 112 = true := by
    rw [same.1, same.2, framed, enteredFrame_memory]
    apply writeWords_canRead
    have h := caller_region_read c.cpu.mem _ c.validStack (fun p hit => c.readable p (.inr hit))
      0 112 (by change _ ≤ 112; decide)
    simpa [shortFrame] using h
  obtain ⟨lastCode, lastRights⟩ := third.keeps_code inside available
  have exitReady : DataGrants (fragmentOps image .exit) body := by
    rw [fragmentOps, exit_decode, Option.getD_some]
    exact epilogue_ready body (by rw [same.2]; exact aligned) stackRead
  obtain ⟨leave, last⟩ := fetched_fragment image base .exit body
    (by rw [show body.pc = _ from branch.2.1, c.pc]; rfl) lastCode lastRights exitReady
  exact ⟨_, (front.append third).append last⟩

#print axioms Short.serial

end Crypto.Kzg.Challenge.RISCV64
