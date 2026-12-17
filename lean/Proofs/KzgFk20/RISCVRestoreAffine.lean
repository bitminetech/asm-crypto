import Proofs.BlsG1Compress.RISCVAffineAmbient

namespace Crypto.BlsG1Affine.RISCV64.Ambient

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_write restricted_exec restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

open Crypto.Poly1305.RISCV64
open Crypto.BlsFpInverse.RISCV64.Standard (callEvents preludeImage entry linkStep powAt tailImage finish)

open Crypto.BlsFpInverse.RISCV64.Standard
  (linkInstruction powerEntry entered prepare link_effect prelude_access tail_access prelude_permissions
    prelude_valid prelude_decode tail_valid tail_decode schedule_owned_segment)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)


private theorem fkInverse {sc : BorrowScope} {base : Addr} {c : FpInvocation base}
    {events : List (List Access)} {small : CPU}
    (run : Crypto.BlsFpInverse.RISCV64.Standard.Native c events small)
    (start serial : CPU) (pc : serial.pc = inverseBase start)
    (seen : c.cpu = view sc serial) :
    ∃ u, FullPath start serial events u ∧ small = view sc u ∧
      (∀ p, ¬sc.exclusive p → u.mem.cells p = serial.mem.cells p) := by
  cases run with
  | @call s front middle back before power powered after =>
    obtain ⟨prologue, rawBefore, viewEntry, changesEntry⟩ := restore_poly (scope := sc) before serial seen
    have aligned : c.cpu.pc.toNat % 2 = 0 := c.pc.symm ▸ c.codeAligned
    have marked : powerEntry c.cpu = view sc (linkStep prologue) := by
      rw [← link_effect c.cpu aligned, viewEntry]
      rfl
    obtain ⟨poweredOut, rawPower, viewPower, changesPower⟩ := restore_power (scope := sc) power (linkStep prologue) marked
    obtain ⟨serialOut, rawAfter, same, changesTail⟩ := restore_poly (scope := sc) after poweredOut viewPower
    have sameEntry : c.cpu.pc = serial.pc := by rw [seen]; rfl
    have sameBase : base = serial.pc := c.pc.symm.trans sameEntry
    have samePower : s.pc = poweredOut.pc := by rw [viewPower]; rfl
    rw [sameBase] at rawPower
    rw [sameEntry] at rawBefore
    rw [samePower] at rawAfter

    refine ⟨serialOut, ?_, same, ?_⟩
    · rw [sameBase]
      exact .inverse pc rawBefore rawPower rawAfter
    · exact fun p away => (changesTail p away).trans ((changesPower p away).trans (changesEntry p away))

theorem restoreFkAffine {base : Addr} {c : Invocation base} {s t serial : CPU} {events}
    (run : Native c s events t) (seen : s = view c.ambient serial) :
    ∃ u, FullPath c.cpu serial events u ∧ t = view c.ambient u ∧
      (∀ p, ¬c.ambient.exclusive p → u.mem.cells p = serial.mem.cells p) := by
  induction run generalizing serial with
  | nil => exact ⟨serial,.nil _,seen,fun _ _ => rfl⟩
  | segment ctx ordinary run =>
    cases ordinary
    obtain ⟨z,p,eq,h⟩ := restore_replay run serial seen
    exact ⟨z,.segment p,eq,h⟩
  | @inverse start finish off trace entry ctx even canonical run =>
    have beforePC : start.pc = serial.pc := by rw [seen];rfl
    exact fkInverse run c.cpu serial (beforePC.symm.trans entry.pc) seen
  | @multiply start finish trace ctx pc run =>
    obtain ⟨outSerial, raw, endpoint, footprint⟩ := restore_poly (scope := c.ambient) run serial seen
    have samePC : start.pc = serial.pc := by rw [seen];rfl
    rw [samePC] at raw
    exact ⟨outSerial,.multiply (samePC.symm.trans pc) raw,endpoint,footprint⟩
  | append _ _ left right =>
    obtain ⟨x,p,h,a⟩ := left seen
    obtain ⟨y,q,i,b⟩ := right h
    exact ⟨y,.append p q,i,fun ptr no => (b ptr no).trans (a ptr no)⟩

#print axioms restoreFkAffine
end Crypto.BlsG1Affine.RISCV64.Ambient
