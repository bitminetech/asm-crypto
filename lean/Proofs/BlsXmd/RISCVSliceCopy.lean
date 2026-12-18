import Proofs.BlsXmd.RISCVPlan

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_scope
  restricted_read64 restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint)
open Crypto.BlsXmd.ARM64 (part_mem part_byte Same)

open Crypto.BlsXmd.ARM64 (addr_aligned)
open Crypto.RISCV64 (entryStack)



variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat} {dst : Bool}
  {site : HashSite} {events trace : Events} {a : ByteArray}

theorem Protected.copy {sc : BorrowScope} {a b : Region}
    (rights : Rights sc s.mem)
    (sourceOK : a.Valid) (destOK : b.Valid)
    (read : ∀ q, a.Contains q → sc.protected q)
    (write : ∀ q, b.Contains q → sc.exclusive q)
    (src : s.reg (source dst) = addr a.base i)
    (dest : s.reg 6#5 = addr b.base j)
    (count : s.reg 28#5 = BitVec.ofNat 64 n)
    (fits : i+n ≤ a.bytes) (room : j+n ≤ b.bytes) (size : n < 2^64)
    (apart : (regionSlice a i n).Disjoint (regionSlice b j n)) :
    CopyArgs dst s n := by
  refine ⟨size,count,?_,?_,?_⟩
  · intro l hl
    rw [fromAddr,src]
    exact rights.read _ (read _ (part_mem sourceOK i n fits l hl))
  · intro l hl
    rw [toAddr,dest]
    exact rights.write _ (write _ (part_mem destOK j n room l hl))
  · intro k hk l hl
    rw [fromAddr,src,toAddr,dest]
    intro eq
    exact apart _ ⟨part_byte sourceOK i n fits k hk,eq.symm ▸ part_byte destOK j n room l hl⟩

theorem Stable.copy_suffix (h : Stable p s)
    (src : s.reg 7#5 = addr p.work.base 72)
    (dest : s.reg 6#5 = addr p.work.base j)
    (count : s.reg 28#5 = BitVec.ofNat 64 p.suffix.size)
    (low : 368 ≤ j) (fits : j+p.suffix.size ≤ p.work.bytes) :
    CopyArgs false s p.suffix.size := by
  have len := p.suffix_size
  have cap := p.bound
  have ok := p.window.valid
  exact Protected.copy h.rights ok ok (fun q x => .inr (p.window.workHeld q x))
    p.window.workHeld src dest count (by omega) fits (by omega)
    (regionSlices_disjoint _ _ _ _ _ ok (by omega) fits)

theorem Stable.copied (h : Stable p s) (path : Prefix dst s t n n) : Stable p t := by
  have unchanged (r : Reg) (d9 : r ≠ 5#5) (d10 : r ≠ 6#5) (d11 : r ≠ 7#5)
      (d12 : r ≠ 28#5) (d24 : r ≠ 22#5) : t.reg r = s.reg r := by
    apply path.other r d9 d10 _ d12
    cases dst <;> assumption
  exact ⟨(unchanged 2#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.stack,
    (unchanged 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.len,
    (unchanged 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work,
    (unchanged 21#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.output,
    (unchanged 24#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.data,
    h.rights.keep path.frame⟩


def copyLog (dst : Bool) (s : CPU) (n : Nat) :=
  copyEvents s.pc (s.reg (source dst)) (s.reg 6#5) n

theorem Context.copy (c : Context) (site : CopySite) (args : CopyArgs site.tag s n)
    (pc : s.pc = addr c.base site.offset) (loaded : c.Ready s) :
    c.Local s (copyLog site.tag s n) (copied site.tag s n) ∧
    Prefix site.tag s (copied site.tag s n) n n :=
  ⟨copy_replay c.image site args pc loaded n (Nat.le_refl _),copy_prefix args n (Nat.le_refl _)⟩

theorem Prefix.finish (path : Prefix dst s t n n) : t.pc = s.pc + 22 := by
  rw [path.pc,if_pos rfl]

#print axioms Protected.copy
#print axioms Stable.copy_suffix
#print axioms Stable.copied
#print axioms Context.copy
#print axioms Prefix.finish

end Crypto.BlsXmd.RISCV64
