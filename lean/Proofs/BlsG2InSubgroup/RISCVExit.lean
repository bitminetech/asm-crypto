import Proofs.BlsG2InSubgroup.RISCVStore
import Proofs.BlsG2InSubgroup.RISCVLeave

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_scope restricted_exec)
open Crypto.BlsG2Mul.Standard.RISCV64 (clipped_loaded)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64.Linked (fragment_replay checkFragment)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {c : Resources base} {i : Nat} {n : Site}

variable {d : Resources base} {env : c.Environment} {env' : d.Environment}

open Crypto.BlsG2Mul.Standard.RISCV64 (observations_count)


open Crypto.X25519.Invert.RISCV64 (dataGrants_append observations_append)
open Crypto.ARM64.Imported (canRead_write64)

theorem finish_public (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (dst : s.reg 9 = t.reg 9) (flag : s.reg 20 = t.reg 20) :
    observations finish s = observations finish t := by
  obtain ⟨a,l⟩ := output_effect s
  obtain ⟨b,r⟩ := output_effect t
  have eq := leave_public (a.pcEq.trans (by rw [b.pcEq,pc])) (a.stack.trans (sp.trans b.stack.symm))
  rw [show finish = output ++ leave from rfl,observations_append,observations_append,eq,l,r,pc,dst,flag]

theorem exit_data (c : Resources base) (s : CPU)
    (sp : s.reg 2 = c.cpu.reg 2 - 912#64) (dst : s.reg 9 = loc c.cpu .result)
    (flag : s.reg 20 = c.cpu.reg 11)
    (rd : ∀ p, (frame c.cpu).Contains p → s.mem.canRead p 1 = true)
    (pt : ∀ p, (slot c.cpu .result).Contains p → s.mem.canRead p 1 = true)
    (wr : ∀ p, (flagRegion c.cpu).Contains p → s.mem.canWrite p 1 = true) :
    DataGrants finish s := by
  rw [show finish = output ++ leave from rfl,dataGrants_append]
  constructor
  · rw [show output = scan 12 ++ storeFlag from rfl,dataGrants_append]
    constructor
    · apply scan_data
      intro i hi
      rw [dst]
      exact read_window (s := s) (c.layout.valid .result) (c.layout.aligned .result)
        pt (192 + 8 * i) (by omega) (by change _ ≤ 288;omega)
    · have b := (scan_effect s 12).1
      apply store_data
      rw [b.mem,b.kept 20 (by decide) (by decide),flag]
      have h := write_window (s := s) c.flagValid c.flagAligned wr 0 (by decide) (by change 0+8 ≤ 8;decide)
      simpa only [flagRegion,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h
  · have h := (output_effect s).1
    apply leave_grants
    intro i hi
    change (Access.read ((execute output s).reg 2 + BitVec.ofNat 64 (864 + 8 * i)) .double).permitted _ = true
    rw [h.stack,sp,BitVec.ofNat_add,←BitVec.add_assoc,
      show c.cpu.reg 2 - 912#64 + BitVec.ofNat 64 864 = (frame c.cpu).base by
        change _ = c.cpu.reg 2-48#64; bv_omega]
    apply read_window (s := execute output s) c.frame_valid c.frame_aligned _ (8 * i)
      (by omega) (by change _ ≤ 48;omega)
    intro p hp
    rw [h.mem]
    exact canRead_write64 _ _ _ _ _ (rd p hp)

theorem Cursor.dst (x : Cursor env 3 s e) : s.reg 9 = loc c.cpu .result :=
  congrFun x.bankEq .result

theorem finish_run (x : Cursor env 3 s e) :
    Replay (linkedAt c.cpu) s (observations finish s) (execute finish s) ∧
      Permits (scopeAt c.cpu) (observations finish s) := by
  have rd (p : Addr) (h : (frame c.cpu).Contains p) :=
    x.stable.readable p 1 (c.readStack p (c.frame_inside p h))
  have pt (p : Addr) (h : (slot c.cpu .result).Contains p) :=
    x.stable.readable p 1 (c.reads .result p h)
  have wr (p : Addr) (h : (flagRegion c.cpu).Contains p) := x.stable.writable p (.inr h)
  have pc : s.pc = c.cpu.pc + BitVec.ofNat 64 70 := x.pc
  refine chunk x.stable.main (boundary c.cpu).2 pc (exit_data c _ x.stack x.dst x.flag rd pt wr)
    (exit_data c _ x.stack x.dst x.flag ?_ ?_ ?_) (finish_public rfl rfl rfl rfl)
  · exact fun p a => restrict_byte_read (.inr (.inl (c.frame_inside p a))) (rd p a)
  · exact fun p a => restrict_byte_read (c.held .result p a) (pt p a)
  · exact fun p a => restrict_byte_write (.inr a) (wr p a)

#print axioms finish_run
end Crypto.BlsG2InSubgroup.RISCV64
