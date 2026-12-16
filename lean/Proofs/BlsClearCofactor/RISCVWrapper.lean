import Proofs.BlsClearCofactor.RISCVDispatch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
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

structure Main (entry s : CPU) : Prop where
  loaded : Loaded (imagesAt entry) s.mem
  grants : CodeGrants ((imagesAt entry).bytes .main) entry.pc s

theorem Stable.main (h : Stable c s) : Main c.cpu s := by
  have code := h.program.code
  refine ⟨⟨?_,?_⟩,c.baseEven,(allPerm_true_iff _ _ _ _).mpr ?_⟩
  · rintro ⟨⟩;exact code.bytes .main
  · rintro ⟨⟩;exact code.readOnly .main
  · intro i hi
    exact (allPerm_true_iff _ _ _ _).mp (h.program.place .main).executable i
      (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2))

theorem Main.clip (h : Main entry s) : Main entry (view (scopeAt entry) s) := by
  refine ⟨clipped_loaded _ _ _ h.loaded, h.grants.1,?_⟩
  rw [view_mem,restricted_exec (scope := scopeAt entry) (m := s.mem) (p := entry.pc)
    (n := byteLength ((imagesAt entry).bytes .main)) ?_]
  · exact h.grants.2
  · exact fun j hj => .inl (.inl ⟨.main,j,Nat.lt_of_lt_of_le hj (Nat.le_add_right _ 2),rfl⟩)

theorem chunk {ops : List Crypto.X25519.Invert.RISCV64.Op}
    (h : Main entry s)
    (parsed : checkFragment (imagesAt entry) .main i ops = true)
    (pc : s.pc = entry.pc + BitVec.ofNat 64 i)
    (data : DataGrants ops s) (limited : DataGrants ops (view (scopeAt entry) s))
    (same : observations ops s = observations ops (view (scopeAt entry) s)) :
    Replay (linkedAt entry) s (observations ops s) (execute ops s) ∧
      Permits (scopeAt entry) (observations ops s) := by
  refine ⟨embed_main (fragment_replay parsed pc h.loaded h.grants data),?_⟩
  rw [same]
  have r := fragment_replay (s := view (scopeAt entry) s) parsed pc h.clip.loaded h.clip.grants limited
  exact r.borrowed_accesses (restricted_scope _ _)

theorem Resources.frame_aligned (c : Resources base) : (frame c.cpu).base.toNat % 8 = 0 := by
  have := c.available
  have := c.aligned
  change (c.cpu.reg 2 - 112#64).toNat % 8 = 0
  rw [BitVec.toNat_sub];simp only [BitVec.toNat_ofNat];omega

theorem entry_data (c : Resources base) (s : CPU) (sp : s.reg 2 = c.cpu.reg 2)
    (wr : ∀ p, (frame c.cpu).Contains p → s.mem.canWrite p 1 = true) :
    DataGrants start s := by
  apply start_grants
  intro i hi
  change (Access.write (s.reg 2 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true
  rw [sp]
  exact write_window (s := s) c.frame_valid c.frame_aligned wr (8 * i) (by omega)
    (by change 8 * i + 8 ≤ 112;omega)

theorem start_run (c : Resources base) :
    Replay (linkedAt c.cpu) c.cpu (observations start c.cpu) (execute start c.cpu) ∧
      Permits (scopeAt c.cpu) (observations start c.cpu) := by
  have wr (p : Addr) (x : (frame c.cpu).Contains p) := c.writes p (.inl (c.frame_inside p x))
  refine chunk (stable c).main (start_checked c.cpu) (by simp) (entry_data c _ rfl wr)
    (entry_data c _ rfl ?_) (start_public rfl rfl)
  exact fun p x => restrict_byte_write (.inl (c.frame_inside p x)) (wr p x)

theorem block_run (h : Stable c s) (pc : s.pc = atIndex c.cpu.pc n.val) :
    Replay (linkedAt c.cpu) s (observations (block n) s) (execute (block n) s) ∧
      Permits (scopeAt c.cpu) (observations (block n) s) :=
  chunk h.main (sites c.cpu n).1 pc (block_grants _ n) (block_grants _ n) (block_public n rfl)

theorem exit_data (c : Resources base) (s : CPU) (sp : s.reg 2 = (frame c.cpu).base)
    (rd : ∀ p, (frame c.cpu).Contains p → s.mem.canRead p 1 = true) :
    DataGrants finish s := by
  apply finish_grants
  intro i hi
  change (Access.read (s.reg 2 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true
  rw [sp]
  exact read_window (s := s) c.frame_valid c.frame_aligned rd (8 * i) (by omega)
    (by change 8 * i + 8 ≤ 112;omega)

theorem finish_run (h : Stable c s) (pc : s.pc = atIndex c.cpu.pc 12)
    (sp : s.reg 2 = (frame c.cpu).base) :
    Replay (linkedAt c.cpu) s (observations finish s) (execute finish s) ∧
      Permits (scopeAt c.cpu) (observations finish s) := by
  have rd (p : Addr) (x : (frame c.cpu).Contains p) :=
    h.readable p 1 (c.readStack p (c.frame_inside p x))
  have off : startOffset 12 = 184 := by decide +kernel
  unfold atIndex at pc
  rw [off] at pc
  refine chunk h.main (boundary c.cpu).2 pc (exit_data c _ sp rd)
    (exit_data c _ sp ?_) (finish_public rfl rfl)
  exact fun p x => restrict_byte_read (.inr (.inl (c.frame_inside p x))) (rd p x)

#print axioms finish_run
#print axioms start_run
end Crypto.BlsClearCofactor.RISCV64
