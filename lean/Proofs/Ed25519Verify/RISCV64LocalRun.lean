import Proofs.Ed25519Verify.RISCV64FinalReplay
import Proofs.Ed25519Verify.RISCV64KeyGateRun
import Proofs.Ed25519Verify.RISCV64CopyWords

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access Width memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Poly1305.RISCV64 (execute dataEvents Op PublicFlow publicPath)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_scope restricted_read restricted_write)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_register)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice)

structure LocalResult (block : LocalBlock) (scope : BorrowScope) (s out : CPU) : Prop where
  pc : out.pc = (execute block.code s).pc
  registers : out.regs = (execute block.code s).regs
  bytes : ∀ p, scope.protected p → out.mem.read8 p = (execute block.code s).mem.read8 p

theorem LocalResult.reg {block scope s t} (q : LocalResult block scope s t) (r : Reg) :
    t.reg r = (execute block.code s).reg r := by simp only [CPU.reg, q.registers]

private theorem localPreserves (block : LocalBlock) (s : CPU) (r : Reg)
    (h : r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5) :
    (execute block.code s).reg r = s.reg r := by
  apply Crypto.Poly1305.RISCV64.execute_keeps_register
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases block <;> decide +kernel

theorem LocalResult.locals {block scope root s t} (q : LocalResult block scope s t) (l : Locals root s) :
    Locals root t := by
  have r (i : Reg) (h : i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 8#5 ∨ i = 9#5 ∨ i = 18#5 ∨ i = 19#5) :
      t.reg i = s.reg i := (q.reg i).trans (localPreserves block s i h)
  exact ⟨(r 2 (by decide)).trans l.1, (r 8 (by decide)).trans l.2.1, (r 9 (by decide)).trans l.2.2.1,
    (r 18 (by decide)).trans l.2.2.2.1, (r 19 (by decide)).trans l.2.2.2.2⟩

theorem LocalResult.platform {block scope s t} (q : LocalResult block scope s t) : KeepsPlatform s t := by
  intro r h
  rcases h with rfl | rfl <;> exact (q.reg _).trans (localPreserves _ _ _ (by decide))

theorem localEvents_eq (block : LocalBlock) {s t : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (sig : s.reg 18#5 = t.reg 18#5) (flag : s.reg 19#5 = t.reg 19#5) :
    observePolyCode block.code s = observePolyCode block.code t := by
  have q : PublicFlow [0, 2, 18, 19] s t := by
    refine ⟨pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
    · exact sp
    · exact sig
    · exact flag
  apply Crypto.Ed25519.PublicKey.RISCV64.Qualified.observed q
  cases block <;> decide +kernel

set_option maxRecDepth 16000 in
theorem local_run {scope : BorrowScope} {base : Addr} {s : CPU} (block : LocalBlock)
    (text : CallerText image base extent s)
    (held : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i))
    (pc : s.pc = base + BitVec.ofNat 64 block.offset)
    (baseEven : base.toNat % 2 = 0)
    (grants : ∀ a ∈ dataEvents block.code (view scope s),
      a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ next out, Progress scope env tick m s (observePolyCode block.code s) next out ∧ LocalResult block scope s out := by
  have even : s.pc.toNat % 2 = 0 := by rw [pc]; exact even_add baseEven block.offset (by cases block <;> decide +kernel)
  have path := local_replay block (clipText text held) pc even (restricted_scope scope s.mem) grants
  obtain ⟨next, out, ran, after, sys, own, jump, regs, bytes⟩ := replayResolved path env tick m board state
  exact ⟨next, out, ⟨ran, after, sys, own⟩, ⟨jump, regs, bytes⟩⟩

theorem read_word {scope : BorrowScope} {s : CPU} {region : Region} (area : ReadArea scope s region)
    (off : Nat) (fit : off + 8 ≤ region.bytes)
    (align : (region.base + BitVec.ofNat 64 off).toNat % 8 = 0) :
    let a := Access.read (region.base + BitVec.ofNat 64 off) .double
    a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  refine ⟨?_, area.ram.offset fit (by change 0 < 8; decide)⟩
  change (((region.base + BitVec.ofNat 64 off).toNat % 8 == 0) &&
    (view scope s).mem.canRead (region.base + BitVec.ofNat 64 off) 8) = true
  refine (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr align, ?_⟩
  rw [view_mem, restricted_read]
  · exact caller_region_read _ region area.ram.noWrap area.read off 8 fit
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact area.holds _ (caller_region_contains_offset _ area.ram.noWrap _ (by omega))

theorem write_word {scope : BorrowScope} {s : CPU} {region : Region} (area : WriteArea scope s region)
    (off : Nat) (fit : off + 8 ≤ region.bytes)
    (align : (region.base + BitVec.ofNat 64 off).toNat % 8 = 0) :
    let a := Access.write (region.base + BitVec.ofNat 64 off) .double
    a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  refine ⟨?_, area.ram.offset fit (by change 0 < 8; decide)⟩
  change (((region.base + BitVec.ofNat 64 off).toNat % 8 == 0) &&
    (view scope s).mem.canWrite (region.base + BitVec.ofNat 64 off) 8) = true
  refine (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr align, ?_⟩
  rw [view_mem, restricted_write]
  · exact caller_region_write _ region area.ram.noWrap area.write off 8 fit
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact area.owns _ (caller_region_contains_offset _ area.ram.noWrap _ (by omega))

end Crypto.Ed25519.Verify.RISCV64
