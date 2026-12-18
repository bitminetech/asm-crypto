import Proofs.BlsXmd.ARMPlan

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

variable {c : Context} {p : Plan c} {s t : CPU} {n i j : Nat} {dst : Bool}

theorem Protected.copy {sc : BorrowScope} {a b : Region}
    (rights : Access sc s.mem)
    (sourceOK : a.Valid) (destOK : b.Valid)
    (read : ∀ q, a.Contains q → sc.protected q)
    (write : ∀ q, b.Contains q → sc.exclusive q)
    (src : s.readReg64 (source dst) = addr a.base i)
    (dest : s.readReg64 .x10 = addr b.base j)
    (count : s.readReg64 .x12 = BitVec.ofNat 64 n)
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
    (src : s.readReg64 .x11 = addr p.work.base 72)
    (dest : s.readReg64 .x10 = addr p.work.base j)
    (count : s.readReg64 .x12 = BitVec.ofNat 64 p.suffix.size)
    (low : 368 ≤ j) (fits : j+p.suffix.size ≤ p.work.bytes) :
    CopyArgs false s p.suffix.size := by
  have len := p.suffix_size
  have cap := p.bound
  have ok := p.window.valid
  exact Protected.copy h.rights ok ok (fun q x => .inr (p.window.workHeld q x))
    p.window.workHeld src dest count (by omega) fits (by omega)
    (regionSlices_disjoint _ _ _ _ _ ok (by omega) fits)

theorem Stable.copied (h : Stable p s) (path : Prefix dst s t n n) : Stable p t := by
  have unchanged (r : Reg) (d9 : r ≠ .x9) (d10 : r ≠ .x10) (d11 : r ≠ .x11)
      (d12 : r ≠ .x12) (d24 : r ≠ .x24) : t.readReg64 r = s.readReg64 r := by
    apply path.other r d9 d10 _ d12
    cases dst <;> assumption
  exact ⟨path.stack.trans h.stack,path.live.trans h.live,
    (unchanged .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.len,
    (unchanged .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work,
    (unchanged .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.output,
    (unchanged .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.data,
    h.rights.keep path.frame⟩

def copyLog (dst : Bool) (s : CPU) (n : Nat) :=
  copyEvents s.pc s.sp (s.readReg64 (source dst)) (s.readReg64 .x10) n n

theorem Context.copy (c : Context) (site : CopySite) (args : CopyArgs site.tag s n)
    (pc : s.pc = addr c.base site.offset) (loaded : (c.code .worker).CodeLoaded s.mem)
    (live : s.status = .Running) :
    c.Local s (copyLog site.tag s n) (copied site.tag s n) ∧
    Prefix site.tag s (copied site.tag s n) n n :=
  ⟨local_path c (copy_replay c.image site args pc loaded live n (Nat.le_refl _))
    (copy_allowed _ _),copy_prefix args n (Nat.le_refl _)⟩

theorem Prefix.finish (path : Prefix dst s t n n) : t.pc = s.pc + 20 := by
  rw [path.pc,if_pos rfl]

#print axioms Protected.copy
#print axioms Stable.copy_suffix
#print axioms Stable.copied
#print axioms Context.copy
#print axioms Prefix.finish

end Crypto.BlsXmd.ARM64
