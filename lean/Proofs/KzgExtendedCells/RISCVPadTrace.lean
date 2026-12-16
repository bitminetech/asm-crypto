import Proofs.KzgExtendedCells.RISCVAdvance
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)

open Crypto.X25519.Invert.RISCV64 (DataGrants observations execute)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.Baseline (CallAccess)

def padTrace (base : Addr) (src dst : Region) (i : Nat) : List (List Access) :=
  [[.fetch (base + 42#64) 2,.read (limb src i) .double],
   [.fetch (base + 44#64) 2,.write (limb dst i) .double],
   [.fetch (base + 46#64) 4,.write (limb dst (16384 + i)) .double],
   [.fetch (base + 50#64) 2],
   [.fetch (base + 52#64) 2],
   [.fetch (base + 54#64) 2],
   [.fetch (base + 56#64) 2],
   [.fetch (base + 58#64) 2]]

variable {base : Addr} {s u : CPU} {i : Nat} (c : Invocation base s) (p : Pad base s u i)

open Crypto.X25519.Invert.RISCV64 (Op scalar)
private theorem pad_bytes : padFragment =
    [scalar (.load .double 13 10 0) 2, scalar (.store .double 13 11 0) 2,
     scalar (.store .double 0 14 0) 4, scalar (.addi 10 10 8) 2, scalar (.addi 11 11 8) 2,
     scalar (.addi 14 14 8) 2, scalar (.addi 15 15 (-1#64)) 2, scalar (.branch .ne 15 0 (-16#64)) 2] := by
  decide +kernel

include p in
theorem Pad.trace (hi : i < 16384) : observations padFragment u = padTrace base (coeff s) (poly s) i := by
  have a := p.src
  have b := p.low
  have d := p.high
  simp (config := {decide := true}) [observations,padTrace,p.position hi,BitVec.add_assoc,pad_bytes,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write] at a b d ⊢
  all_goals simp [a,b,d]

private theorem aligned (b : Region) (h : b.base.toNat % 8 = 0) (j : Nat) :
    (limb b j).toNat % 8 = 0 := by
  rw [limb,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

include c p in
theorem Pad.grants (hi : i < 16384) : DataGrants padFragment u := by
  have read : (Access.read (u.reg 10#5 + 0#64) .double).permitted u.mem = true := by
    rw [p.src,BitVec.add_zero]
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes,aligned (coeff s) c.coeffAligned,beq_self_eq_true,Bool.true_and,p.readable c hi]
  have store (j : Nat) (hj : j < 32768) :
      (Access.write (limb (poly s) j) .double).permitted u.mem = true := by
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes,aligned (poly s) c.polyAligned,beq_self_eq_true,Bool.true_and,p.write j hj]
  have low : (Access.write (u.reg 11#5 + 0#64) .double).permitted u.mem = true := by
    rw [p.low,BitVec.add_zero]; exact store _ (by omega)
  have high : (Access.write (u.reg 14#5 + 0#64) .double).permitted u.mem = true := by
    rw [p.high,BitVec.add_zero]; exact store _ (by omega)
  simp (config := {decide := true}) [Crypto.RISCV64.Width.store,DataGrants,Access.permitted,
    canWrite_write64,pad_bytes,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write] at read low high ⊢
  exact ⟨read,low,high⟩

include c p in
theorem Pad.path (hi : i < 16384) :
    Replay (images base) u (padTrace base (coeff s) (poly s) i) (padOut u) := by
  obtain ⟨loaded,code⟩ := c.reload (u := u) p.fixed
  have steps : execute padFragment u = padOut u := by rw [lifted_execute,pad_lift,pad_effect]
  rw [←steps,←p.trace hi]
  exact fragment_replay (r := ()) (pad_checked base) (p.position hi) loaded code (p.grants c hi)

end Crypto.Kzg.ExtendedCells.RISCV64
