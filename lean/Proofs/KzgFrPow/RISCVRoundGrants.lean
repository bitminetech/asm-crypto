import Proofs.KzgFrPow.RISCVRoundMemory
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Kzg.FrMul.RISCV64 (CallGrants leftRegion rightRegion resultRegion stackRegion constantRegion)
open Crypto.Poly1305.RISCV64 (CodeGrants aligned_add)

theorem read_access (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (baseAlign : r.base.toNat % 8 = 0) (readable : ∀ p, r.Contains p → m.canRead p 1 = true)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  have offAlign : (BitVec.ofNat 64 off).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
  have align := aligned_add r.base _ baseAlign offAlign
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, align, beq_self_eq_true, Bool.true_and]
  exact caller_region_read m r valid readable off 8 fits

theorem write_access (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (baseAlign : r.base.toNat % 8 = 0) (writeable : ∀ p, r.Contains p → m.canWrite p 1 = true)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  have offAlign : (BitVec.ofNat 64 off).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
  have align := aligned_add r.base _ baseAlign offAlign
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, align, beq_self_eq_true, Bool.true_and]
  exact caller_region_write m r valid writeable off 8 fits

private theorem base_aligned (s : CPU) (align : (s.reg 2#5).toNat % 8 = 0) :
    (innerStack s).base.toNat % 8 = 0 := by
  change (s.reg 2#5 - 80#64 + 0#64).toNat % 8 = 0
  rw [BitVec.add_zero, BitVec.toNat_sub]
  change ((2 ^ 64 - 80 + (s.reg 2#5).toNat) % 2 ^ 64) % 8 = 0
  omega

theorem RoundMemory.product_grants {base : Addr} {s : CPU} (m : RoundMemory base s)
    (site : ProductSite) (areas : ProductAreas site base s) : CallGrants (site.entered s) := by
  let u := site.entered s
  have memory : u.mem = s.mem :=
    (site.entry s (s.pc - BitVec.ofNat 64 site.prepareOffset) (by rw [BitVec.sub_add_cancel])).2.2.2.2.2.1
  have spans := m.footprints site areas
  have accAlign : (accumulatorArea s).base.toNat % 8 = 0 := by rw [accumulator_base]; exact m.aligned
  have copyAlign : (copyArea s).base.toNat % 8 = 0 := aligned_add _ 32#64 m.aligned (by decide)
  have tmpAlign : (temporaryArea s).base.toNat % 8 = 0 := by
    change (s.reg 2#5 - 80#64 + 144#64).toNat % 8 = 0
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact aligned_add _ 64#64 m.aligned (by decide)
  have accInside (p : Addr) (h : (accumulatorArea s).Contains p) :=
    regionSlice_inside (roundStack s) 80 32 m.frame (by change 112 ≤ 176; decide) p h
  have tmpInside (p : Addr) (h : (temporaryArea s).Contains p) :=
    regionSlice_inside (roundStack s) 144 32 m.frame (by change 176 ≤ 176; decide) p h
  have scratchInside (p : Addr) (h : (innerStack s).Contains p) :=
    regionSlice_inside (roundStack s) 0 80 m.frame (by change 80 ≤ 176; decide) p h
  have copyInside (p : Addr) (h : (copyArea s).Contains p) :=
    regionSlice_inside (roundStack s) 112 32 m.frame (by change 144 ≤ 176; decide) p (copy_area_slice s ▸ h)
  have leftInside : ∀ p, (leftArea site s).Contains p → (roundStack s).Contains p := by
    cases site <;> assumption
  have rightInside : ∀ p, (rightArea site s).Contains p → (roundStack s).Contains p := by
    cases site <;> assumption
  have outputInside : ∀ p, (outputArea site s).Contains p → (roundStack s).Contains p := by
    cases site <;> assumption
  have leftAlign : (leftArea site s).base.toNat % 8 = 0 := by cases site <;> assumption
  have rightAlign : (rightArea site s).base.toNat % 8 = 0 := by cases site <;> assumption
  have outputAlign : (outputArea site s).base.toNat % 8 = 0 := by cases site <;> assumption
  have leftWidth : (leftArea site s).bytes = 32 := by cases site <;> rfl
  have rightWidth : (rightArea site s).bytes = 32 := by cases site <;> rfl
  have outputWidth : (outputArea site s).bytes = 32 := by cases site <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off aligned fits
    change (Access.read ((leftRegion u).base + BitVec.ofNat 64 off) .double).permitted u.mem = _
    rw [areas.left, memory]
    exact read_access s.mem _ (areas.left ▸ spans.left) leftAlign (fun p h => m.stackRead p (leftInside p h))
      off aligned (leftWidth.symm ▸ fits)
  · intro off aligned fits
    change (Access.read ((rightRegion u).base + BitVec.ofNat 64 off) .double).permitted u.mem = _
    rw [areas.right, memory]
    exact read_access s.mem _ (areas.right ▸ spans.right) rightAlign (fun p h => m.stackRead p (rightInside p h))
      off aligned (rightWidth.symm ▸ fits)
  · intro off aligned fits
    change (Access.read ((constantRegion u).base + BitVec.ofNat 64 off) .double).permitted u.mem = _
    rw [areas.constants, memory]
    exact read_access s.mem _ m.pool m.poolAligned m.poolRead off aligned fits
  · intro off aligned fits
    change (Access.write ((resultRegion u).base + BitVec.ofNat 64 off) .double).permitted u.mem = _
    rw [areas.output, memory]
    exact write_access s.mem _ (areas.output ▸ spans.result) outputAlign (fun p h => m.stackWrite p (outputInside p h))
      off aligned (outputWidth.symm ▸ fits)
  · intro off aligned fits
    change (Access.read ((stackRegion u).base + BitVec.ofNat 64 off) .double).permitted u.mem = _
    rw [areas.scratch, memory]
    exact read_access s.mem _ (areas.scratch ▸ spans.stack) (base_aligned s m.aligned)
      (fun p h => m.stackRead p (scratchInside p h)) off aligned (by change off + 8 ≤ 80; omega)
  · intro off aligned fits
    change (Access.write ((stackRegion u).base + BitVec.ofNat 64 off) .double).permitted u.mem = _
    rw [areas.scratch, memory]
    exact write_access s.mem _ (areas.scratch ▸ spans.stack) (base_aligned s m.aligned)
      (fun p h => m.stackWrite p (scratchInside p h)) off aligned (by change off + 8 ≤ 80; omega)

theorem RoundMemory.product_ready {base : Addr} {s : CPU} (memory : RoundMemory base s)
    (site : ProductSite) (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (code : LinkedCodeLoaded base s.mem) (powerExec : CodeGrants Routine.power.bytes (Routine.power.address base) s)
    (productExec : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) s) :
    RoundProductReady site base s := by
  have areas := site.areas pc
  have executable : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) (site.entered s) :=
    ⟨productExec.align, by rw [(site.entry s base pc).2.2.2.2.2.1]; exact productExec.executable⟩
  have link : (base + BitVec.ofNat 64 site.returnOffset).toNat % 2 = 0 := by
    have align : (base).toNat % 2 = 0 := powerExec.align
    cases site <;> rw [BitVec.toNat_add] <;> simp [ProductSite.returnOffset, ProductSite.prepareOffset] <;> omega
  exact ⟨pc, code, powerExec, executable, memory.product_grants site areas, memory.footprints site areas,
    memory.product_inputs site areas, Crypto.HMACSHA256.RISCV64.aligned_link _ link⟩

end Crypto.Kzg.FrPow.RISCV64
