import Proofs.BlsSkToPk.RISCVVisible

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 view view_mem)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsG1Compress.RISCV64 (Caller scope constantsMember limbs_view sk_address sk_constants
  signLiteral AffineConstants codeArea sk_stable)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {base : Addr} {sc : BorrowScope} {s t : CPU}

theorem physical_constants (c : Caller base) (v : Visible sc c.cpu t) (held : subScope base c.cpu sc) :
    AffineConstants base t ∧ readLimbs t.mem (signLiteral base).base = BlsFpNeg.modulusWords ∧
    t.mem.read64 ((signLiteral base).base+48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
  have keep (p) (x : constantsMember base c.cpu p) :
      (view sc t).mem.cells p = c.cpu.mem.cells p := (v.cells p (held.1 _ (.inl (.inr (.inl x))))).symm
  have data := sk_stable (s := view sc t) c.affineConstants keep
  have sign (p) (x : (signLiteral base).Contains p) := keep p (.inr (.inr x))
  have w : readLimbs (view sc t).mem (signLiteral base).base = BlsFpNeg.modulusWords :=
    by
      rw [← c.signModulus]
      have valid := c.signWindow.extent
      change (signLiteral base).base.toNat + 56 ≤ 2^64 at valid
      apply Crypto.BlsFp2Mul.read_field_agree _ (by change (signLiteral base).base.toNat + 48 ≤ 2^64;omega)
      intro p h
      have upper := h.2
      change p.toNat < (signLiteral base).base.toNat + 48 at upper
      exact sign p ⟨h.1,by change p.toNat < (signLiteral base).base.toNat + 56;omega⟩
  have inv : (view sc t).mem.read64 ((signLiteral base).base+48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
    rw [← c.signInverse]
    apply read64_eq_of_cells
    intro i
    apply sign
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.signWindow.extent _ (by change 48 + i.val < 56;have := i.isLt;omega)
  rcases data with ⟨a,b,d,e,f,g,h⟩
  simp only [view_mem,limbs_view,restricted_read64] at w inv e f g h
  exact ⟨⟨a,b,d,e,f,g,h⟩,w,inv⟩

theorem scope_move (base : Addr) (v : Visible sc s t) : scope base t = scope base s := by
  have i : BlsG1Compress.RISCV64.input t = BlsG1Compress.RISCV64.input s := by
    rw [BlsG1Compress.RISCV64.input,BlsG1Compress.RISCV64.input,v.reg]
  have o : BlsG1Compress.RISCV64.output t = BlsG1Compress.RISCV64.output s := by
    rw [BlsG1Compress.RISCV64.output,BlsG1Compress.RISCV64.output,v.reg]
  have f : BlsG1Compress.RISCV64.frame t = BlsG1Compress.RISCV64.frame s := by
    rw [BlsG1Compress.RISCV64.frame,BlsG1Compress.RISCV64.frame,v.reg]
  simp only [scope,i,o,f,BlsG1Compress.RISCV64.codeMember,codeArea,sk_address base s t,sk_constants base s t]

def physicalCaller (c : Caller base) (v : Visible sc c.cpu t) (held : subScope base c.cpu sc)
    (canon : BlsG1Neg.Valid (BlsG1Compress.RISCV64.point t)) : Caller base := by
  have src : BlsG1Compress.RISCV64.input t = BlsG1Compress.RISCV64.input c.cpu := by
    rw [BlsG1Compress.RISCV64.input,BlsG1Compress.RISCV64.input,v.reg]
  have dst : BlsG1Compress.RISCV64.output t = BlsG1Compress.RISCV64.output c.cpu := by
    rw [BlsG1Compress.RISCV64.output,BlsG1Compress.RISCV64.output,v.reg]
  have f : BlsG1Compress.RISCV64.frame t = BlsG1Compress.RISCV64.frame c.cpu := by
    rw [BlsG1Compress.RISCV64.frame,BlsG1Compress.RISCV64.frame,v.reg]
  have z := physical_constants c v held
  have eq := scope_move base v
  have code (i : BlsG1Compress.RISCV64.Image) (j) (x : j < Crypto.Keccak256.byteLength i.bytes+2) :=
    held.1 _ (.inl (.inl ⟨i,caller_region_contains_offset _ (c.validCode i) j x⟩))
  refine {
    cpu := t,atEntry := v.pc.symm.trans c.atEntry
    alignedReturn := by rw [← v.reg];exact c.alignedReturn
    alignedStack := by rw [← v.reg];exact c.alignedStack
    stackAvailable := by rw [← v.reg];exact c.stackAvailable
    stackRAM := by rw [f];exact c.stackRAM
    inputWindow := by rw [src];exact c.inputWindow
    outputWindow := by rw [dst];exact c.outputWindow
    disjoint := by rw [src,dst];exact c.disjoint
    stackInput := by rw [f,src];exact c.stackInput
    stackOutput := by rw [f,dst];exact c.stackOutput
    noCodeWrite := ?_,noConstantWrite := ?_,validCode := ?_,loaded := ?_,placement := ?_
    codeAligned := fun i => by rw [sk_address base c.cpu t i];exact c.codeAligned i
    readInput := ?_,readOutput := ?_,writeOutput := ?_,readFrame := ?_,writeFrame := ?_,readConstants := ?_
    canonical := canon,affineConstants := z.1,signWindow := c.signWindow,signModulus := z.2.1,signInverse := z.2.2 }
  · rintro p hit ⟨i,x⟩
    rw [eq] at hit
    rw [codeArea,sk_address base c.cpu t i] at x
    exact c.noCodeWrite p hit ⟨i,x⟩
  · intro p hit x
    rw [eq] at hit
    rw [sk_constants base c.cpu t p] at x
    exact c.noConstantWrite p hit x
  · intro i
    rw [codeArea,sk_address base c.cpu t i];exact c.validCode i
  · intro i
    rw [sk_address base c.cpu t i]
    intro j lt
    exact (congrArg UInt8.ofBitVec (v.byte _ (code i j (by omega))).symm).trans (c.loaded i j lt)
  · intro i
    rw [sk_address base c.cpu t i]
    have x := c.placement i
    exact ⟨x.window,(v.exec _ _ (code i)).symm.trans x.executable,x.packed⟩
  · rw [src];exact fun p x => (v.read p (held.1 p (.inl (.inr (.inr x))))).symm.trans (c.readInput p x)
  · rw [dst];exact fun p x => (v.read p (held.1 p (.inr (.inl x)))).symm.trans (c.readOutput p x)
  · rw [dst];exact fun p x => (v.write p (held.2 p (.inl x))).symm.trans (c.writeOutput p x)
  · rw [f];exact fun p x => (v.read p (held.1 p (.inr (.inr x)))).symm.trans (c.readFrame p x)
  · rw [f];exact fun p x => (v.write p (held.2 p (.inr x))).symm.trans (c.writeFrame p x)
  · intro p x
    rw [sk_constants base c.cpu t p] at x
    exact (v.read p (held.1 p (.inl (.inr (.inl x))))).symm.trans (c.readConstants p x)

end Crypto.BlsSkToPk.RISCV64
