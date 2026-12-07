import Proofs.BlsPsi2.RISCVNormalizeSetup

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)

def maskedOneCPU (s : CPU) := normalMany (normalCPU s) 6
def normalizedCPU (s : CPU) := clearMany (zeroCPU (maskedOneCPU s)) 6

def normalizationTrace (s : CPU) : List (List Access) :=
  observations normalizeArgs s ++ normalSchedule (s.pc+18#64) (s.reg 9+192#64) (s.pc+26704#64) 6 ++
    observations zeroArgs (maskedOneCPU s) ++ zeroSchedule (s.pc+36#64) (s.reg 9+240#64) 6

structure NormalTail {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  pc : t.pc = base+204#64
  point : t.reg 9 = c.cpu.reg 10
  stack : t.reg 2 = c.cpu.reg 2-304#64
  status : t.reg 10 = 0#64
  maskPC : (maskedOneCPU s).pc = base+192#64
  firstMemory : (maskedOneCPU s).mem =
    writeWords s.mem (lowZ c.cpu).base
      (fun i => s.mem.read64 ((oneArea base).base+BitVec.ofNat 64 (8 * i)) &&& finiteMask (finite c.cpu)) 6
  finishMemory : t.mem = writeWords (maskedOneCPU s).mem (highZ c.cpu).base (fun _ => 0#64) 6
  ctx : Context c t

private theorem z_aligned {base : Addr} (c : Invocation base) (n : Nat) (hn : n % 8 = 0) (fits : n < 2^64) :
    ((pointArea c.cpu).base+BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits]
  have aligned := c.point.aligned
  omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem normalization {base : Addr} {c : Invocation base} {s : CPU}
    (b : BeforeNormal c s) :
    Replay riscvInstructions base s (normalizationTrace s) (normalizedCPU s) ∧
      NormalTail c s (normalizedCPU s) := by
  let one := normalCPU s
  have a := normal_arguments s
  have start := normalize_setup_replay b.pc (b.ctx.mapped.loaded .wrapper) (b.ctx.mapped.grants .wrapper)
  have init := b.ctx.advance start
  have onePC : one.pc = base+178#64 := a.pc.trans (by rw [b.pc,BitVec.add_assoc]; rfl)
  have oneDst : one.reg 13 = (lowZ c.cpu).base := a.output.trans (by rw [b.point]; rfl)
  have oneAddr : (oneArea base).base = base+26864#64 := by
    change base+BitVec.ofInt 64 riscvOneDelta+56#64 = _
    rw [BitVec.add_assoc,show BitVec.ofInt 64 riscvOneDelta+56#64 = 26864#64 by decide +kernel]
  have oneSrc : one.reg 14 = (oneArea base).base :=
    a.source.trans (by rw [b.pc,BitVec.add_assoc,oneAddr]; rfl)
  have oneMask : one.reg 15 = finiteMask (finite c.cpu) := a.mask.trans b.mask
  have dst : copiedRegion (one.reg 13) 6 = lowZ c.cpu := by rw [oneDst]; rfl
  have src : copiedRegion (one.reg 14) 6 = oneArea base := by rw [oneSrc]; rfl
  have dstValid : (copiedRegion (one.reg 13) 6).Valid := dst.symm ▸ lowZ_valid c
  have srcValid : (copiedRegion (one.reg 14) 6).Valid := src.symm ▸ c.oneInput.extent
  have apart : (copiedRegion (one.reg 13) 6).Disjoint (copiedRegion (one.reg 14) 6) := by
    rw [dst,src]
    exact fun p h => c.separated p (.inl (lowZ_inside c p h.1)) (.inr (.inr (.inl h.2)))
  have reads (i : Nat) (fits : i < 6) :
      (Access.read (one.reg 14+BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true := by
    rw [oneSrc]
    exact range_read c.oneInput.extent c.oneInput.aligned (fun p hp => c.readConstants p (.inr (.inl hp)))
      (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)
  have writes (i : Nat) (fits : i < 6) :
      (Access.write (one.reg 13+BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true := by
    rw [oneDst]
    exact range_write (lowZ_valid c) (z_aligned c 192 (by decide) (by decide))
      (fun p hp => c.writePoint p (lowZ_inside c p hp)) (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)
  have norms := normal_many_path init onePC dstValid srcValid apart a.count reads writes 6 (by decide)
  have result : Normalized one (maskedOneCPU s) 6 := normalized_many one dstValid srcValid apart a.count 6 (by decide)
  have endOne : (maskedOneCPU s).pc = base+192#64 := result.pc.trans (by rw [if_pos rfl,onePC,BitVec.add_assoc]; rfl)
  have startZero := zero_setup_replay endOne ((init.advance norms).mapped.loaded .wrapper)
    ((init.advance norms).mapped.grants .wrapper)
  let z := zeroCPU (maskedOneCPU s)
  have b0 := zero_arguments (maskedOneCPU s)
  have zeroPC : z.pc = base+196#64 := b0.pc.trans (by rw [endOne,BitVec.add_assoc]; rfl)
  have zeroDst : z.reg 13 = (highZ c.cpu).base := b0.dest.trans (result.dst.trans (by
    rw [oneDst]
    change c.cpu.reg 10+192#64+48#64 = c.cpu.reg 10+240#64
    rw [BitVec.add_assoc]
    rfl))
  have zwrites (i : Nat) (fits : i < 6) :
      (Access.write (z.reg 13+BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true := by
    rw [zeroDst]
    exact range_write (highZ_valid c) (z_aligned c 240 (by decide) (by decide))
      (fun p hp => c.writePoint p (highZ_inside c p hp)) (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)
  have zeros := zero_many_path ((init.advance norms).advance startZero) zeroPC b0.status b0.count zwrites 6 (by decide)
  have last : Cleared z (normalizedCPU s) 6 := cleared_many z b0.status b0.count 6 (by decide)
  have zeroOffset : z.pc = s.pc+36#64 := by rw [show z.pc = _ from zeroPC,b.pc,BitVec.add_assoc]; rfl
  have zeroAddress : z.reg 13 = s.reg 9+240#64 := by rw [zeroDst,b.point]; rfl
  change Replay riscvInstructions base z (zeroSchedule z.pc (z.reg 13) 6) (normalizedCPU s) at zeros
  rw [zeroOffset,zeroAddress] at zeros
  change Replay riscvInstructions base one (normalSchedule one.pc (one.reg 13) (one.reg 14) 6) (maskedOneCPU s) at norms
  rw [show one.pc = _ from a.pc,show one.reg 13 = _ from a.output,show one.reg 14 = _ from a.source] at norms
  have path : Replay riscvInstructions base s (normalizationTrace s) (normalizedCPU s) := by
    simpa only [normalizationTrace,List.append_assoc] using
      append_replay start (append_replay norms (append_replay startZero zeros))
  refine ⟨path,⟨last.pc.trans (by rw [if_pos rfl,zeroPC,BitVec.add_assoc]; rfl),
    last.point.trans (b0.point.trans (result.point.trans (a.point.trans b.point))),
    last.stack.trans (b0.stack.trans (result.stack.trans (a.stack.trans b.stack))),
    last.value,endOne,?_,?_,b.ctx.advance path⟩⟩
  · exact result.memory.trans (by rw [a.mem,oneDst,oneSrc,oneMask])
  · exact last.memory.trans (by rw [b0.mem,zeroDst])

end Crypto.BlsPsi2.RISCV64
