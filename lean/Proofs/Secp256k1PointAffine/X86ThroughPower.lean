import Proofs.Secp256k1PointAffine.X86PowerBounds

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul.X86_64 (readLimbs write_bytes)
open Crypto.P256.PointLoad.X86_64 (field_read_view)
open Crypto.P256.PointLoad (read_written_limbs)
open Crypto.Secp256k1.ModPow.X86_64 (stack destination)

set_option maxRecDepth 19500
set_option maxHeartbeats 7500000

attribute [local irreducible] openFrame seedFrame powerEntry

structure ThroughPower (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 79#64
  live : t.ms = none
  sp : t.regs.get .rsp = s.regs.get .rsp - 120#64
  output : t.regs.get .rbx = s.regs.get .rsi
  input : t.regs.get .rbp = s.regs.get .rdi
  pool : t.regs.get .r15 = (modulusTable base).base
  inverse : (readLimbs t.mem (t.regs.get .rsp)).value =
    Crypto.P256.ModPow.referenceValue prime (readLimbs s.mem (zArea s).base).value exponent
  rawOne : (readLimbs t.mem (t.regs.get .rsp + 32#64)).value = 1
  outside : ∀ p, ¬(stackBuffer s).Contains p → t.mem.read p = s.mem.read p
  saves : ∀ p, (savedArea s).Contains p → t.mem.read p = (openFrame s).mem.read p
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14

theorem Invocation.finish_power {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (opened : Opened s (openFrame s))
    (seeded : Seeded (openFrame s) (seedFrame (openFrame s)))
    (entry : PowerEntry base (seedFrame (openFrame s)) (powerEntry s))
    (h : Powered (powerEntry s) t (readLimbs s.mem (zArea s).base).value) :
    ThroughPower base s t := by
  have oldSP : (powerEntry s).regs.get .rsp = s.regs.get .rsp - 128#64 := by
    rw [entry.stack, seeded.registers, opened.stack, BitVec.sub_sub]
    rfl
  have sp : t.regs.get .rsp = s.regs.get .rsp - 120#64 := by
    rw [h.stack]
    change (powerEntry s).regs.get .rsp + 8#64 = _
    rw [oldSP]
    bv_omega
  have childStack : stack (powerEntry s) = nestedStack s := by
    unfold stack nestedStack stackBuffer
    rw [oldSP, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.regs.get .rsp - 128#64 - 208#64, 208⟩ : Region) = ⟨s.regs.get .rsp - 336#64, 208⟩
    rw [BitVec.sub_sub]
    rfl
  have dst : destination (powerEntry s) = inverseArea s := by
    unfold destination inverseArea stackBuffer
    rw [entry.output, seeded.registers, opened.stack, stackRegion_slice _ _ _ _ (by decide)]
  have link : (nestedLink s).base = (seedFrame (openFrame s)).regs.get .rsp - 8#64 := by
    rw [seeded.registers, opened.stack]
    unfold nestedLink stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.regs.get .rsp - 128#64 = s.regs.get .rsp - 120#64 - 8#64
    rw [BitVec.sub_sub]
    rfl
  have rawBase : (oneArea s).base = (openFrame s).regs.get .rsp + 32#64 := by
    rw [opened.stack]
    unfold oneArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.regs.get .rsp - 88#64 = s.regs.get .rsp - 120#64 + 32#64
    bv_omega
  have rawAt : (oneArea s).base = t.regs.get .rsp + 32#64 := by rw [rawBase, opened.stack, sp]
  have linkFit : (nestedLink s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.extent (by change 208 + 8 ≤ 336; decide)
  have rawFit : (oneArea s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.extent (by change 248 + 32 ≤ 336; decide)
  have linkKeeps (p : Val) (outside : ¬(nestedLink s).Contains p) :
      (powerEntry s).mem.read p = (seedFrame (openFrame s)).mem.read p := by
    have away := caller_outside_delta _ linkFit p outside
    rw [link] at away
    rw [entry.memory, ← byteView_read, byteView_write64, read8_of_cell p (write64_cells_outside _ _ p _ away),
      byteView_read]
  have rawKeeps (p : Val) (outside : ¬(oneArea s).Contains p) :
      (seedFrame (openFrame s)).mem.read p = (openFrame s).mem.read p := by
    have away := caller_outside_delta _ rawFit p outside
    rw [rawBase] at away
    rw [seeded.memory, ← byteView_read, write_bytes,
      read8_of_cell p (writeWords_outside _ _ _ 4 _ away), byteView_read]
  have powerKeeps (p : Val) (outsideStack : ¬(nestedStack s).Contains p) (outsideOut : ¬(inverseArea s).Contains p) :
      t.mem.read p = (powerEntry s).mem.read p :=
    h.memory p (childStack.symm ▸ outsideStack) (dst.symm ▸ outsideOut)
  have childInside : ∀ p, (nestedStack s).Contains p → (stackBuffer s).Contains p := regionSlice_inside (stackBuffer s) 0 208 c.stackRead.extent (by change 0 + 208 ≤ 336; decide)
  have inverseInside : ∀ p, (inverseArea s).Contains p → (stackBuffer s).Contains p := regionSlice_inside (stackBuffer s) 216 32 c.stackRead.extent (by change 216 + 32 ≤ 336; decide)
  have rawSame (p : Val) (hit : (oneArea s).Contains p) :
      t.mem.read p = (seedFrame (openFrame s)).mem.read p := by
    have away off bytes (order : off + bytes ≤ 248) : ¬(regionSlice (stackBuffer s) off bytes).Contains p :=
      fun busy => regionSlices_disjoint _ _ _ _ _ c.stackRead.extent order (by change 248 + 32 ≤ 336; decide) p ⟨busy, hit⟩
    exact (powerKeeps p (away 0 208 (by decide)) (away 216 32 (by decide))).trans
      (linkKeeps p (away 208 8 (by decide)))
  have raw : (readLimbs t.mem (t.regs.get .rsp + 32#64)).value = 1 := by
    rw [← rawAt]
    have value := read_limbs_agree rawFit rawSame 0 (by change 0 + 32 ≤ 32; decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at value
    rw [value, rawBase, seeded.memory, native_read_view, write_bytes]
    exact congrArg Crypto.P256.ModAdd.Words.value (read_written_limbs _ _ _)
  refine ⟨h.pc.trans entry.link, h.live, sp, ?_, ?_, ?_, ?_, raw, ?_, ?_,
    h.r12.trans (entry.r12.trans ((congrArg (fun r : Regs => r.get .r12) seeded.registers).trans opened.r12)),
    h.r13.trans (entry.r13.trans ((congrArg (fun r : Regs => r.get .r13) seeded.registers).trans opened.r13)),
    h.r14.trans (entry.r14.trans ((congrArg (fun r : Regs => r.get .r14) seeded.registers).trans opened.r14))⟩
  · exact h.output.trans (entry.parentOutput.trans ((congrArg (fun r : Regs => r.get .rbx) seeded.registers).trans opened.output))
  · exact h.input.trans (entry.parentInput.trans ((congrArg (fun r : Regs => r.get .rbp) seeded.registers).trans opened.input))
  · exact h.modulus.trans (entry.parentPool.trans ((congrArg (fun r : Regs => r.get .r15) seeded.registers).trans
      (opened.pool.trans (congrArg (fun v => v + 0x658#64) c.pc))))
  · have target : (destination (powerEntry s)).base = t.regs.get .rsp := by
      unfold destination
      rw [entry.output, seeded.registers, opened.stack, sp]
    rw [← target]
    exact h.value
  · intro p outside
    exact (powerKeeps p (fun hit => outside (childInside p hit)) (fun hit => outside (inverseInside p hit))).trans
      (c.entry_outside opened seeded entry p outside)
  · intro p hit
    have away off bytes (order : off + bytes ≤ 312) : ¬(regionSlice (stackBuffer s) off bytes).Contains p :=
      fun busy => regionSlices_disjoint _ _ _ _ _ c.stackRead.extent order (by change 312 + 24 ≤ 336; decide) p ⟨busy, hit⟩
    exact (powerKeeps p (away 0 208 (by decide)) (away 216 32 (by decide))).trans
      ((linkKeeps p (away 208 8 (by decide))).trans (rawKeeps p (away 248 32 (by decide))))


theorem Invocation.run_power {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    ∃ (t : Cpu) (child : Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base)),
      LinkedReplay (family base) a s (entryEvents s ++ child.trace) t ∧ ThroughPower base s t ∧
      child.cpu = powerEntry s ∧ Crypto.Secp256k1.ModPow.X86_64.initialExp child.cpu = exponent := by
  obtain ⟨start, opened, seeded, entry⟩ := c.enter_power
  obtain ⟨ready, mWord, zWord, eWord⟩ := c.power_ready start opened seeded entry
  let power := ready.invocation
  obtain ⟨path, h⟩ := execute_power power a _ rfl mWord zWord eWord
  exact ⟨power.returned, power, start.append path, c.finish_power opened seeded entry h, rfl, eWord⟩

end Crypto.Secp256k1.PointAffine.X86_64
