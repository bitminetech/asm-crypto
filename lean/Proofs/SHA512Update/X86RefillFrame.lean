import Proofs.SHA512Update.X86FreshDirect

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64 (addresses frame returned)
open Crypto.SHA512Blocks.X86_64.Caller (shortCall shortArgs storeCount pointCount singleton_count_prepared)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)

theorem buffer_stage_memory {site base rights s} (g : BufferPlacement site (base - 176#64) rights s) :
    (site.enter s).mem = (s.mem.writeSize .q (s.regs.get .rsp) 1#64).writeSize .q
      (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.offset + 23)) := by
  let call := callStart s
  have pre := buffers_effect s g.live
  have count := singleton_count_prepared (buffers s) pre.2.1
  have sp : call.regs.get .rsp = s.regs.get .rsp := count.2.2.1.trans pre.2.2.2.1
  have writes : call.mem = (buffers s).mem.writeSize .q ((buffers s).regs.get .rsp) 1#64 := by
    have live := pre.2.1
    simp [call, callStart, shortCall, shortArgs, storeCount, pointCount, step, Cpu.stopped, live,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
      Cpu.getReg, Cpu.writeMem, Value.trunc_q, Ea.addr, Ea.offset]
  have mem := Crypto.SHA512Blocks.X86_64.Caller.call_operands call site.delta g.call.live g.call.canonical
  have pos : call.rip + 5#64 = base + BitVec.ofNat 64 (site.offset + 23) := by
    rw [show call.rip = _ from g.call.site, BitVec.sub_add_cancel, BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 from rfl,
      ← BitVec.ofNat_add]
  rw [show (site.enter s).mem = _ from mem.2.2.2.2.2, writes, pre.2.2.1, pre.2.2.2.1, sp, pos]

theorem CallerMemory.buffer_stage_preserved {base rights entry s message extent site}
    (caller : CallerMemory base rights entry message extent) (g : BufferPlacement site (base - 176#64) rights s)
    (sp : s.regs.get .rsp = entry.regs.get .rsp - 56#64)
    (p : Val) (away : ¬ (regionSlice (frameRegion entry) 704 16).Contains p) :
    (site.enter s).mem.read p = s.mem.read p := by
  rw [buffer_stage_memory g]
  exact caller.stores_preserved _ _ _ _ sp p away

theorem CallerMemory.buffer_return_preserved {base rights entry s message extent site}
    (caller : CallerMemory base rights entry message extent) (g : BufferPlacement site (base - 176#64) rights s)
    (sp : s.regs.get .rsp = entry.regs.get .rsp - 56#64) (ctx : s.regs.get .rbx = entry.regs.get .rdi)
    (p : Val) (noFrame : ¬ (regionSlice (frameRegion entry) 8 712).Contains p)
    (noHash : ¬ (regionSlice (contextRegion entry) 0 64).Contains p) :
    (returned 1 (site.enter s)).mem.read p = s.mem.read p := by
  let core := site.enter s
  let diff := regionSlice (frameRegion entry) 8 712
  have df : 8 + 712 ≤ (frameRegion entry).bytes := by change 720 ≤ 768; decide
  have dv := regionSlice_valid _ _ _ caller.frameValid df
  have entered := (site.enter_replays g.pc g.live g.args g.count g.call).2.2
  have coreSP : core.regs.get .rsp = entry.regs.get .rsp - 64#64 := by
    rw [entered.stack, sp, BitVec.sub_sub]
    rfl
  have frameEq := core_frame_slice coreSP
  have hashEq := core_hash_slice (entered.context.trans ctx)
  have slice0 : regionSlice diff 0 696 = regionSlice (frameRegion entry) 8 696 := by simp [diff, regionSlice]
  have slice1 : regionSlice diff 696 16 = regionSlice (frameRegion entry) 704 16 := by
    simp only [diff, regionSlice, BitVec.add_assoc]
    rfl
  have localNoFrame : ¬ (frame core).Contains p := by
    intro h
    have inside : (regionSlice diff 0 696).Contains p := (frameEq.trans slice0.symm) ▸ h
    exact noFrame (regionSlice_inside _ _ _ dv (by change 696 ≤ 712; decide) p inside)
  have noStores : ¬ (regionSlice (frameRegion entry) 704 16).Contains p :=
    fun h => noFrame (regionSlice_inside _ _ _ dv (by change 712 ≤ 712; decide) p (slice1.symm ▸ h))
  have result := g.core.result
  exact (result.outside p (caller_outside_delta _ g.core.entry.geometry.frameValid p localNoFrame)
    (caller_outside_delta _ g.core.entry.geometry.hashValid p (fun h => noHash (hashEq ▸ h)))).trans
      (caller.buffer_stage_preserved g sp p noStores)

end Crypto.SHA512Update.X86_64
