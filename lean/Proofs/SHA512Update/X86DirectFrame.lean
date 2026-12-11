import Proofs.SHA512Update.X86DirectAdmission

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64 (addresses frame returned)
open Crypto.SHA512Blocks.X86_64.Caller (fullCall fullBuffers_effect countArgs_effect call_operands)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (store64_outside savedBase savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (savedReg)

theorem direct_stage_memory {base rights s} (prep : DirectPreparation base rights s) (alive : s.ms = none) :
    (directTarget s).mem = (s.mem.writeSize .q (s.regs.get .rsp) (s.regs.get .rdx)).writeSize .q
      (s.regs.get .rsp - 8#64) (base + 178#64) := by
  let mid := directPrepared s
  let call := fullCall mid
  let core := directTarget s
  have pre := fullBuffers_effect s alive
  have args := countArgs_effect mid pre.2.1
  have effect := call_operands call 430#64 prep.called.live prep.called.canonical
  have sp : call.regs.get .rsp = s.regs.get .rsp :=
    (Crypto.SHA512Blocks.X86_64.Caller.dynamic_count_prepared mid pre.2.1).2.2.1.trans pre.2.2.1
  change core.mem = _
  rw [show core.mem = _ from effect.2.2.2.2.2, show call.mem = _ from args.2.2.2,
    show mid.mem = _ from pre.2.2.2.2.2.2, show mid.regs.get .rsp = _ from pre.2.2.1,
    show mid.regs.get .rdx = _ from pre.2.2.2.2.2.1, sp, prep.called.site, BitVec.add_assoc]
  rfl

theorem core_frame_slice {entry core : Cpu} (stack : core.regs.get .rsp = entry.regs.get .rsp - 64#64) :
    frame core = regionSlice (frameRegion entry) 8 696 := by
  unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
  rw [stack]
  change (⟨entry.regs.get .rsp - 64#64 - 48#64 - 648#64, 696⟩ : Region) =
      ⟨entry.regs.get .rsp - 768#64 + 8#64, 696⟩
  congr 1
  bv_omega

theorem core_hash_slice {entry core : Cpu} (ctx : core.regs.get .rdi = entry.regs.get .rdi) :
    (addresses core).hashRegion = regionSlice (contextRegion entry) 0 64 := by
  change (⟨core.regs.get .rdi, 64⟩ : Region) = ⟨entry.regs.get .rdi + 0#64, 64⟩
  rw [ctx, BitVec.add_zero]

theorem CallerMemory.stores_preserved {base rights entry message extent}
    (caller : CallerMemory base rights entry message extent)
    (mem : Mem) (sp count ret : Val) (stack : sp = entry.regs.get .rsp - 56#64)
    (p : Val) (away : ¬ (regionSlice (frameRegion entry) 704 16).Contains p) :
    ((mem.writeSize .q sp count).writeSize .q (sp - 8#64) ret).read p = mem.read p := by
  have a : sp = (frameRegion entry).base + 712#64 := by
    rw [stack]; change _ = entry.regs.get .rsp - 768#64 + 712#64; bv_omega
  have small (o : Nat) (oMin : 704 ≤ o) (oMax : o + 8 ≤ 720)
      (here : (regionSlice (frameRegion entry) o 8).Contains p) :
      (regionSlice (frameRegion entry) 704 16).Contains p := by
    have fits : 704 + 16 ≤ (frameRegion entry).bytes := by change 720 ≤ 768; decide
    have all := regionSlice_valid _ _ _ caller.frameValid fits
    let k := o - 704
    have split : o = 704 + k := by omega
    have inside : regionSlice (frameRegion entry) o 8 =
        regionSlice (regionSlice (frameRegion entry) 704 16) k 8 := by
      unfold regionSlice
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 704 = 704#64 from rfl, ← BitVec.ofNat_add, ← split]
    exact regionSlice_inside _ _ _ all (by change k + 8 ≤ 16; omega) p (inside ▸ here)
  have over (o : Nat) (oMin : 704 ≤ o) (oMax : o + 8 ≤ 720) :
      8 ≤ (p - (regionSlice (frameRegion entry) o 8).base).toNat :=
    caller_outside_delta _ (regionSlice_valid _ _ _ caller.frameValid (by change o + 8 ≤ 768; omega))
      p (fun h => away (small o oMin oMax h))
  rw [a]
  have whereCall : (frameRegion entry).base + 712#64 - 8#64 = (frameRegion entry).base + 704#64 := by bv_omega
  rw [whereCall]
  exact (store64_outside _ _ _ _ (over 704 (by decide) (by decide))).trans
    (store64_outside _ _ _ _ (over 712 (by decide) (by decide)))

theorem CallerMemory.direct_stage_preserved {base rights entry s message extent}
    (caller : CallerMemory base rights entry message extent)
    (admitted : DirectAdmission base rights entry s) (stack : s.regs.get .rsp = entry.regs.get .rsp - 56#64)
    (p : Val) (away : ¬ (regionSlice (frameRegion entry) 704 16).Contains p) :
    (directTarget s).mem.read p = s.mem.read p := by
  rw [direct_stage_memory admitted.entered admitted.place.live]
  exact caller.stores_preserved _ _ _ _ stack p away

theorem CallerMemory.direct_return_preserved {base rights entry s message extent}
    (caller : CallerMemory base rights entry message extent)
    (admitted : DirectAdmission base rights entry s) (stack : s.regs.get .rsp = entry.regs.get .rsp - 56#64)
    (ctx : s.regs.get .rbx = entry.regs.get .rdi)
    (p : Val) (noFrame : ¬ (regionSlice (frameRegion entry) 8 712).Contains p)
    (noHash : ¬ (regionSlice (contextRegion entry) 0 64).Contains p) :
    (returned (s.regs.get .rdx).toNat (directTarget s)).mem.read p = s.mem.read p := by
  let core := directTarget s
  let diff := regionSlice (frameRegion entry) 8 712
  have df : 8 + 712 ≤ (frameRegion entry).bytes := by change 720 ≤ 768; decide
  have dv := regionSlice_valid _ _ _ caller.frameValid df
  have coreSP : core.regs.get .rsp = entry.regs.get .rsp - 64#64 := by
    rw [admitted.entered.stack, stack, BitVec.sub_sub]
    rfl
  have frameEq := core_frame_slice coreSP
  have hashEq := core_hash_slice (admitted.entered.context.trans ctx)
  have slice0 : regionSlice diff 0 696 = regionSlice (frameRegion entry) 8 696 := by
    simp [diff, regionSlice]
  have slice1 : regionSlice diff 696 16 = regionSlice (frameRegion entry) 704 16 := by
    simp only [diff, regionSlice, BitVec.add_assoc]
    rfl
  have localNoFrame : ¬ (frame core).Contains p := by
    intro h
    have inside : (regionSlice diff 0 696).Contains p := (frameEq.trans slice0.symm) ▸ h
    exact noFrame (regionSlice_inside _ _ _ dv (by change 696 ≤ 712; decide) p inside)
  have noStores : ¬ (regionSlice (frameRegion entry) 704 16).Contains p :=
    fun h => noFrame (regionSlice_inside _ _ _ dv (by change 712 ≤ 712; decide) p (slice1.symm ▸ h))
  have result := admitted.place.core.result
  exact (result.outside p (caller_outside_delta _ admitted.place.core.entry.geometry.frameValid p localNoFrame)
    (caller_outside_delta _ admitted.place.core.entry.geometry.hashValid p (fun h => noHash (hashEq ▸ h)))).trans
      (caller.direct_stage_preserved admitted stack p noStores)


structure DirectReturnView (base : Val) (s out : Cpu) : Prop where
  pc : out.rip = base + 178#64
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  context : out.regs.get .rbx = s.regs.get .rbx
  source : out.regs.get .rbp = s.regs.get .rbp + (s.regs.get .rdx <<< 7)
  remaining : out.regs.get .r12 = s.regs.get .r12

theorem direct_return_view {base rights entry s} (g : DirectAdmission base rights entry s) :
    DirectReturnView base s (returned (s.regs.get .rdx).toNat (directTarget s)) := by
  let out := returned (s.regs.get .rdx).toNat (directTarget s)
  have result := g.place.core.result
  have pre := direct_buffers_keep s g.place.live
  have args := direct_args_keep (directPrepared s) (fullBuffers_effect s g.place.live).2.1
  have call := direct_call_keep (fullCall (directPrepared s)) g.entered.called.live g.entered.called.canonical
  exact ⟨result.cursor.trans g.entered.ret, result.live,
    result.stack.trans (by rw [g.entered.stack, BitVec.sub_add_cancel]),
    (result.saved 0).trans (call.1.trans (args.1.trans pre.1)),
    (result.saved 1).trans (call.2.2.trans (args.2.2.trans pre.2.2)),
    (result.saved 2).trans (call.2.1.trans (args.2.1.trans pre.2.1))⟩

end Crypto.SHA512Update.X86_64
