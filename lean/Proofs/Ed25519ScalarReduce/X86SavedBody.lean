import Proofs.Ed25519ScalarReduce.X86SavedEntry

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (store64_outside savedBase savedOffset)
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.X86_64 (writeLimbs wordAt)
open Crypto.P256.ModMul.X86_64 (NativeResult)
open Crypto.X86_64 (byteView byteView_read savedReg)

private theorem addition_keeps {s done : Cpu} (effect : AdditionEffect s done) (p : Val)
    (valid : (Crypto.Ed25519.ScalarAdd.X86_64.resultRegion s).Valid)
    (apart : ¬ (Crypto.Ed25519.ScalarAdd.X86_64.resultRegion s).Contains p) : done.mem.read p = s.mem.read p := by
  have gap : 32 ≤ (p - s.regs.get .rcx).toNat := caller_outside_delta _ valid p apart
  have before := writeWords_outside (byteView s.mem) (s.regs.get .rcx)
    (wordAt (additionWords s).1.1) 4 p gap
  have after := writeWords_outside (writeLimbs (byteView s.mem) (s.regs.get .rcx) (additionWords s).1.1)
    (s.regs.get .rcx) (wordAt (additionWords s).2) 4 p gap
  change (writeLimbs _ _ _).cells p = _ at after
  have same := after.trans before
  rw [← effect.memory] at same
  simpa only [byteView_read] using read8_of_cell p same

private theorem Invocation.sum_keeps_saved {base : Val} (call : Invocation base)
    (args : SumArguments base call.cpu) {events} (sum : SumRun call events) (p : Val)
    (saved : (saveRegion call.cpu).Contains p) :
    (afterSum base call.cpu).mem.read p = (sumEntry base call.cpu).mem.read p := by
  let s := sumEntry base call.cpu
  let result := Crypto.Ed25519.ScalarAdd.X86_64.resultRegion s
  have layout : result = regionSlice (scratchRegion call.cpu) 56 32 := (call.sum_geometry args).result
  have valid : result.Valid := by
    rw [layout]
    exact regionSlice_valid _ _ _ call.scratch.extent (by change 88 ≤ 240; decide)
  have apart : ¬ result.Contains p := by
    rw [layout]
    exact call.saved_separate 56 32 (by decide) p saved
  exact addition_keeps sum.output p valid apart

private theorem Invocation.literal_keeps_saved {base : Val} (call : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = (snapshotRegion call.cpu).base) (p : Val)
    (saved : (saveRegion call.cpu).Contains p) :
    (oneMemory s).read p = s.mem.read p := by
  have clear (off : Nat) (fits : 56 + off + 8 ≤ 192) :
      8 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 off)).toNat := by
    let lane := regionSlice (scratchRegion call.cpu) (56 + off) 8
    have valid : lane.Valid := regionSlice_valid _ _ _ call.scratch.extent (by change 56 + off + 8 ≤ 240; omega)
    have addr : lane.base = s.regs.get .rsp + BitVec.ofNat 64 off := by
      rw [sp]
      change call.cpu.regs.get .rsp - 240#64 + BitVec.ofNat 64 (56 + off) =
        call.cpu.regs.get .rsp - 184#64 + BitVec.ofNat 64 off
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    rw [← addr]
    exact caller_outside_delta lane valid p (call.saved_separate _ _ fits p saved)
  unfold oneMemory
  rw [store64_outside _ _ _ _ (clear 56 (by decide)), store64_outside _ _ _ _ (clear 48 (by decide)),
    store64_outside _ _ _ _ (clear 40 (by decide)), store64_outside _ _ _ _ (clear 32 (by decide))]

attribute [local irreducible] afterFinal afterSum afterUpper afterLower beforeFirst beforeUpper beforeSum beforeFinal

theorem Invocation.saved_at_final {base : Val} (call : Invocation base) (bounds : SumBounds base call.cpu)
    {events answer} (run : FinalRun call events answer) (p : Val) (saved : (saveRegion call.cpu).Contains p) :
    (afterFinal base call.cpu).mem.read p = (lowerEntry base call.cpu).mem.read p := by
  obtain ⟨_, lanswer, low⟩ := call.lower_run
  obtain ⟨_, upperPath, uargs⟩ := call.upper_entry_path
  obtain ⟨_, uanswer, upper⟩ := call.upper_run
  obtain ⟨_, sum⟩ := call.sum_run bounds
  obtain ⟨_, finalPath, fargs⟩ := call.final_entry_path bounds
  let l := call.lower_input
  let u := call.upper_child uargs upperPath
  let f := call.final_child fargs finalPath (call.final_right_bound fargs sum.stack finalPath)
  have lc : l.cpu = lowerEntry base call.cpu := lower_input_state call
  have uc : u.cpu = upperEntry base call.cpu := upper_input_state call uargs upperPath
  have fc : f.cpu = finalEntry base call.cpu := rfl
  have lowGeom := call.lower_geometry
  have upGeom := call.upper_geometry uargs
  have fGeom := call.final_geometry fargs
  have lowEffect : NativeResult (ScalarMul.X86_64.reordered l.cpu) (afterLower base call.cpu) lanswer := by
    rw [lc]; exact low.value
  have upEffect : NativeResult (ScalarMul.X86_64.reordered u.cpu) (afterUpper base call.cpu) uanswer := by
    rw [uc]; exact upper.value
  have fEffect : NativeResult (ScalarMul.X86_64.reordered f.cpu) (afterFinal base call.cpu) answer := by
    rw [fc]; exact run.value
  have lowSame := multiply_keeps l lowEffect p
    (by rw [lc, lowGeom.scratch]; exact call.saved_separate 0 48 (by decide) p saved)
    (by rw [lc, lowGeom.result]; exact call.saved_separate 120 32 (by decide) p saved)
  have upSame := multiply_keeps u upEffect p
    (by rw [uc, upGeom.scratch]; exact call.saved_separate 0 48 (by decide) p saved)
    (by rw [uc, upGeom.result]; exact call.saved_separate 152 32 (by decide) p saved)
  have fSame := multiply_keeps f fEffect p
    (by rw [fc, fGeom.scratch]; exact call.saved_separate 0 48 (by decide) p saved)
    (by rw [fc, fGeom.result]; exact call.saved_outside_output p saved)
  rw [lc] at lowSame
  rw [uc] at upSame
  rw [fc] at fSame
  have linkUpper := call.saved_call_memory .upperProduct _ uargs.stack p saved
  rw [uargs.memory] at linkUpper
  have sargs := upper.sum_arguments
  have linkSum := call.saved_call_memory .sum _ sargs.stack p saved
  rw [sargs.memory] at linkSum
  have linkFinal := call.saved_call_memory .standardProduct _ fargs.stack p saved
  rw [fargs.memory] at linkFinal
  exact fSame.trans (linkFinal.trans ((call.literal_keeps_saved sum.stack p saved).trans
    ((call.sum_keeps_saved sargs sum p saved).trans (linkSum.trans (upSame.trans (linkUpper.trans lowSame))))))

theorem Invocation.saved_register_word {base : Val} (call : Invocation base) (bounds : SumBounds base call.cpu)
    {events answer} (run : FinalRun call events answer) (i : Fin 6) :
    (afterFinal base call.cpu).mem.readSize .q (savedBase call.cpu + BitVec.ofNat 64 (savedOffset i)) =
      call.cpu.regs.get (savedReg i) := by
  refine Eq.trans ?_ (call.saved_initial i)
  apply Mem.readN_congr
  intro j jFit
  apply call.saved_at_final bounds run
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ call.save_valid _ (by
    change savedOffset i + j < 48
    change j < 8 at jFit
    have bounded := i.isLt
    unfold savedOffset
    omega)

end Crypto.Ed25519.ScalarReduce.X86_64
