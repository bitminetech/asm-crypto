import Proofs.BlsG1Uncompress.X86CallerSaved
import Proofs.BlsG1Uncompress.X86CallerCopyGrants
import Proofs.BlsG1Uncompress.X86CallerSelectedRoot
import Proofs.BlsG1Uncompress.X86FiniteFinish

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (leaWord)

theorem caller_stack_window {s t : Cpu}
    (sp : t.regs.get .rsp = s.regs.get .rsp - 264#64) (off len : Nat) :
    Region.mk (t.regs.get .rsp + BitVec.ofNat 64 off) len =
      regionSlice (callerFrame s) (1104 + off) len := by
  rw [sp, regionSlice, BitVec.ofNat_add]
  congr 1
  change s.regs.get .rsp - 264#64 + _ = s.regs.get .rsp - 1368#64 + (1104#64 + _)
  bv_omega

theorem finite_copy_kept {base : Val} {t : Cpu}
    (literal : (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6).Valid)
    (zvalid : (copiedRegion (t.regs.get .rsp + 96#64) 6).Valid)
    (distinct : (copiedRegion (t.regs.get .rsp + 96#64) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6))
    (src : (copyRegion (t.regs.get .rsp) 18).Valid) (dst : (copyRegion (t.regs.get .rbp) 18).Valid)
    (gap : (copyRegion (t.regs.get .rsp) 18).Disjoint (copyRegion (t.regs.get .rbp) 18))
    (pc : t.rip = base + 0x295#64) (live : t.ms = none)
    (p : Val) (outsideZ : ¬(copiedRegion (t.regs.get .rsp + 96#64) 6).Contains p)
    (outsideOut : ¬(copyRegion (t.regs.get .rbp) 18).Contains p) :
    (finiteCopied t).mem.read p = t.mem.read p := by
  obtain ⟨sp, output, alive, _⟩ := one_replay_frame .finiteZ base t live pc
  change (finiteOne t).regs.get .rsp = _ at sp
  change (finiteOne t).regs.get .rbp = _ at output
  change (finiteOne t).ms = none at alive
  rw [← byteView_read, ← byteView_read]
  change (byteView (execute outputCopy (finiteOne t)).mem).read8 _ = _
  unfold Arm64.Memory.read8
  rw [(output_outside (finiteOne t) alive (by rw [sp]; exact src) (by rw [output]; exact dst)
    (by rw [sp, output]; exact gap) p (by rw [output]; exact outsideOut)).trans
    (stored_one_outside .finiteZ base t live pc literal zvalid distinct p outsideZ)]

theorem caller_finish_access {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events}
    (res : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t)
    (pc : t.rip = base + 0x295#64) (live : t.ms = none)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (out : t.regs.get .rbp = s.regs.get .rsi) : FinishAccess base (callerAuthority fast base s rights) t := by
  have valid := caller_frame_valid res
  have zregion : copiedRegion (t.regs.get .rsp + 96#64) 6 = regionSlice (callerFrame s) 1200 48 :=
    caller_stack_window sp 96 48
  have stackRegion : copyRegion (t.regs.get .rsp) 18 = regionSlice (callerFrame s) 1104 144 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using caller_stack_window sp 0 144
  have destination : copyRegion (t.regs.get .rbp) 18 = callerOutput s := by rw [out]; rfl
  have zvalid := regionSlice_valid _ 1200 48 valid (by change _ ≤ 1368; decide)
  have areaValid := regionSlice_valid _ 1104 144 valid (by change _ ≤ 1368; decide)
  have literal := res.image.literalValid .one
  have gap : (copyRegion (t.regs.get .rsp) 18).Disjoint (copyRegion (t.regs.get .rbp) 18) := by
    rw [stackRegion, destination]
    exact fun p hit => res.stackOutput p
      ⟨regionSlice_inside _ 1104 144 valid (by change _ ≤ 1368; decide) p hit.1, hit.2⟩
  have one := one_replay_frame .finiteZ base t live pc
  have st : (finiteOne t).regs.get .rsp = t.regs.get .rsp := one.1
  have dst : (finiteOne t).regs.get .rbp = t.regs.get .rbp := one.2.1
  have running : (finiteOne t).ms = none := one.2.2.1
  have cp := copy_output (finiteOne t) running
    (by rw [st, stackRegion]; exact areaValid) (by rw [dst, destination]; exact res.outputValid)
    (by rw [st, dst]; exact gap)
  have copySP : (finiteCopied t).regs.get .rsp = s.regs.get .rsp - 264#64 := cp.stack.trans (st.trans sp)
  have copyLink : (finiteCopied t).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [← caller_link_kept res path]
    change (finiteCopied t).mem.readN _ 8 = t.mem.readN _ 8
    apply Mem.readN_congr
    intro j bound
    exact finite_copy_kept literal (by rw [zregion]; exact zvalid)
      (by rw [zregion]; exact caller_literal_disjoint res 1200 48 (by decide) .one)
      (by rw [stackRegion]; exact areaValid) (by rw [destination]; exact res.outputValid) gap pc live _ (fun h =>
      res.separate _ (caller_slice res 1200 48 (by decide) _ (zregion ▸ h)) (caller_link_readonly res j bound).1)
      (fun h => res.separate _ (Or.inr (destination ▸ h)) (caller_link_readonly res j bound).1)
  refine ⟨literal, by rw [zregion]; exact zvalid, ?_, ?_, ?_, gap, ?_, ?_, ?_,
    caller_return_read res sp⟩
  · rw [zregion]; exact caller_literal_disjoint res 1200 48 (by decide) .one
  · rw [stackRegion]; exact areaValid
  · rw [destination]; exact res.outputValid
  · apply one_grants .finiteZ base _ t live pc
    · intro i fits p hit
      apply caller_literal_read res .one
      exact copy_region_byte literal fits hit
    · intro i fits p hit
      have held := copy_region_byte (ptr := t.regs.get .rsp + 96#64) (n := 6)
        (by rw [show Region.mk (t.regs.get .rsp + 96#64) (8 * 6) = _ from zregion]; exact zvalid) fits hit
      rw [show Region.mk (t.regs.get .rsp + 96#64) (8 * 6) = _ from zregion] at held
      exact caller_write res p (caller_slice res 1200 48 (by decide) p held)
  · apply copy_region_grants (output_copy_observations (finiteOne t) running)
    · simp
    · exact checked_supported (by decide +kernel : checkFragment 0x2cf outputCopy = true)
    · rw [st]; change (copyRegion (t.regs.get .rsp) 18).Valid; rw [stackRegion]; exact areaValid
    · rw [dst]; change (copyRegion (t.regs.get .rbp) 18).Valid; rw [destination]; exact res.outputValid
    · intro p held
      rw [st] at held
      change (copyRegion (t.regs.get .rsp) 18).Contains p at held
      rw [stackRegion] at held
      exact caller_frame_slice_read res 1104 144 (by decide) p held
    · intro p held
      rw [dst] at held
      change (copyRegion (t.regs.get .rbp) 18).Contains p at held
      rw [destination] at held
      exact caller_write res p (Or.inr held)
  · rw [show (finiteCopied t).regs.get .rsp + 216#64 + 48#64 = s.regs.get .rsp by rw [copySP]; bv_omega,
      copyLink]
    exact res.returnTarget

end Crypto.BlsG1Uncompress.X86_64

